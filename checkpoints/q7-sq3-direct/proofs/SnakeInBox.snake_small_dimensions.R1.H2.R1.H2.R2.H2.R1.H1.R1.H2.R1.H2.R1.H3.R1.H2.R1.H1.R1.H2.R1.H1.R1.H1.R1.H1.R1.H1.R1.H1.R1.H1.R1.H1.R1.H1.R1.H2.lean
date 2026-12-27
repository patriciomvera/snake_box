import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 1122313) (leaf 40134925950983))) (.fork (leaf 40134925950981) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 79724190736521))) (.fork (leaf 97316511015049) (.fork (leaf 114908697059465) (leaf 97316510998665)))))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723467916)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 47830836371463))) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507017))) (.fork (leaf 119307280490633) (.fork (leaf 123318403422882320981606548) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))) (.fork (leaf 31338833174565) (.fork (leaf 22542605918217) (leaf 57728185999399))))) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104447385737))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403915789)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770711055)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125908377247941) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 57729796874311) (leaf 57729796874309))) (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871693)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365))) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132505178595473))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631447))) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 66526963769417) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010313297))) (.fork (leaf 53332555735073) (.fork (leaf 70925010280529) (leaf 53332287299617)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))) (.fork (leaf 110016824881924623630434348) (.fork (leaf 139104396091621) (leaf 132507057823949))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773452495) (.fork (leaf 132507192107241) (leaf 141303419363561)))))) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4538781))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4506021) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4555191)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495))) (.fork (leaf 1204235) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 16107044875)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 16643981323))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 5866057) (.fork (leaf 48861127243) (leaf 49666531917))) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6505233) (leaf 6431319))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2fb1a163808008fff2fb1b8ddd1276049e049f039b80e8c0e8f076b81db00ee80eea077703bbc1de68ef6077b957fcbec6e2e10765a17a0c6f0637b027097d8dc6fec073abf75f63433617fd815b7683a149e10d0498b0973affb5a09820023ffcbfec634e429b029b81cf40ea7075503b781ecc07b403e303e380f9207ca03e623e6c0f9c60c031b092ce4783d7d8d13f605e831ae22b4a82257d8d0cd8055043532353d0d508671033a033a80d0806cc06bb0365821a15d7a11de864847ff97d8dc5c0850405050282c141c0e7703a801d481db40f7203dd03dd81ef487be07bf023d80c980a973171225ac13f605e8049d01384c5d88a4f318298c5110b404006fb1a19b03ef0631e3192025dd473c1e9b3d395f634336034992dda86760354956cafb1a19b0276886a84354a33a80cec0d9606930756864357fd81ed68ade0ddc8f13c1e3ccf12433a033dc0d2c0d873183221f9085c783a1fff279abc5c5f63433617fd815a4056a056b162b93772497847b5a19c16746042e033883c790cf40d2a036301b2010fc4b630643213191734312ebec6866c2ffb18244b0b60f6b442d04d453bd4e0d3bf97078242705ffe87ff97d8dc5920fdf074383afc0fcc0fd72e8503ffcc1c48a4f086821a111a168671033a0347c0d900d7b267fb7d8d0cd90cb60c90df63433617fd8bf38629e45bb82f9817ce0bea05f5819400e840eba03af01de01eee0fda02db03258adbe60c003ea21384af180ade049d01e21377256ea04fd817a0789e07947150a19c40ce006842c7d84342bc5578b8bec6866cae2d06487135230b8193c074403b083b180ef80f7f07ed82db816e660c02fb1a19b0c4d815f54b7681b210d928d9643388339819d40670034201a900d5010d0304881f5909c25e2e2fb1b7fd8c4dc896b02f41243c12740ade0ddc962b80aa8bc4f02a021e5909b87a6ebfec578c1e2d5f6344fdd4f18477a1921bec6e23e459502cac0e80075a075b83bac1ee607e403f418300c4b489fba9c904e12fb1a19b0bfec407844b59890cc12205b247d3235cd1aec8ade0338819d012741bb9033801af00d2206ca24878f13efcf57d8d0cd80a4f27c3374c219857d8dc456873c03a8988e113f72cb2c1c48a4f086821a111a168671033a01a301a3e06a60673835ecbe672cb2c44e8e8a03b11809304757d8d0cd808e63106a149813f65cda2ffb18858c43487360743165b439f57fd8c11c8452075dcb3a8200a2da9094004a104a3039bc1d1c074807796085b071224bc09300932029081490149e6203473783a3b0125880108a40736c0495e2e30fe039f81d5f8092080088ef6ffb1858cc04888720439810e81d0c0806040581384c2c861b06034b7d8d0cd85ff604b5986f010b41351442f8219c1b4e8daa436b236bd0da80dab06d701b600df80e0a0723037480ddc0def037201cb81bee1018201822b6cc392e149073b34654b0a00e7360bd51cf85b537d8d0cd85ff607392e8a9c380073a42326107afb1a19b0ae9cd85196c75f6343360140013fc073a473b35d39791006c8433881af010b5863abc5c5f634336039fd10dc0b1f039c386310a0009fe039d239d979103c46436421b250ce20ce6067f834dc0d780cfe069b02358117e618e70c9025cd13cc894e73a95f6344b7012c4829c274a26924ca912ef5ff61c3305df810b41351442f8219c1b4e8daa436b236bd0da80dab06d701b601b7e06e606eb01bd00e600dd20377037bc1bfe06e40397037dc2030616e307239fdafb1a19b0bfec52880739b05f41cec847021bd2119047757fda0a2c100111dedff60453811501d7660c002708fdf0bec6dff603a4a17a0c2a68ade0ddce0fbaffb01d59c2026124709f3840c1d3c9bb90b0e04d4508f086496ffb01b5994488dae052b02898144e06e420bb090aafb1a19b0bfec0eb2458f8216826a2977e2ae60369d1b5486d646d7a1d310da80dab06d701b6082fa0dbf06ff81b900e5c0df7074f240629ea42da9bfec1bb90b0e0216826a288671cdfa369d1b5486d646d7a11900da80dab06d701b601b7e0dd6037e038281ba406e406fb983901d64e103074f300c1a23c0a6a61a82175202857d8d0cd97e8ebec6866c0280027f81d36d1351d3d5ff620bd8e19c70cc177e10aeaf13cbfec085a09a8a219c737e86d646d7a14001b5c06d81014058700dc80df7307217eb075957fd8163f467208008fff2fe4982fd0e6c0e6f039e01d041d0c0e87474502018c18060913067873e836b236b80e5c1018789f5ff62cb6b78b8bec6866c2ffb025ac0bd004e1049d02b7810b41bb92c268f13c73957fdaa00c3ffcc1748edb03bb182383bd43ffcbc5c609a03b003dec1f9c0fb747ff97fd8152e609107d5a21b80f14893a02b6182802fd8135146d3a1b50c1440f2b4443cd1bafb1a19b2c50c3ffcbec6866c026d01378b0303caebf38608f44b598244c07684da026e026dcafa78202bec6866cb0894b2c0200a2da9c10084a00250825180e900ef2077d17d8d0b1c581a42701440c3b342da90c92e0333038a32a80b82600d455791644bec6866c2ffb0163815bc58f9b2110b6a4324b7d8d0cd8605542fb02fb80bf045963033146e07d542abca400df636ffb025ac13f6603b456f026dc09b857e6124803ce91e54844c0b06a297d99a580f8c09c5f63433601638ac94086e1e155f634336025ac13f66042054b81638ac940adb301da26dc09b8f24ebec6866c026d146e301ec138701bd7d8d13f65f63433601638b08d61babec68c7f03360163b01843af81d8e602f24670ad7b99b5f6344fd978b8bec6866c2ffb013840b1c58442c29961c4757424bc09300932049981498149e10d043422342d0ce2067403460347c0d4c06c80673835ecc022df332467600f6f99d200b00537ccec0dd7d8d0cd851b81f5d60046fb1a1638bec6866c042d402fa467048d0bffa5f63433617f29bfecfdf2bec68aaf02c717d8d0cd85ff6056f5b018200a2da91ffe5e2e2fb1a19b014d60a720539829d80b920e7b03aa01db81ece0f8f07cb03e5c1f348f9e07cf83e29bfa28526278a21a111a168d0e4338819d00cec06c806bd836780b1c51cc28f90f8b827097d8d18fe066c02c716112c96c137078f546e0785410011ffe0452074701d440ea80eb6075d83afd0ec40807259c81d2509c25f636fcf957e0a3a6075642f402b6c12741bb92f1717d8d0cd833a3074b2216ac26d7d8d18fe066c0bf60f6646f18177f474f228ac0c6806424279274303644163afb1c3c9909b900be08f086496f1717d8d0cd8059405970166016640cae03a083ad80eb80eea03bb03dc81f1c07c807e503f2c1fa40fd3065383ecdbee485260527843410d088d0b4338819d01a3e06a60673835ecbeeadf7128dc0fa7afb1a16389e8a538e09c37dae0b24054102b705934bec68c7fb14d5f6342c717d8d18fe066c2c2203e9d15b7635211cc0fff2f1717d550e6c0e6f039e01d041d0c0e874745039f91d168cdf9e570fff2f1717cc01fbe07f0075f81d801de6077a07bd03dec0f980f9a03f303f381fae07ec07dba1fc5164c523542930293c21a086844685a19c40ce8068c068f81a9819ce0d7b2888a2a5c9e8a8b5fbc6b5e2e054b97b5c0f820fbb47f303f580fd407f203b201fb81fbc07d003e101f441d94077e077d88b50b99c896b0270824e8be108498049901498149e10d06e2221a111a168b5f0338819d00d180d1f03530339c1af778d60c92deee2f7597bd9149c04fa288637bd10f64a97c0bbf058707af60caf428e029a90a204b761e5f50c42f7883ebdaaf68b17aca10ade25bb0f13c797c27cc2482dee7426e03cbd802c54c81f5f50c4289297b650ce80d7606cd97b7cbdbc3f1a10b51dda96ec0f2f6f6d100587d7c2abea0ac339c0d23447e08028b6a6f170337cbcaa5eba449d8128009420946074701d201db40edb076f03bac0ef00ef203be03be80ee48a070593013849f18503f42f881d999ee143e616d486496f171330d125e0498049901498149e5eab2f4ba2e3c0c340c360763a76185f303aec1dde0f7603e501f901fb6385d486822b480d088d0b4338819d00d180d1f03530339c1af65e35a40104784324b2058bd145e8c2f1717a38bd0e8f96963f5e2e07b3cb1983a901d7af43d78b808a4075495ff5e2e2f3a229ac1d560f8a678a22c98140e04e103422342da07e8671033a017c41a3e0ce706bd93c843c257971140e5e632f1701384a07ebfd9471d21b501b7e5e652f3392b9ef3042c5ca3f13dd60802c12508f15e2e02c502c980f88077107d901f72e224281c919c5e5849223febaf17140fd164d618abc5c0594075b01d701dd4077607b903e380f900fca07e583f481fa651f7651401498149e10d0450381a111a1684e10338819d00d180d1f03530339c1af65e350787a17c6598c1001921e4f120e9d13b8812eec19209790ae6058d0100516d48fff2eea219a80cd805220525029380a5005292b1596780ac725de44250012841d1c0748076d83b781dd6077603bc03bc80ef4877c077d01df924f611c443662366d1b3c8671033a019d80d4c0d7306bd8343809c258436efba28180be204be46ef2377d0da80dae072d01c927b35610da1ee0a0602f8940fd097c8dde46efa1b501b5c0e5a0392016441dcec9392bcb01dc10b34053ca8d90fff2ef0b4bb07ebd776dac964cc32a0414d60ac594b7a1ffe0fdf075f81f300fcc0fff28624cff8477a19211ffe5d5d42408141014140a0e073b81d400ea40ed7076d03d981ece0f7203dd03dd81ef487be07bf023d811f4064c064d9757909c25d7a1fbe01e0913f65db3456f5db2aed403dad0b3405e82a66957dd0a7805b04527945b1aba9767a155e56e802f416178bb3c86704338819e81a5406c2bb1d490f2ec8219c40d7840a0435421aa519d4067606cb03498190c8977461f239e868f81a9addec3ffc0ce08ceb4fbc219c40cec042e03460347c0d900d7e043f032190c848c3e05bfa17f0177404c60cd7097387ff82b487ef8078244fd9477c0bd0056a056b125e1b07a8f6b4217019c112741bb903388ce8c0cf40d2a036101b201e3c887e064321370098c8c3e0bf941430f8308ef432423ffcba588594059502cac0e80075a03ba03bac1ee607c607c783f1c0fc807e647e782168ba76540842d9235cd0ce206702ea1021ba4fbc2b4809c25d3d44b5810e201f43c39ba6563ee0a4c0a4f0437821b81e1ccf864569015a815acf00615ac54cd0b610ad2056f016c1a99a3e9a1ffe5cbd44f981498ba120fdf03f803a1c1d7e0760077981de81ef607cc07cd03f381fae07ec2e6d03eadba1607f1443701e2913ee04fa07a7a3d7d12744ccb0b0e05df878f6de321ffe09fb99ff0b6a6e82a1720b1f34402ba02877628fba27eca71d7328b9985cfc43f7227ee98957368b9da0fde03e101f441d940faf427082b78af1856e8288621e3113941bb9941b09fb2e74a1d50b4aa1d5a919c4b2c2e70a1cd81cf60e86039c35e3039f54800b9bc8ec6b2575cdb47cf15e3478b564b6e6cc2abebc7d73551e0ed78c2b438f86ae6822b4810dc57c7056f0f0aae6695a1e03252ce43c642abec7c41df913f648d218fe562b2cf01330d1d1c0748076d83b780ef00ef203be0138410dd610e11de864847ff969e9125e04980499024cc0a420524052797271185c0c2f061901d100ec20ec603be03dfc1f3c0fd207ed83f7d09048684433881ac40d9015f503f92337c3d86cb8ab7785be12e4aa24ec1cde0e8e076f4f978477a3ffcb9040e87075f83bcc0f98048243422342d0ce20674068f81a9819ce0d7b07ff82a5c9e8b33fe080088ef6e3517179093c093e073701d181d1e076c03b703ba81dde0ef7077da120909c2068443388347c80608bc702f8825cc765c100114d60a6e075501ed01f1c07ca03e701f4109c20adb1c2f5790856d8e174b8aa845203a881d501d6c076220a18764ae21328a0152e0ad602b50e39409c24b3044b58f005085c085b2e21971110e6c0e7b1c2f0e8ba7ef08ef874510218270823bdb85e8741024121a110d0c86710675019e80d5806b106b98367c1aae0a972e1822abdc6ed6fb87d3d70a50e6c073c073d83a2882843a2e11de84784324a120921c006844685a1a190ce206740675019e81a3e06ac0358835cc1b3e0ce706bd8355cb81a8a0f028403a981ed407c245038337cbbfc100516d4dc014539029cc1f3e07d1466f8281cb8044f46247305f098b50a9727be96fecb7dc0eae07d74064891982da90c92dbf2430d030d81fcc8f17466fcad58ddc88575178e085a81414f7d020021668a468853c02d8216906ff085562bc88fbcc1564d7c815e70fff02de02de817cc0742075d01d780ef00f7707e503f5d1fb407ee67c0a138419be06844685a19c40ce80d1f035301ab019ce5bc5456902b78ad621f52b784078842f8cfdb84b596880921e4fdb45e3876e04bbc19211ffe0c7f2dcca16f016f40be605f382fa817d60742075d01d780ef00f7707cb03f281fae8fda2b6f93e0509c207d443422342daf180ade2b74019c40ce80788468f81a9819ce58aead5f08ef47ff96e401d0e0ebf077981f300904d1de99ff08ef6dc4224ec1cde0e8e076f01209a3bc48d20800dacb2da622b480b5c5b79429b014e01cf4080a1d1d21a110ce2067e0358c14a820036db108120736039e039ec0e820e860745013840ad45040456b5af68477a12090d088d0b4687219c40ce80676068f81b201af60d9e2daf21dba8fa56d651dde45962c57a2f1d01541001b676849e049f03a3c0ed80eea077b813847cea40304765a2f1c4b9c2afc11dedb3a2d9a21cf00ed807b4024121a111a168d0e4338819d00cec06c806bd836787adb62be11de8741077503e380904d1de29c708ef6d9616c991d140ef703e701209a3bd606e11de8e86077781f280904d1dea40104004477b6c59093c093e073703a3c0edc0482427081a118060bf7c033882f1ca24c3b2e0800db0d429b029b81cf4080a04078e8e922121a12b6148e7b28fa4f148477a2b6cb6088736024134778919d6b80b5ec48ce0477a6ee47ef85040078521209a3be3c4f077f346dca2276066080088ef44b59477821a08873021d01cf909c21bb928ef96b907e0c8674034b01a60af8229db4ecf0620039d2140010b4ece20b34053c2d6d92338a08146e2080088ef68bfa17a010e40876055921ab11ab48d5b4338833980ce806cc0364947ce823c100111de8648440b0205c08a408a6022a022a811f6075103aa03ad81d760762027096a08b55e859a1fbe01d25b014514f429e016c11694504f0a74da6183ab22b78af18297c0ddc95ba00e92d80a02f416a2910b43f652d4c165ac190c8af24364236590a7c0671067501af00d5078c20c400e9b4b0e019210c380c3b0329219250cc205a60657a16c10c02051280533c4f074b36a101d368500042d3b2783100129287f42b4815ac07566b7415e300e92856a042d3c01820023ffcb4a68816040b811481d1c075103aa03ad81d740ebb075fa1d88ac96da6045691699cac941d5a155e5a642bc90749827095ba00ad5410ab2d62bcaaf84da5544b582b7809c256e802f40216882c684dc2c2e0e9683a4a1382bdf423bd0c908fff2c8e9687916f605be032701d101d8c077c07bf83e781fa40fdb07efb4d612bea8c7f036421b290ce20674033801a101aec5a2402da22d9d0b340b3703eb21209169c0ad72d16a21b8921e3c5a09c2086e078b35ba012741bb919d181e5909b88da615a45a1f078b2138415ad63ee09c0f5d608008fff2d032103012760e6e074781db00edc0eea077703bbc1de6d62b463f96836aff563b876fd6824af8e0edf60b0d953856902168a3bf2ad61ffe59a82cf0167b40ec0077a07bd81f301f340fce07eb81fb00fe2d9f007ff8587078f64d0a42c881f8110b40fff9a011ccc1e3d82c9e6855679d1db60ede03bb01de0b3c36702a5d84cc32b16159e0a3ee59ad456bd9df8737d09aacdf1673ca5d85107284d1330cac58585403e892ce40f18d9ad6ce8a1386b7441384a18c974208028b6a4250012841cde0748076f01de01de4077e6ce0366fd09c005f12bcc04beab2507708270d8438298166d51cde0748076f01de01de4077e45035843a9761441ca1344cc32b16161500fa259ac2b250fafa01822f1c2478d6e8a18b064847ff831fcb32285bc05f302f9c17d40beb03a101d780ef00f7707cb03f281faed6df03ea35e4809c2085a2c6092a82bc54100111de8fff2cafa10280e6c0e6f039e039ec0e820e860743a11e808f8596c2bcaa2abcb2da896b2c0502d9d0b6884e1049d02b78add01bb902f415ea4af6eb3a30338839c90d7804dc042d411babc90738856959658358a1ac90ce20ce6035e01b25f7cc216810de0ad602b50f3bc919d2cc208008fff2ca9229b81dbc07b403e501f31af208ad2056b03e1909c363e2b28252cb07ff83ead99fec1382c05015b010de58fa2487817a079de573e45b3a16d10ce257ca09c252cb2c93821b8b2768f97b25b592f2c9983e9c0f6c0eae078522b6ca3bf445e15ae58d44783221bebf241e2510df44561ed459281f0f0478448383ab915af63e2a3a8040145b5212800942094603a403b6c0eec0ef2afaf0b6a4324a3ffc171e05c80617032a80cac0e8a076383bdc0f9c0fda02e081fc1a200d90945579164415af6422abf43eba10b4086e078bb441909b8093a09a8a3cb91b4e8c0604438fa040da8ab52152f62ba0ad55dd213f7606e0800d8dd424f024f81d1e076e0775163b913f658c61d9756e8042d15e301d9685e804bb2347d0d2286924338819d019d406cc06bb0365882884978aebd04006c6a229ac14dc0eaa07c702168af20d6e880eb58cb475581f20157e086f2c6601e1113f7619a12d648e6b18089f304fd827d810dd631624675e320e94510c478795f8c3c0d62d08edd62b510b458b1054b944549660490e0437043800e94403045e3d77686d935e391b674756152e511529c757a6190d056ab07b04784324b6205165c0b3203ae021bec51c386c1c560726824d58982c500f0f826e5818842d04d45a20c8da7426e01b501e4e8e1b82c5096b0a272369d1b5486d646d921b501b560dae06d98386c1c8c0def06f3038f882c404c01ea99607d1e4e8a5b1e48960f079bd61c4b0e6086e03a50239812741bb919d183bf9b032d82742800291c7ca01e020870074aadd1096b2c30a2f1ec36d6006bf1421bcb08c5866449d15f8410b42cbc4769085a24bc15e0412755f660eb100c28060d8582bc0d7d6826e03c791274eb3615a40ade2afb8f6b82b502a5cb07ac0a2b0034cc31d950ad2056f57d488f986c9831a040d5244f43d609b845f71fb28fa14449e2270485f575e82b515f427cb42abeb254100516d484a00250825181df55f5e921f25e2136c040145b523ffc96585831425001284128c074803bb581e891c83ffc10dc0789078b83c3c0e940f0a43c522b78807c575d047316065a226850028db95db03c0528305b543bc80ef48efab035086e1e2f086eafaf3e1a1e15096b04fd93c499efa51d3033a01a881ae40d7606cd91d85921ed7d042b5580186b9a35d90ce20674035e01b300d9450474908d1f38477a19210ce086724673a33ad827006710673019d00cec06a006b981b180d9006b806cd835f824223ed906432190916fec35621a8818c0470e312e0a684177211509fba22b093a75d7490fa20d04dc04db83a5d1d348887060d81130780cccd2921e3e83a20d50f90ecd490f2051232faafb8eae878fa3cc91836f3420ce08ce74675a19c40ce8067606b981b22be2c106021f42abcac7157de1b360d7e0908d75eaafb875685f903018397239ca1ffe045203a883ad81d760ebf43b1578c8324235ac0d90575e4643219091b348cb30663033980b3c86b8061f143c42d4502a87ed690c6af4b51f3825306484353035ac1ae606c802da232191966059e461f015d016fe8a8a0aa10dde4953c122856bbe67820021024abee1cfa09c15e3286b0192210b446ea13e75a1e267314360facc0991e79bf7b832422de817ce0bea05f594bb10cd856df2ba607d483382339d19d68671033a019d81ae606c806cd835f87adb5d7aae7c951c8141415d288c902b57ada0d734643219090ce35d42142e3c465ea80f5b5270606bc46bd235ed0ce20ce6033a01a800d700d9bae9f5041190d06c84364a1b290ce20ce6033a01a101ade06cc035b01a881aec468480770c3ea3c146840a55064268798c86832422ddc16f40be705f5816d816e40c962976219b00b1c573603c421382b9c41a981ae606c802aa216d10ae8321a81321bb97ef7096b04fd817a009c20ade20bd8e19c2efc38660473024e8377256ea2b8fa14000f4cd72324878f13dcd5c19c10ce20d2a0f6156e98b0e15c49781a340343ca3243d0ce0d6e60338834a80d8c06c80f611c858477a3efdadea07da6b7cb243d10b6042e0338219c919ce86710673019d01ae606c806a58342c16ce85b4464322cdc0ae8048250bd91089e2781e51735689ca30ef0b1f09a8a216810ce06d646d7a36b80db006e406fb8f13eb4541370789e1e528276c348a22908ef43382339d0ce2067406b98342e08ec2abcad8089f30298014c415ac058e2b662293c9f0286844685a14080ce2067403c42347c0d4c0ce7ad5f56ca0281078884b5817a011cc05002b44a1e9909b81ec259d3b3e0c69555ab10a4c0a4f27c0a1a111a1684e10338819d01a3e06a6067382b580b1c56af80cb059a029e12b782f41243c3d367a960b1c568844b5827ec09c20ad60c1d817a00fb488e6049d152f01f7e8b1f042d0219c26a2977e1c330369d0dac8daf436a036b80db0417b06eb01b900e5c0df70ddc95a25098404dc28ce39abaa640794a59c878887ff9593d0b14567c476d81dd81de4077a477d0163809c343f21ffe567747bda163899861f0a1ffe566107ef81fc01d0e0ebf03b003bcc1ef407cc07cd01f981f9c07ec2b1f81fc5acca8b17a4a90fff03c5348a1162d54520b1c54082b15958e4a1345100288394d609986076403e801f441d940fd6058b948a112d652bb1f8d04006b24a2058102f592a99861d9215ad57de1ffe564043a001dd01dd607c603f33502113f753ca15ad58de1ffe0fdf074383bcc1ef407cca3710fffaae94073ac4d56172b18a27ecac4e8ed707b355f787ff958acabee8ede03e63330c3e843ffc12760ef366618efb842d5624820023ffeb11d5816b0cc24ec093c093e074781db00edc0eea077783bcd1def580216ced6150b690b7b02df55f787ff923382a3613f3433881a98935055f7449d83a3c0ed8076e077503bbc1de68ef780d10d76433a0353c935055feabef55fd44fd821b8765c138480d085e8a1590e8a03b151b88dbbc3738477a3ffc152e55e6447f812000e6c0e6f039e039ec0e820e860743a1d101d1451d3259c87388477a19211ffe55776ac19561113f605e82ad9a28281416075003a903d9c1ee40f7607bd21efaa70419c119d68671033b01a980d900d7e2a7b06428bbf04d4510ce085f06d3a36a90dac8daf436a036ac1b5c06d806df81b981bac06f40398037480ddc0def06ff81b900e5c0df7080c5288820021921ab0e8c2f0619030cc193c076105b702dcc2beaa1690b7681b210d9286ca46cb2365d0ce20ce6033a033a80cec0670067f034681a6c0d7603540341c921e05b44af581551154e8b3a053d82069117e084f10b3a25d9148e04dc3c1350a143ad15334f0ad55eeac043b681dd6077ca1210fff07ef83afc1ef407e6a13d540829ac1330c0f83474e1ffe55082ab8a3b681ef4ccc30f830fff2aa623a381db60eeb03bb03bc80ef4877c077d01df90eccc73d291a24e4080c651bf259e24f150be204e0050304f3c0ce80d73435d340fd1acc0d6a0338833980d540cf606ad03618aa520b260ee50fff2aa423e6999861f461ffe551007ef81fc01d7e076007bd81f981f9c07ec03f8a1e29a46893902031946fc967893c549e7819d01ae686ba46b3035a80ce20ce60355033d81ab40d862a8a210010c90859a029e12898992c855609d23473996e05464440d22fdc17ec087b042382a386ff0065245bfa31a858543ffc1f6e8b2629065101a8801330ca20e51f603c623b281fac07c27ef90fff2a7fa11481d1c075103aa03ad81d764b3b1d7f54fb476d03bac0ef946e21ffe54f207ef83de80fcd46e218cc058005bfa29e82a8553c110dc3c5aa9da8f7603f251b8a467153a0a9cc8f6707c7d1ab87bf01fa28dc5538ca370886e1e1d050403a903dca035427ec0bd00adb2a6682d9d168e085a09a8a77a91b5486d644db836ac1b5c0798438901c3008980c1b3d830d734338819c00d78490f27e30fff2a0a950d0a91c8be607eba3f681f7ed2ec43360163015ac08ef5fbe100c10f108bc704fd95271167454a9433881a981ae606c805b3a190916960580024133db4553c100111de867003421243c09048b4b05b3a35d90ce80d4f0553b32242aa410010b688d73435d235d90ce20ce6033a019c01ab40d4f248784add99122a9ea8d6866a03360148814940a4e029414f081ffe0fdf03f801fb00fc087f148e2249eca20286cc46cf21628164c0b27056b019c40cec1e7228e983edd0d4c0d730687016680a78493924d8cc9687ff951481fbe07e0456b02c5c989d33fe080088ef432423ffc0b34053c251313259a39c93a465b7010f910348486054702bcd0aa085cc21fb544f47ed946e2883d5120a6b05100266183f19162e51c280d90c7f2a22a30ba8dc5510c80f346e211de896b28dc21f850b184120436421b290ce206740342035d815ac0b6761ac85b48477a19211ffe0b2a0595816581f8e07e403f323f3c0fd007de6a04216300cd805b2435d235d919cc067406ad0fdf01e1c89fb282b2fc1918cc16ac45cd02e7815ac156211de864847ff815f8a8008b2a059581f900fcc87e82a04219b0a80f01da99861faa18fe0ad602c702d99808ecf831ae70adfa3bf064847ff94db4a79e8be605f3817d017d40beb07eba3f680f38d2ec433614c4010dc078844db827ec15ac058e02f4060ec0fb4885a09a8a369d1b5486d646d7a1b501b560dae036c105ec1c140dff037201cb81bee1bb929e983d7913fc528986f504ae0f4b225dd2a0834ba1ffe53c607ef81fb0a59607f14503821b8a4a81e2aa77a866c0527014a099865358288003f78a18901b20c90d3aa461782db816e6079e69ac221b818fe0f1644db827ec15ac058e209021b210ce206702487a187a965948a199860f3f6880025ac136e0fde295da27cc14ae09fe0920a1ec90a2c04ae032422a5c15ac51c3696514dfd921e8a9f0338219c919ce8ceb493da19c419cc0674033b028681a3e0d2f034a0366c1afc097344bf01949129ce11611dea7fa450d014300904d37643388347c828aff3611de86484693834b81a6e06cc0914a25f89a8a13460c908fff298e94bad185c0c2f030c030c818660fdb05b702dcc1fbed358433614d690b140b1f10b487dc843714d5c78b5330c3f9427ec10b4135144338217c1b4e8daa436b236bd0da80dab06d701b6015ac058e10b4817a01b7e06e606eb01bd01c14073006e901bb81bde0dff037201cb81bee16ed032021f71203006c84364a1b291b2cd2884338833980ce80cea04ff014000ce00cfe069b035d80d5007b043d4216d10aa89cf9459d029ec148f43fe0c908fff05f302f9c17d40fd747ed14bb10cd853102988821b83c4425ae986c1628163e183c0fb5135144338217c1b4e8daa436b236bd0da80dab06d701b6015ac058e06df81b981bac06f40705039180e600dd20377037bc1bfe06e40397037dc3076101803ed34a2114ae09fea59b4cc30fdd0fff296594b900fe007ec03f8a164691ad330ca2000fde296e229380a50085a20d4122ca914225aca5768532052b827f826a2885f06d3a36a90da80dab072301bb81bde0adb28e81cf4833651b883422342d0ce20674068f8339c1af64ee244db83cfd80609351442f836a91b57474aa56a858a02c81474d15ac0526a387093a027085df870cc085a09a8a219c10be086f06d3a36a90dac8daf436a036ac1b5c06d8056b036fc0dcc0dd6037a01cc01ba406ee06f7837fc0dc8072e06fb84060a4d44b8128e9b443d16340fbb694403cfd136e5283427d144250f64851094495198480aa144086f45195a329403045e3949c4a3301780651203cfd145607b242571356c12ee87aa468fa11900ce208ee4465c50b850b0144086f407b268ca89fe8202a3cfe0a4c0a4f08682e42da38686844685a2c680ce2067407dda347c19ce0d7b1f9a074e80f5484bc428804bd108c8094786a10fff03f803e680fc08591291aa1498149e10d043422342d70cc0671033a0216810de0d1f03530339c1af64ee20e9d13d1516344f1207a7a12f11f6e8f2b42880251e3fccb21e880c11e11ffe52284483812101d7c0760476523acd0e948cdf05034f4387ff948651db60776077901de91df40ee743bf31cf40ecc85f102700281c0b2340fe1ffe520b03f803dec1f340fce03f601fc50fc0878a45038164499b6c03778f714e3246712cb0a4028f9707cf81f451f168a07066fd1f8a8ffa21b83c4d47f41fcd01b2140e0cdf043703c5c0f0ccf3f9ec74cc31fad4cc30270078ca8ef12398a760648858f8f5b40c848c8668f32317ca1440e2b43d621b5008e00e320b110642464330d440c380f4642320afa861dbedc8e0b51c083242342d1a1c8674033b143d57e0cd04746cf14ea871f103484b5923484b5d0c18377037bca32a0c1b591b49e365b2c9b183422342d0ce206740364035ec7ada064261ab0c86a8b6cc4e84b59051e860c40d20a0c1b311b3c8671033b035cc1a1c10d0278b058ea35706844685a34390ce20674033b01b201af60d9e1eb683219a144190a15ac085a28d28434082ac93907adb06844685a19c40ce806a60673835ec27683d6d80d70464097a22958a2570d4208f0864966ae8a6aa8558b6a823c219257df0d18a444f0289c144c0caf4485211b8856411e10c928a6a451d828e8195ec3814485218082c18ccc523c9064842cd1444121a086844685a34390ce20674033b035cc7e0cd0f56823a36780b608c3b066311bd8527cf7e82f4145810ce206a60364015510aa08c866487a10b827840c3e8051067006af835bc0d78490f08e507a249568855442d825e81187c239e02d42293c16fe8a8a3a7b0648456b016680a78229a4577a14980d6286b24338833981ade06bc06c781b301a9c06ba03648f5b4827e05b0432121541198c05a845450c6f9e2321b210d9286710673034dc0d7806cc0368142a827942da98ee204ac4272017584edc347c4b9c1a111a168671033a0347c19ce0d7b9dc504784324a29580a240511710506c860b006ca83e9216380bd14416235304a20a0409fe0f030fff99ff0b1ba0c30f2f47930163a849d44240f0084fc0f1909fb04fb87aaa6618fdea51e23dfa09c1243e5394163809c343e69b25342a99863f9a117e13a2139ec118190d077e639e8281e7c6543dc15b743d2149c0528a1890d7ba0a30abfa1dd0c3f030f0192118cc063137290a97286081dc1127450e7463f827edf78c1df98e7a0a07286a94339149c09f7027d0ca2d1dacb8a642308e2d0712848ba442d048f979df23f29478cfb902b51243d0ee48ce7659ecf889f6f94310a0200ee7679f816449f6e877245e38216a5394148814944ebd83510aaf2856a19a80cd850bb456b50908200223bd1ffe509a056b13139114c08aa03aa03ad81d760ebf43b23256e58242b5a850c21684bb417844b54192186a20c67031902dfd0ca4859c050d435aa8300648a84e14240a1265090284d4c4e87ff9426075fc3ffca08a3a1ea12050932661941140ec9313a13f605e809e1d08e873783a3a6275423110b4546e080088ef66272229c115407540203141e8a0fe885a09d30fd71372478c210b413a60a7102a9d41622dfe27ac506c463302dfd14f4055042c002d9d1ae68d764338819d00d9843567e0d0648432121b210d948671033a0359c0d980d760583a4f182da4166a82f4319c0c650d4e0b688d7346bb219c40ce806bc0365048460a6c35cd1aec8671033a01af00d9412110c8506cc46cda19c40ce806c806bd9411d2422f5621af641297e0d4cc31d17056a056b02169e77d0d2c3214f5d439c431fc15b64f95043793fdd08028b6a4324b4019127604a00250825181cde0e8e076d03b781dd6077803be02e2c90f60ed367c4215f8a02a0766425f237791bbe86f0436a036b80db00e4f072d01c901cae436e0615a32390ccc31fa12d64f7004fb940410a51402ea016d00d456b3edfa47e33db259e54024967d333615ac056a042d356f8200b330d0a4c0a4f28002209df96cfd0914d60e7b03aa01db81f2c0f9e278a33df491cd3edc9f964cc3424c024c80a4c0a4f27f6848cc247300c211de896b27f1211480e6c0e8f03a903aa81d6e075e07634fdea7ef93f751cf700c20ea900c29efa120a9fa68f9e9f9d0f9603ed33e053bf2068443ea219c415ad257a10b439ee27e7229ac1f2d3e1e4050135148790c2b849d839bc1d1c0eda076f03bac0ef0077c0773a1dc92468896b27b813e649f723edf042d0e3be3e0415a8921d3e5a08028b6a42bf13d0c9ec6893b0251025181cde0e8e076d03b781dd6077803be01dc99f2e123467b513e640ee0bedf20440323910b4123e65c083b3d798acb407e914a65456b4b00a7b81234a4879e4aa7c613e409ee6857e27a1cf63a7c7215fa79fd3dc47e5b3dd6162e0b1a0773b3c403b953cfc773d3df678a416c11ae69ede4338819c2487c19210ca0065121a110d043422342d0ce20674068f81a9819ce0d7b9e8b4f71257382c5c16341f62162e3e2e0a4c10d067b5a342d2cf5243e149eef4a13ee04fa0769b21f876b42b4815ac3e670ee14cc342930293c0b22040145b53003914d60a720539839ec0ea8076e07cb03e781f14cf1443422342d0ce20674068f81a9819ce0d7b091cb3d190be00adf98b50b1a248792ad8f8441005104c082702c8c47c8200a2c789e204cc3449781498149e4f364413c47ca797848e426a28db2488da36cc1c7cff669e2c4f2b279521d52573c39ee573d3c550d088d0b4338819d01a3e0ce706bd92b9d08028b6a4539029d80edc0f9607cf13b889e240f46661087918535cae79fec23d9c1f1e434219ce490f5f4d040145b521050127604a0025081288128c0e6f074701d201db40ede077581de00ef8041105c593b85125e05260527843410d088d0b4338819d01a3e0ce706bd848d19dc4490f0e9d13ba51da69c6b052b13858767d3b88921e1d3a0769a71ac1d9e85109d17490f7e694dff45e3817c00be2076665bb03b3d9cf0093a0324b3a2d142c0510051383b4d13ee4ea3275a032bd9d9686d4039a3fda86df838280e520730274a01da19d788dc746d5837fc7fd00ed65ff0a145824f7243e9a8e885a071b32a944ff40db3076b21c05ff4439691cb68e5f436a036ac1b66085a06db01bd01c140def06ff8372c7fd01541076b2ff843b4426dc0ed0c361436a036d80de80e0a039813a511cb68e5f46d5836cc1bde0dcb2a8306494657a71751bde8df246d581b601b8e0e6b7f4704784324a29a980280e0a4705a1c190da80dab06d7037181c640e5a06f501b84132e899643010110a5a1411e114560a56052d13965136e0768451d028ec9cce8e5a472fa1b501b6606f406e5840d84cb41925195e860204cba1bd11bd48deb436a036ac0db00dc6039a0382c1cccfe8e9c2c0ed344fb811e110b44e31436a01bd024ea099744cb21848183c060202210226c78b607685fdfa28689c708e5b472f2397d1b5606d806d981c240e240e1a06e582ab880b8242a0c9086496020032bd1dac866126223fcd86e3037f81c0e0e5a039a0fee411de8648476b2ff357fdacd5b468fa143014340dce46e7a19c41b560db3034201b301c160e670241219497f46ff3e0c54046423fca1bf11bf48dfb436a036ac1b5c0dc60703839680e6806e0070581ca80e6408ee5fd1819197fa8046e06390a3e884b9365009c20478425f01d999b2acd980769a27dc993a085a25529376d136e0768665210311191e8e5a472da397d189c06d406d5836cc0de80def06e59377d14ac0a2691774d9e44cb228e808a10da69b5a4d9e423c219259b9686d406e3039688188872a46d5837a8132c8997422101808e98423bd08f086f403948265981888c8e4221011401cb68e5f491f230ad1b560db306e5824299886091b03b42ff85095c050c1fc6012090d088d0b4338819d01a3efe1608f08a16052b028989b34a7fa03b43329081888e5b472fa36ac1b660def06e5c8bba00a029a9818890ad1c15123e21b60ed6831510d710a20fc7296ec3b3e1bbccca80de10fff266183a1c1d7e0ef303e603e689a86cccb0503811e10c928fff058b81f819a26093a0bbf0e1980f149d5945e38216826a2cb8106d3a36a90dac8daf4795a1b501b560dae036c036fc0dcc072906ff838cc0dc8072e06fb92dcc1e9ec37a04fb83d7d9a8e0a6a45159356d136e0f3b451d828ea6a5c23bd08f086484324aff357fda8d1f450d014300ce206840366012090ca4891b033082429195e844202d03e76823c32d10324c1949091d00661ffe0a0726881344c0f14893a0eacb349509b4052e026f104598cf00f2b6487a3d3d142e067043392339d13ee127b4338833980ce8052206b981ae01a160d9b8d09085a07ff92be81f56856c0bf612e041e5688870bbe811e11b6c06e60228a225c12148462051312daa01d103d1999e2daa15a4085a07ff821b810de4ab50f150fff07dba281c1ffe0b1a267a81f8110b40fff054b933f810dc1e2a1ffe4a65251e03ead0ad83cef2487123f10a5133361ffe4cc4042d1336c0f14ca65251e03ead0ad8219a138c8587079de10af64871269c178e40a0435e235ed0ce2067406b98342c1b3611c4411d0b6a49a9a369d0dac8db2436a036b81b6607290397038f8215e85ec05ef85caa487883d647e413681ffe085a246732dc409bc3cae3a282daa89ee4c9a08028b6a466f92dd114d60a720539814e814ec0e7b03aa03aac0edc0f6707b503e3c0f900f9607cb83e781f3e081f02e112e0009c20adb992f04b116ff06d4036c039681caf03120e52872a472b21b501b560dae06e3407d852d029782114c01406e5a4b720625321c91cd02818298855148e2215180d9886ce64f5019c419d406ac06b98355e64442a389dac14f2019c25ac98ac0a07262d1316c1f168591049d011e10c92cb7807c3b2e8510b44afa458d03e29212e3f1f430b21808810486d406db038280e520c8e60622199818ee0e5b472fa36ac1b66070403890372c98ba8a26026502429112e114614d4cc439197093a98b30b27918f0b1725bc131387c3c2f1c0be00a07049d12de01f0ecba166261018c921f2bea0b140b1a058b83e291f16885a2610930f07a34431c68fc11e11b6e0e0b0535213581474103608a34ba82614a26dc0f348c1b022602b390e228712438a21b501b560db30705039181b8e0e5b06f984d106155307d0d988d9b4338819d01a3e0ce706bdbf8d8315014425da411e10c9291c425f812ff90c040caf472d2396d0e5c8e5e472fa1b501b560dae036c036cc1bac06f4037e01ca40e240df606f38372c96e60acb4567225681256089b02260750c485430a91c8c8e47472521b501b5606d806e3039680e68073107070fe8c97a61e6a183c0c1b03cd32f4d1cb48e5b4397239790da80dab06d701b601bac06f4037e01ca41bfe0df606f392dcc138e04c107a332d1513ee0a16052b0ff847fd01eb20c9086494657a1960189c0a270329228c897680f4644fb8fefd0a184bbe436a038280e52073005352ff50804f2e8a0de20e0703888130486188dab070581ca814d4bfd491970464057d238ad0e2c8718436a036ac1b6606fa070581ca80dfcfede0c180c7202d484aa5161c93481c4d3fcd0f5908ef432421e4509b84b716487a19c10ce48ce76031a19c419cc0674058d02c5c0a9c06a00356035cc0d700d0b06cd916f823880f46651d32d8816cc84920665016a17e9c194a09b92dc615a40a97056b03e1d09c2093a091ca25ac789e0791426e0216a5b8d101e5b941442183421be5afc130a45e41001082d2d920800864847ff81058105c082f055b22bcd173443f62738155a105e2aca0948131211de8648459d1314823c32b98967e858a027092d55120e0484058b8281e23e4281c08f0864953d382da90c92cb4b430d030d84334191a7fd48fb3458b83ef97fd63f3a26a33fa513350a270513032bd7f8a242a142cff86964b2ce219ce867406cdc9b283b101d2509c0fdf209c24b2e43ae03f4c1e1e85f1050302b6e08d42b4815acf9ce140e4b2b44370f06843703c5c0e940f0b45930ffadf97425ac963c875e07bb83f281fb44ae70fb54b18428201d481ee40f7e25738f6ea584a16500e820eb6077503e381fa44b0d056d928a095f4e376921eca28203182b6dc6ed2c111d1e076c077b92b9c3b8d2ba871ca4af60270cafea031c90fa5738eaf93b28587040502719802b3ef44f39014a03a75055a08a40736075503adc1d8c0758442d0281c164c447c647e214a107ac2b4871ca04e186610a077fb10b6a4324b2b11185c061a061b032ac1d140762076383bdc1efc07ce03f403f681634085a95a505f105030f5c4645d2b301e2e85f105030322d2c0a1ca612d6459105038866819168bc72539214a2522d28ed178e05f11feca1c791c7c8dae06d981b901b644ab843a91351a558a3b189a8c2b4815ad05020a781ec3485d0554a551216500e820eb6077503e381f940f0f458d12a9094e48a4e029441a8a487b28a248752a7d08a44d4615a52a42080088ef6547221c810ec0480039b01cf00e840b1a027082168951e8ad2056b015aa1875278dfb652a310ebc4d4694c684da02940292c950c8eb726a30b1a25239298909b8085a0200329c9093c093e074781db01d9c89764abc01a450ce80d76056d85e8067463b7e94784a65056d8f3bc921c49a7205021af11af68671033a035cc1a16823e15ac053c93f34a6103a51351858d129791d6e9c66140e04e102003291c948c849e049f03a3c0ed8085a025d2347d0d228671033a01a100d980d7608e205e801dbe8ad72507466c87551351842d010017de84a3c056d925e0921c49a7107a923f2084c15a8f254138651cc27dd6e9d268d0b144a1242ca01d041d6c0eea07b903e381f940fd202c883ef99450085a0437127f8787c2b4815ace3760a8849fb0aa304784324a369d0dac86d406d701bd01c1406e406f301cb814d48a36051b814700982090a604b8cafa505a2b4815ac056a92f909f7027d359889023cf8a467a11480e6c0e8f03a903aa81d6e075e0763021680b220eb34919a25ac4482852891f9059a029e49d9a4d3879c8eb1c1d680ee807c607e7878551e1c8d7346bb219c40ce80670035e0353e4c4c3ffc172e0b7f498f8bd28263213110b9c17f20b34053c055921ab11ab48671067301b300d7411c42f410400432423ffc3a4a85a402a2035cd0d74c09002a8219c419cc06ae06b381b101b1e06cc0344035680d640d8e036804710923e081a442382118161485624331017600c12865245bfa31b90c420b97028b0472dbfac471205a410011a1e0d73205c216c519ae0a4a24a6b253dbfc5269420041a99253243820a6c0a6e0aa308ef4324326090b280b2a059581d000eb40eb703ba03dcc0f8c0fc707e782c68930e05b146b9a35d90ce20674033801af01a9e498920030f0e8f041243e05042b4815ac056a07d32fdee4bd525d915a40b1a056b015a871ba38e524bc8216a4bc425adf39cf3bc1e0d0c3a0c90c95545bd816f8185e0c32064f81d100ec20ec607bf83f4816344006078b325884568c90f43382857a4b0c14a10c141f590ce206b13d87059a029e01ab095bc16680a78229a4577a4711218c1ac692a2845203a883ada0184281c10dd2482806a042410350fff066b847110d9886ce4338833a80d4c06ac06b981b081aae055042d8b00cd0aac37f845cb82fe910f62aca815a9e34466b036690d9c8ce60675035780d680d8a06ab823bd1ffe054402d2074d80b628aab08e8a43cd0ac2848e044702c290bb4182610b52432080088ef4324220b8082c0af3455b232c80b9821d8432922dfd86f00c0e0635064a02414fbb82004339d3ce10292163448fe43a083ba81ee40f8e07e503c3d3c94232f429402b6c814848fd71bb48fa91e31e72829940b4547fc0c28200214d814dc0e7a07b301f241e0e90fe4294232f8200223bd91d084090439021d80e6c073c03a13f79a472a14100ea500c291c2875e07bb8857a04b411e1919e8907074781d2988f8a32f449d014a009b809b71fb003a5d1d348c1b056d8113066683aba903f00c21ffe04e104df878a823c228f97aae092a0acd0649455521c291c2c8e17436a036b80db00e5a03920395ce82425ae45bd02244d7429a909ec92ca1c15040145b523ffc89e61241243d212800942094603a403b6c0eec0ef203bd23be81da6877e639e82a5c9136858a0593016447de807724773a1dc115bd1f068ede8a4e027d03b5991088bc723c2824e809c20ee7491f011c013de8dfe436a036fc1c14072904772191908c209d71c5a1ccda43f121ec1dce8772458b11e1a0665143114ac052c3aaf04647e370b6a4324a3ffc8f7ac85345c781868186c0cab032b03b1c0fe087a9466f921a5164e05f089f948621f7a03eb915bc477213b2b1f02141c162816340b1723b7a19191f7487e2427d01ca50e58846403d8a1b501b6604703a8b0fff241001d801ef60f9a07e701fb01e9eac87054b83ffc12744835241b0fbd08ee40fab608b083d42efc161c2069a2f1c6f1840c207afa1f8109f405918edf0fff90650fff049d1208d0b140b1a058b91dbd8f9a8fb743f0213e808c8062a233c23d7d0a220c772180c68b87ff8fbd00ad83eae19bf206a08f086494507814201d4d109615b604784324b2049141e0508075303daa212ce17416d4c7e942f802f4c17b447f702e5238e90da80dbf06eb01bf04e328401423c222ac08ac08ae020701d390958093a027723228477411900c54277e1d560f46449d116f915cc0b1a23e22fbd08ee40591107a879288ede8a46418f040145b531f248faa8a72053983aac0f900f46449d013848b7cbf1823b7a2c68149c0a461f7a11dc83c94831e152e47bf63e823d2d7e87151e16340b17223e075640f4887d849963faf82c502c9c164c059123dfa3e291f16bef423b9083d6066486557de91dca1ffe07d107eb01ea90fe287c207ef03b281fcc0a9723d3216287de80faf427082b784ba08bc723b9083d43c9442bf427d35d8a3b7a293809f407b2449d013848f28479623c0a35cd1aec8671033a019c00d780d4f8f1b068463c90d0b83662366d0ce2067403530339c1af61d3a23c283f198eee0fbb458d102817de91e0a162e3ef4206122b4a3b951dd81f8c977e116a11ddc1f768b1a1f7a03ebd2c38de3208c91dc6162e20615f7a02b6c0ad4e3be08e0417b11dd41a817d3219d01a160689068b81a500d2c06a206b7035c81aec0d9b0368c7568477a19217de8468702952286c0a1c0482432922d3c8d0a2d9e1ffe473a639e91d2c0fe0076007bd83e681f9c07ec164387f1866f81f441fac07aa43e103f781d940fe6233611c291f768b170232107307e343ffc0ef48cdf0efd040145b523ffc8c7a8bc72381a1280128c0748076d81dd81de4077a477d03b4d0efc893a2392a2c687de80adb8cf304784324a1dc90c540464027721bf11bf486fe436a036ac1b660dc6072d01b800e5407180477219198e148b170773a161818e4046e02be24ac4657cfbd08d0e0adb0295317dc1436050e2c2d04784324a3ffc8dea46e24507814201ed407bc07bda1f000f84bfd942709cd0823c219251ffe0b2e02cc01f201f960fce47e983f591e96c66c1feca3ecd1c74862a023201b501c5615f208028fff236c2209c1d7c07604765311f1162e437181690fff236881ea91e9e8f4e07a301ea5ff5c100516d48fff235da29c814e6053a07cb83e691f3e05c205c501f4509c2093a22df22c687de80adb07c3b17dc815b0b1a16d4864947ff91aa10c340c36061b817040fe08fe64323319b00e548fba46d5811901bae0dfa0433b86a87ff91a95880e1fb20c928fff233881fc51274467e07dba11900c544678450b014480a22052a6343a2c5c0fc0c68b46dfa1b890da80db3072d01cb0195e8c720c8d08ee442f8219c08dcfbda7de84684456945f78477a192140c21e3405b3a33291c1c3ffc16343ef407d5a15b08bee823a08c8062a0bbe82da90df809df42ea4633a3360138412743feb23350fbb858d10dc5047423bd0c908ae602321190d162e38660bbf1191486860a6a4515814a91436050e02412194912360b4f033082d991666059e455785e890da806da0373037580e44085f043384d457decc059448d30125fa3428588c8014aa7de843711030c209858b83f1982f70e961ffe463203bf01f441fac07f143e103f781d940fe6806908675f950fff22a6118a01e9e8f4e03a703d2c1da60f4603d4c5bf87ff918850eec07c807e72fd0c8a8f108a11de8b6a4324219251ffe45f04515829580a580a5a0295317241436050e024121949169e460845c781720186e07f062112480416343eea08028b6a47ff917d88bfe894603bd248048bf61dca1ffe459262dfb16f916343ef4056d82d9d0ad4cdda0802847844130209c115604568bcd0401423c224e88bca88260413822ac08ac0ebe076391418477423bd16d4864947ff916688b1e891b2289012091436052a62e491711171e05c8030d01fc188449347458b82c680e5887e247dd236cc08dc0464037108ee85b5219251ffe05c605c7457887ff916cc8b24c5b722df0ffaa2114100516d48a72053b0207c0b84302a1f150b1a059b8fbd086d416d208028b6a432423ffc094204a204a301de98a5c0ed65ff0828bc12fe0768432930d8538cc0b3b036a01dc11c8c0729056f0323d86bc185a1ffe459122cb1042e2ca43ffc09c21fb21ffe04e107cd441287ff813843f8411e116d4864962c2a1868268e8729600a21b500a22f13608028b6a62bea1280128c0ef202089144a2a342da90c928fff22b8a17180bec0bee03f631089184e8b1a227f8724a2ae029a90a2405110200a11e112148dc643722372d0da80dae06d981ca40e3c0e5f0647a73fd09d409d60209454687ff838290e0c86d406d7039681cac12c021ae114211f348f8b47c522c588198bef486d50fff076d83da81ef6923888490b1a1f6706496298a37191b8e8dcb436a036ac1b660dbf070501ca41b7c0e5f053523239191e92c00657a275c18e6047211dd0478448521446292c236c8a4c8dfe436a036fc1c140729228788ee846d89eb823c2192512148461027621bf11bf486d406d581b781cb406e0039504b0011dc8c8e4647a11c9189e497e0a240c4f200a134785352275c647c15b8ef6431de1f9434c81a6e04e209e30e3a072d1cff86dfa1b890da80db3071d039680e5873fe1b5c0fb6472b435c85b5219250c3413474b2687298e6982da917ae0bde0b950fff04e5027dc142e04a42229a2f1c38d684bc433a0347d0d208d264926a1a500d2c0d6e06b9035d81b3606710673019d814560522033801af01a6c06a406c701aa4894407f003b001de81ef60f9a07e701fb00fe28a0707ff82a5c875cc4764569015a815ac093a180221628162e07e0625d226e82c383c7b89710fff14a78f3b87ff85df814d498150bd121b5026a28dbf06d5236bd1b5606d806ff837dc7fcc0f5f492b03ced12fe044c0262221dc228c2a5c875c8bf22230911d915a4056a056b0e1746adeb8dd1c72813840b140b17058d112140fa20eca07f303ebd1f8c8fbb449d10bb8890c844c060dbc6594a78f3f8200a2da9140e0cdf223ea29cc0a743e70619b44774200a11e1115604560763c39c93b2a7a58477a192188c88b17058d1116862240b664665012480b5086524659017e813a48b7f4a8b02a282a94fbd0814031120b69040145b5212840efc8cdf02708554622b50ea017ee0bf60312126e83b4249580a30ff1a1ffe443143ae01dd80f900fcb07e723f4c1fac8cdf050382a5c83502fa6433a01a500d2c06a206cd813840a54c42242c502c5c16340fbe608d22b781f4ec3a803d7231dc26a29cd4191d04784324a3ffc88428a0f028403a981db60f6a07bda1f0919be04e1419f0f6f458d10dc5197c3ffc881407f003b001de81f3407ec03f8a281c152e41a817d3219d01aec2c8707ff878581f6e8b1a0bd01034d15a4056a60090b6a620322e3815b6e17687c243a9477d01df919be0a07054b906a05f4c8674068581a500d2c06a206bb0366c09c243ae45f902b6e1f8d0dadff4418591c8e8e4a46d581b601c0c0e0e21f221628162e0b1a0773a425c3b94fbd062d0436d16cf040145b5229c80a740a7607cf817080fa28cdf050382b6c83502fa6433a01a500d2c06a20270824e80a548a2b21d722fc80c2c8e474392239291b560dae036c038180e1c0716038e039381cac0e0e053530ed50b140b261f7a0a3dc0ab83e1e0c928c8f432f028a918bc846209448af78f61240e112fe84ce1f97a94f856dc399832424958145f0e0e11de88ee4238011b811be086703d92fbd9145ca3ca1d66893a217f08ee85b5219258720861a061b03b1c1fcc8cdf10cd219b8200a11e1806888ab07652337c140e0a9720d410dc90b140b1a1f95075884bf9019c329419251b4e86d6436a036b81c8c072e25a9064942384377822e15358913023b9195e8a2785f50ada7e1121954569015a815aca7b224c419260ad4f00609ec9366191d0adb828104784324a1bd01c8c09964615a110818344c160c928dee072d3fb3830e02fc865d418a80a02323e17e632ea167441160b380cb20ab106484318831980ca48c3a16ff3dd20c91064944efa13b10c58166e09c9064842da244005b3c2f6c184c0c1f0308817a8b47c2b4810de086e07ff90cb109300932029481498149e0b5f219803a1c1d7e0ef303c52eb1d085c085b204f056a056b0216a1874216a091c21681ffe161c02b502b588646078a43f8a1639e77d0c390b1c0a9e03b201fb80fe407c103f501f401d160efb03c623f781f5e977e1e278de301e5e87b2426e013ea12fcf3bc0f12f9ce08028dd706f502669132e883f12b5046403150191913b68c7709c906464371236cc396436fd801a86d4071d3fd98200a11e108c408c70485228dc14d48e0a436a0369c25a4885610550478452f814c80a681018472d2396d0e5c8e5f436a036ac1b5c0db306df81b981ba40712071981ca00dac0dcb216b105d421984e5e0802847842310231c11d4090a4415216a8085205491eb5a15a121580589451b8305c31f508e16024093a057302c680f22b0ba411d4277056d8e3bc7eca40c20f6f02d9d0b688b33214190ac1847090e00f37a82e0f52c8cbd248206495ab810a501f5e87aa4765024e82efc271910140587052f8378c0bf60f13c7b3207b24797a29a972e41c654515832bd249a8661051da9048200a11e117a63fd9471d21b501b6c0e0a138ca22ac08ac08ae020701040120c0eae449d28c185b521925171e061a061b03b1c1fcc87e2466f8281c433405910c8d040145b5219250b140b1a058b908a10c340c36061b817041f748fe643d4a337c140e0464032321ca91b560dd706fd0e1a9083c13ba24820401423c2d5c084a488ab022b03b290eb0bf2a5feca24e8836638ea0c92b85e07d7a1ea91f8c8fbb4232024e8789e17a260bd8587052f8177e0bf6107791e5e86d4097a2f5ec1b6c0a2b1f15832bd249a86615209040145b5229c814ec0eab040f817081f0e8f8a43e8a3d19140e0cdf0232024e8789ec0a208028b6a6104a337c140e41894539029d81d560f8a47a323e2d08c8062a057d238ad0e2c8718436a036ac1b660dc6037d038c81cb40734070581ca80dfc108a1fd73fb783e883ebd0f548fc6476503eed15ae050002321073083ea8a5a052f042291b96b3ba5f82236cc183c0e5f7c5141de468fa19c41a640d370271097412f44977e0bf6105ec4050161c1ecc81b5014d4b78c0477236d87c5607b244658489479fc25dd12b641cd079fa71dc095c0f2f43d9230180a2041b2423801830182e13970ad7905d0b1e4306e0dec100514be0534080c239690e5c9397436a036b811be0dbf037e01b581bec3ff3105541b20797a71940f648470051b04e5c7c501767484501b52080430180a200c2a59dd01c912cbe908a06d70237c0dc223ba08008522052504711249a127b03662366d0d9c8671033a033a80d1806a606bd8be987e681d3a025e225dd65228b5e20c7220dc129e1f040aa50400440d212a9109e05d00aa50401423c2281c7fac88ab022b03acd0eb0893a0eb0a23b92456ff66095c3c8812ef177d1b7f0649460d828ede284f86c6e34dde0657c2cfdfda42da918549501460d82ef8167c155542ea031580cc08730473321b500db006f106f58130493ac2c6ce0843018b07c2b7876fc19c40ce80d76828906bc46bda19c40ce80d7306858366cf1a479c880c61e8902da22d9d27e6867103531e83861f8b7f8a7a988488701032e05042bbd15dc8620117d4030538c903485e3c03082b540c682708ffae0184138609cc15a9e77c1921190c8642461d92cfa0942733080c4fbec8efc19210ce08ce74675a19c40ce8067603640366c1afc1211064321909187c0c3b7adf0c3e16ff04e10ef611df897f055c845581158477427ee017c3779810c377e1e2c87f244fd95f582da257c05b3c4844e0843ecd164cfd0a1a6c8ce60d930fff026d0299814ce052c0297014c0821a84e11faf0fff2085213843bd4138607fd0281417006bc440d279640ce20d1f06a3835ccf36c36fc47743ffc0fe00760077983de81ef607cc07cd01f981f9c07ec81e7111b26a70fff04dd01378137e0f3b4795a1e293c941e9507d5a83d481aa07f1606c8be99529e1ede1fb2819d01e9e85b445b3a342c16661e6f17e88fb782900291809f409f7708709fb02f43e8787ff878581f6ec0cc03f02164421d24d4621c0821e3ce4053c09d221545172f01de0d0806cc3c690649458f10808200302c8816885544553a19d00a8c0a8e0673835ecf0c416d116ce8b36059bb7f88685835d903141a991a9e8671033a01a11035c16d116ce85a6813106bc46bda19c40ce80d7306cdbf6b8673a406504a41370136ef272080085544553a29f80a7c081a45478b7f8affbd5385a711d182211223832422f9c17d4407e43ea214a0c1dc1a111a1c8671033b035cc1b3c11c416cf089612150729472b21b501b5c0e5a03923e678324a38c81cb412b3195f22410f110e5a039a01cc40e0cfe8e7ef83c5a1f1f01da17642dfe7ef83c3a0ad43cef807d0d1f4348a19c40ce806840366035d8f3acfdf03c6455b05bfcfdf03c14fdf039c4fdf0765c2fdc0a1c262a7ef81e227ef83c2a0ce08ce74338819d01ae60d0b06cd9e75856722b3d0b542a5a0c928da7436b21b501b5c07300397032bd0a2447d61b4e8db2436a036cc1bac0e3e1ea984ac862d018b0605c1d680ee80fc707e781fa93c2a951e1f4d0649452b4018856902b587aa2f9967c3c14aa1c7c8db306d9135389a9a422c397421e89554138601842c580b341d3626a90adb7e0f121109862fc190c84897745cfb938859986609fe40ceb8324219251a3e86914338819d00d9813e906bb0194916cc8661059984a5c657c19884f34265d0a384b4e15bcf13e7fb2466a0e528e56436a036b81b8c0706274b3feb7ffd0dbf437121b501b660e3a072d01cb0857c4d4d1b4e86d646d921b501b5c0db307231337938c87ab026a28da7436b243c80da80dae0613a1ca40e5c4d1a0802883b020f023b909d8847009c9124d093d9cf9938cbfd9858d02c5dfeb431dc08e027ba18ee047004f7223b913a6271e0a2c27fa42570493423888977547f8d9b86393e7188b58b6a85b529c70eacc2da94e38fec20c92851c063b832bd189c191a12360661147d1cf944bba4d2419d684b1033b035f85bfca4e9488c31c816ac046e0323223b90af42c3e0800927b0926812f112ee84a63a6f0c77023809ef8315011905744191a08c4feca38ba32be080292e4123527191fc21351823c2192514ac051102890fe4912148caf423710c584cba11004ad411e10c92bf99452b028ec14740caf4485231380c04479208f08649453522898144e090a49908caf823c2192514d485110289153284fbbf348338233ad0ce20676068f835f83a7425de1af6fcd21b4e86d6488d81b501b5c07d8439481cb8857c2b6debac2b782bfef99a0e70bf67458d0fdb10b34053c055921ab11ab48671067301af01a9c758e4e3c1cfa0c9085b445b3a2cd8866c39f9164cfd7a0d988d9b4338819d01af6896e279e13d63a830b6a538e3f5b9facbf5a856dbf4288e23f5186b9a35d90ce20674035e0353c3a7415ef3c61064842da250c85b3c167017ee08ef455b22d9910f64796180c08872c7f0b6a444527380a81c1191f92c4d451b4e8db2436a036cc1c8c0729071f120c86d3a36c90da80db30394838f8854c10013a741349025e265984bbc21ed488c219c9194100508f088ab0200a11e1115e090602709cf2823c21925165c059807a5a18a8ffd430ad212e0f8b398911fd13b5062a0647a47f427741925164e0aaa4385238591c2e86d406d701b601cb40724072b81859185693474306105b9f7d91db9f7d935186bd81b29f7cc37190dc88dcb436a036b81b660e46038f0397ca7441b59267046662422321a0dac93382899040148470478856b1ecc828702fdc65d4fb7c7dda885a77a5085b2c4f040042f40c56510b6042e1f732fb6440d413847dc4885a1f45bec89e62a130810b4fa9609b404dc04dbbcc5832421af00d98f5be0c9086704673a19c40ce806a006b5835cc0d900d9b06432190918740c3e032928fb4198c16ca080086484d168fab036ec2397025e225dd12be095e05bfa1af11afc8671033b0343c0d8c06c8067583219103484a6020d020c81896865a065981229485c1001479c04bc44bba2e7c129e095e2d1b08ef4324271ad36ec23970e3286ad80ce8186d069f81a881adc0d9b05bfaf5e80d788d7a4295219c419cc06c80e5a832190ca49a7442491c958e35a19d01a1610d01f428ccd4e3bc2f382dcca6fe09b809b77865040146d3a1b590da80dae020f036d81bac06f406f30aa5c4ad4118848d424ec1ddef5d67aa212397ccb060c26ab0c1b022602b390e24871446d5836cc0de40df379251d210c931d2e289d086e03c401e081e2e074903a503c580e700f0e078383bf91e148ecb1ec30f8b10a64050003c02285c7ca0866c247908e6091e227f84e3207814bd12f8f926a286d40300846651c8c0c2a45e38306c788c8eff44db3dda85b5219252f449351436a01b5923328e4606d702f1c0e5c3c464657a54050cc20bf205ff84749efdc2399f0d411e108980a3a78910dc646e3a1b910da80dab06d7039181cd4071e08f60c2a82870286c0b3c5a3a21f830aa0c92a961049d05df870cc386714be080a04e32161c03c625fb0203011c6433602f1c7ba20780450b8f794195e9501433082fc817fe29be45d78f7ec788c0781428e3dd88200219210d9086c94338833980d7806cc067f034d81afe06d005bfa194909500c3f097ca174513a48b3b059b020d845fc2da90c020c2a460d8305c1dfe955544db02e987bb23d660f0305167ad53dd71c9b977f823c22958146e066042d0890a830f3d70823c219256f1807815ecc829a914563db10657a19600c023972461522ccc0b420c1b060b824291dfe9555448d826d8172c1b224292043417ad40d0b4321219d018ce0d7b16ff0401423c219250cc20ca6028f028ec2a02890a477fa2ffc1216046104db0f678190c861c04efa1078256419210d90bd60433881438958411e116d48649428901444195e950144852183017fe0b57044b8a6f9177e05e019faa15a11cd686d81c4f09f314b0824e82efc161c03c62406009f809f603c02de303c0c1805995419210a1c0a1b032921679491c57fc79f23d531e7914e88afe0729861f819490c602dfe0bcc05e416ff0471215506ca5eb0219d0126447720a2c3c465e1f81b2921a0067423b908ef436421b290ce20674034201a8821a0424218cc190a08f0864946690125851f42da917acf3d22466f53e0bccf11a16d4bd434603018001e148fae07c38f3e42bfe05ca45eb0f3ccb0fcf4fc1e2e07841aaa0f0a9e9ba221c1f5c0f871e7c8f3c8203015ff79f1040145b52f48d14e40f9f07c3a595d2c348e1b438721c410da80dab06d9839681c8e06f60a80a289c12f6564279f23d1907d70f3cc185486165e7c2306c1c7486d479fb3d01452d8297c0a683d0c42260306c25dc84514ac7236d912f406d43d7715fb436a0f3f4289c8da7436b21b501b5c0db6037a03798b0ac30a90c2c8c1b0afe01bd012f6144e4b0504cc8afe0e4685b5230a90c2c8bbe02f705ca880c21cb91b5c06d6289d096b1e00a136809b809b71e628f38579c8bcde078f83c9de5a43ffc1ef60fce79690f3a079903cdde50c11e10c928c1b1e680f2d1165c0b2f059903e9d180c044c0b07a2b3d239c386e08f086494507814200a1407b6444381130180c09b25e5a899a8200a2da91ffe04a00250812880ef487704767a1da1110e044c06030306c099884d8496606f485b5219251ffe3ca145f7017e01d7c07ec45c383ea91e748f2a4443811302b4833344228a296c792a36da1ffe3c9343b023b1c1d5c8e97474d2221c08980c1b1e03024e999a41b501bdc26ca1274f2420980044c2cc90fff1e3d03e681f568f2b479da221c0898605a0c908d1f4349219c419d406cc06cb032190c84863206338194918745bb658e8192616d4bc3242e0817101f5c8f2e479f2221c180c044c060d81145666886dc46dda337c1b5c0db303908392c0be4185216d495804abda9c640da80e46061522ffc0c0233ea0b9504784324a28e81476090a46e32372d0da80db307230397c25a630aa0802bc4c16d50dc612153c3959d1a29c80a74c04a1214888608a30648464321909187e061e03190319cdca41a111a168671033a01b201af6e75e08028b6a59d1a29c80a74081f02e130f485b521925783e079103c923c694e3220280b0e0306c20300c2b4615217480c0205ca4657a28ec67d4560216d486495e0683e1c1e6ca71910140587008980c1b080c030ad18549598430101784195e8a3b2fb9040145b52eb3514e4053a040f81709cab4296c14be0532029a055a8228c3ffc71de892f0499014a40a42052402930ef4877383bf243af03ddc1f943bec1faf0fff1ded0efad0e7807410743a1385de4c3ffc77be3be41de4a14c009c207f076af0594075b03ba81ee43abf71bb050403a881db01ee63abf71cb0400422901cd81d1e0752075503adc1d8ce4020800893b073783a381db40ede077581de00ef8e40216d48fff1dce0ee7d171e0c2e074501d881dee0f7e03e701fa01fb407f047d724341492006844685a19c40ce80d1f03530339c1af62fa60e9d03cb909788977444383018128e328c04ad8e8e013368b7f47f32297c0962095f4e5b3b8a1d63a281ddabc2f981d0c0ebb077783dd80f9407e407ed8e17521a085e803422342d0ce20674068f835ec75724c32767a3b8043ea2ecf076ae87ee4299014000bd033a3735704004477aeda910e4043a047f812000e88073e5dabaa5840a64050004ff03a2d6746073a473b217a01ce484a41d0704bc9daba14c80a0009fe05038ed816746390b42f40e6fdcfc41d580fac0f86076f83e981f5e8f6b07ad2e66c7a3c3ffc7670bb494270813781fbe0e87075f83bcc1ef407cc03f303f5c72043cae08008fff1d9e0ecf470bc0fdf074383afc1de60f7a03e601f99c804e5ac7c3c3ffc1f2c0fd754b087d49d63a1384759685e81d910ecb5759e39ee1d8b23e58759a1f52764e8f961d92880a02c38101875713b165d7439ee87cb01f5175d6e6ae1cf6073e538c880a02c38177e14be05fb020303a0a59d18de31d5c419211ffe3af5468fa1a410d2486710673033a80d080d2b06c30365875ac0c865d740e9c575fe3ae00868219302cf08b9a0bf90f8f07d329c644050161c0bbf0a5f02fd810181bc63a0a825e225dd74703ad61d740e9c575c08f8f07d324af12c38177e080c378c83aa01d59737ea0280b0e05df82030378c753f3a71486823d9c1ed68f1e4b0e05df8094810181bc607a09d678eb4421a08f671d668f6b87c78eb347d341d500eac961c080c33a387d7a1f4445a833a372170fff074383afc1de60f7a03f303f5c0fe290d042f401a110ce20d1f025e2e8e04bbc10010c90b90b42f40e8a8753e85bc05bd02f9c17d60650032883ae80f288f5e486821a111a168671033a0347c1a540ce704bba77e09914100111de8fff1d38a2058102e08a7022a011f811fc0ebf43b08201c1d2c8e9e5d3e812f112ee894b0257012c40e988b7f460d81af11af68c2a4338819d017e4067a069501a5010fc47ca1a3e86904338833981a4e0d37067b013c9244a087e0319025fce424100173dc3a46468fa1a410d248d2643388339819d4067603420352819ec0d2b06cb01aa474740c8643212e93c21a08f5b47932319c0c6816ed44a588ed817340aa644c721521080421fa11de8648450703c791eac8c670b76a252c1734262a097889775d1c0e8e8747a10d043df03c7938ca3d5a1f9e0f5b4e328f2687b301f18868410010d088d0b4338819d00d4c06c806bd857d4190c864245cf82ee838942dfe080088ef47ff8102408140872021d023fc090007420743a1d101ce48e765d07012f112ee894b0257012c416fe8e73435e2306c0ce20c2a469502fc8e5cc1a4939088cea0319237c8200223bd732839a759d18466972168bc71cd58e6fc73f08872021d039c90e7484a4025e25f342624100173dc39e8429b029b81ecc07c605532434125921a9a0800893e076b81dd025ee931621a139e345b702dcc257416ed097939d31cdb24af01eb68f4a425e2347d0d248671067501af01b2c0c864321230fc18ce2dfe080088ef432421418141c07a0478f23d5909481c6b4e32a19d00d208cf7034b0339809888d36043f210604e74100111de88a6022a03a591d3684a4025e249184e7443410d088d0b4338819d01a3e2fa6025e23c6d0f1c84a626cb064845f382fac674e1e521ffe0fdf074383afc1de60f7a03e601f981fae07f147a7a3d7d21a085e809b2a1a11094c0671068f84bc823c219251ffe3955452b028dc0a380a360485232bd0b42397207ef83a1c1d7e0ef307bd01f300fcc0fd703f8a3d3d1e7690d042f401a111a168671033a0347c1af6097749a48257c5bfc2da923348601061521981177c0ba6537d040145b523ffc14d60a72029d039ec0ea8076e07b383e3c1f2c0f9a47cf0207c0b8410d04685a19d05f4c0791580930f487ff89c644050161c0bbf0de3014d4b93707ef83a1c1d7e0ef307bd01f300fcc0fd703f8a3d3d21a085e803422342d0ce20674068f81b201af6097749a4a39885dd0b7f99d1846692efa0b6a4324a1c081c363921428a032bd2a02935145ff836a91b5e85ca46d581b6018f405e106ff837dcaa1411e116d486494515232fc0c020c2a45df0a6f9174e055c45630159026a28daa436b236ac1b5c0dd203720242911b624ba1e5e87f2077d81fa81d1607d003e081fb80ec82fa6480c90d0886821a111a1686864338819d019d40d1f03530339c1af61d3a025e225dd65180b7f53a696c39ab7a27cc149c05200523013e813f609f71c728e375c6943ffc1d4c0edb07b503ded0f848cdf0270a7a987ff81d700eec07c807e583f391fa60fd647d3a337c09c29eb608028b6a47ff8e1fd094004a104a301d201de4077a477d01dc10efc8ed3476b2337c127404e11c5321184716838940535238291c1686d406d58e1411bf40c4f13b504784324a2958146e051c0485237191b9686d406d981bf01cbe09da46278caf823c2192571308a56051b8147009d886fc46fda1b501b5c0dc6072d01cc98ba4e25014d484ec48fe0e0b823c219250a2405111c45813d913d68c73046d9305823c219251bfe870046d5836b81b8e0e5b06e982429195e88976f750b6a4324a3ffc70ba386545c781868186c0c370763817040fe08fe643d4a337c433406465c330e19c10ce04760b31a13b90a2012b22efa375a2efa1bf21ffe3855075703ebd1f0e0fab42708337d3d2c2da91ffe05c6075f01fb11fbc8cdf0270a76b9bcc2299814ce052c02973843823c219251b8c0e5a1c252a3b0485419251cb407340657a31ccbe842dfd181e134608f08b6a432423ffc09c209ba026f03f7c0ec00ef307bd01f301f3407e607eb81fc51e9e8f5f479da3cad6fec8658062784d4510ce044e06d3a36a90dac8db2436a036ac1b5c0db3037301bf00e52073006e901b901c7c378304852236c125c8b471c05a11d80c8c8c5f063b01729172c0c07033022ccdc0042da90c909c1344efa2e58180e05d403302866d16660c5f02d9235cd0ce206bc036605a0d16fe8c0f0ca508ef5afe06488bbeb7f49b4008ef837301ca42fd837b8433881af00d981d3a0227011e116d486484324adee46f6886ba46bb233980ce806d0034884d451b5486d646d9236ac1b5c0db306e901bb81bfe072e071f032bd0cc206525bdd02429110c0461048d22ccc10be37be027c223ac39fe8646430e02e98197485ca42fd02ebc5bfc256c096884ba45d791ed846da8f19bda86498324a35cc6f688c7358d5064956352227c08f0b7ae1bbc090a85b52118412348b3302d922d1c26a28daa46d9236ac1b6606ee06ff839a81c7c0cd34307017292aac0629027c223ac323419251ffe377203b003e680fe28f4f47afa24e82c38177e163a011e16f0285120535228dc2f4486d4037305e1d110c04612ca106494657a14702efa04784705029a90a221787444b8236c16ae092e49a8a4f906e94100508f08b6a5aec229ac14e40a73029d029d81cf60754075581db81ece0f8f07cb03e78103e041202e102e281e8c87d143d62c04812740cdf03c8adc1c6e34372a1ba08dd1c14d4851104852225c11b628f0436a0386c1c6e302a2cff0e0a470721b500db00e5a07251501832c0144814d48e0a4705a38390da80dab036c01c380e620e4a02ae2a3ec18548b331817a181818360b471739216c918be5a1208f08a56051b82429110c0abb470da1c391c3e86d406d581b601cb40e4707330a3eca80c37191b9686d406d9837580df80e0a072301ca41cbe04ac0a80a1448189e0a6a4e09a276909e804760c8d06484324a2fc80c0236b846e32371d1b9686d406d5836cc1c140e1b071b839180ddc0dff0389039a81cbe0caf4330818300a380c730669a30ad159c8a6a45a382f1c1116044c03cd212d009ec84f844e98232c60500f8a547b82ae910ee36d648e8a2cd8124c920f0ca508ef4324216c91ae686ba46bb219c419cc0674034201a281a5c06bc036601a201a5606d006a7824980ca4898e4241232e9096c094b0245215d8134c95b645db0aa6823c219256c62367d460f0da8d0da80e0a05352144412148897056721c491c4e8dab036c0396c1cd60caf4639b3f58477a19250e220e5a039a02b3915968caf444581130168e05a906398b9c92a4c8f8b59fa8242c110c04610465829a91c1687064475836ac1b5c0dce072b024690c8c8b33030e0d8090ce20684034502498241419256ce686d4072d01cd0195e860c0639830ad67ea4b86080088ef423c219251b6c0e0a0723029a9185685110303018301836090a4657a246c112e08db072da11451b56087706e901bb81bfe28c44497212d013a60b47027c2c0a018be0f8a5b1c81209166e05b246b9a1ae91aec86710673019d00ce006bc0b41a1a200da00d4f0e9d0472d0914862102bb022e82b6c93ea154d06844685219c419cc0d7306d3016c919964746080084784324a2958146e051c051b02429195e879a44858221808c20e5a581401b501f148db60373037580df80e460e09a1145123484ac030e0222c166604ec44f384e5d0b220c8a07c5a30ad0c0c35e11afd0d7dd14fc36024338819c01a5c081a44af09a68477a19211ae60d9f02d9232e816940b4b221b1d3a44b7849f46bd42a99151c05461af7219c40d620d73057722bf82d94100111de8670034201af0103484824adb22528169605d142d9242ec6bfc23bd0d4c8d4f4338819d00d080d76024122d2c2d94d5c0080284784324ad661115604560457010381d94874e474fa9fcc127435b7430082ffc6b7c8bd3063b0748d1c8c86d406ff039682cdc27ba16d4a95d42e52147018e60e3b496589ee8324acad06b5228eb452b0144851f08bda0e91a73041c8c8caf436a031cc8fdc2da90b800c17063b030a91c8c8e47436a036ac0de20dfe06eb837e8552e09ee425602958276411e116d4b582430082ffc2c96093a138f01ec90f54a9be52be297410bc20bbf028e05dfd0a221786436a036d867d45e26127404784324a9c780f6487aa54be05870405015014653014484af8977f462b828dc0cc085a12f0f0cdf45af040047ff8d06914d605360537014e016fc0e7a075383aa81dbc0f6603da01f181f1c07c903e501f311f3607ce040502dbc1f0c84e11a6e0d52d110e1bb919d1a29782af08dc64abaa1b501836d4f60f20b5321aa12372d1b660e5f080c0d4f06a821f422af0d47e1b8ca77a436a0305c1c8c30aa0cd805e80dba02a990f8886a9433b034980978b32e25730db646dda1b501b660e5a0725840604fe61d2343e822f1c0cd81b74055321f110d52b3b2033b04ae512ccd469178e05e803e82337cece42a990d4c8d4e46a7a1aa50ce20ce6033a019d80d080d2e0366033f80d100d2b035901a881a4c11c4025e225dd0948095b0ddc823bd08f086485a750114510ee088604852246c09048a1b0295228ac2aa20f334519026780ca484c6459d832c809148aee047304608477a11e11116044c044b83ccd1214890b0241214600a5489860269218193b3c2fc8180c060105ff81e412c963462444581130112e0f335a52a2da90c90864946e32371d0dc88dcb436a036ac1b5c0db306db039181cd4071e072f8172920300caf4e91a1984178e0bd305532d2790fa086a646a7a1aa11436066c0338819d019d406cc0351035d81b2c065242952321919660a2b38eb047844852242c68f2349e42f40a5843e8423bd0c908aa643532353d0d5086a94338819d019d406760342034b80d9806a206cb03498090491c4025e225dd0a3012b94257014a91eae850e04c3013f80ca484d243308198852ba864203e82337d970c23bd1b6c8dbb436a036cc1cb40e4b080c0748d4fe60bc703e822a990cd81b7403532353d0ce206740342035d80904851838b90b6a432421925127417ec1a1d011451b6c8dbb436a036cc0e220e3a072d0392c0b9490180657a748d4fe6066105e3817800fa08aa642b4219b00d4c8d4f435422d1c0ce20674067501b301aec0d960329216c91966321a08f08877044302429123608ef44730a5840fa0866c02f406dd0154c86a646a721aa10ce20ce6067501a1019fc06880695836381b2c0482481c03219143604600625a2cec245419211ffe337645bd02f9817ce0beb0328019440e840eba03af01de01eee0f9607e503f5d1fb405b603ea2138412741bb919d181e514e3c07ee4336017a0674e89ca19dda180417fe29be4b25860559f8411e114ac05110669a2d5c485411e167d4045159e62225c0a225e1e08028b6a422082218156e089b19ee820a91b54919946d5817800e242b3a080284784324a215c08540ace43892389d1b5606d806e38396c0dd4090a4657a2d5c0a3c24ba08f08451444b85e1d2f4486d40373037580df8072604338140008c204ac04efa2469167e4e6e665ccea61b8c8dcb436a036cc1c8c0730072f85800a80c36d91b6e8dbb436a036ac1b660e5a03988392d995c1f6911cc61de0f4c92940f6125f3425e42da9180c0887138f0ce4c666884514f602305c18360db646dbaa6f90da80dab02ea1eb085b521130112e33810e91a30a9182e056414df22e9c0ba80abb470da1c410da80db3037881bd8a9b411e11c8c8e47436a036ac1b8c06f106f50242909820a26133508ef432423ffc66b6850405050282c1cee075003a903b5c1db40f6707b903dd81ef487be07bf023d81ed69dff427082f1c3bd407c1466f82f4d3d1c100111de8fff197fa205808a408fe074701d440ea80eb6075d83afd0ec207620403810180eac84e1049d06ee44e3c07644336017a038200eaf599883a6d534c074c42260306c66680e9642520a6fc09789b76472f0c0604438588c6154cca4537c8bff14be080a02c38150142891600832421925175e0c17198383a59537e20280b0e02dfd2dda0c2a435e235e91af689774300819c419cc067411cf032bd1a8e06c806a58366c0cc205400643219090ca48aa64e4aa16002a443018110e051006152392d2cbe8db30225136787ff8ca150cd4066c02910292865dc8594075b83bac1ee60f8f03f201f990fd00fa6538f07ea87ff8743c65588c2e076301df01efe0f9e07e903f6c1fbe87f2538f07d68200a2da90c9285c0060b82f4c185691990e8f239191c8e8724472521b501b560dae036c037181bb606fa0388838fc1cb4073406e70375c1bf4070e0727039581c1c157813d0820a90958044a02a5021580ad096710e9a82f1909c80cce082809da837a237a90da80dab071d0391c4e428c1718550fff08e22493424f606cc46cda1b390ce20674067501a300d4c0d7b0e9d012f112eeb291439b039bc0e780e7b03a083a181d0e8e8a039f29c78745c71ac6510328c05bfa9d342554635c20043d181da6271e1e8f040049aba1298b61c100508f08b6a47ff8c5350828093b02500128409440946073781d201db60eeb03bb03bc80ef4877c077d0207808220b8605c581dc109c23159466f8c9441d9e8c060443813310de88dea437b21b501b560db306e3039681b6e0e470388055e02a02845146152225c0ac8090a42d0855e8477a13085f4c8674068581a241a2e0694034b01a881adc0d7206bb0366c0da231bb45730c8d01da68a1702952a80c09048b3702d92c7710da80702070531688477a11e10c90850118f321b501b6c0dbf037e038281c8c31fa02d922d1c63a0048244858286c0a548a2b0665019490cb01ccd452f0c824121488970228a21dc0914845802772187023968bf20aa8818590ed08c8a13fd023b911b63b5a0c928dc746e5a36ac1b660def07350397c195e860c0e2e8334d0ed08c7313fd0ed68477a11e10c908649459b82cd809048652448d8a80c0cc2052a450b0276909d88c4f0657a397d1b660dcb208308ef46e30396863b805b2459b8c73109048a161501852a8477a1921168e31d002412242c1436052a4665019490b50865863150648550182d3c2dc414aa11de8478432421925166e0b36183f212090ca48a86448d819841c1e890a4657a36b80e64a3ee0ee4b19d02d922ccc63400ed34280818a812740b260232013b90df88dfa437f21b501b560db306e3038a81cb406e0038c0c62511dc857c45858572850b81290622414aa11de864845a38c5bd0da80dc6072d055e063120ed3450b814a9199404920329212090b5086580485815f98ac411e10c928501031502c9808c804ee46fd237ed1b560dae03700382c0e54073204772191962e60a6a49480333c51f8242a14ac0512028884bd18ac41bf00e040e0a18b4214040c54046409dd08ef432423b4d142e052a449d0281c14560cca0249029a90ca48482432c0242c51548f7c3bf411e10c928dc6038401c441cb4090a454b032bd112e060c0ad104014477a2da90c908fff1802229c814e6053a053b039ec1d56076e07b503e3c0f900f9707cd23e781f3e081f02e102e281f0e84e11814a337c61980f46587a01e455f4c8a1702520c3880ce80d0b034a01a580d440d6e06bb0366c12740a070295228ac620ab11202d923328092430f84329212090da80658048581c08515419216218059e5488832d812fe7b0a11de8648459d812200ca484c44519097f9836229a90da80e0b46d581c3861f005b2459982ae90ab8887705f910388477a2d1c092428f2605f0c06044382aed1c36870e470f21c410da80dab06d7036cc1cb40e47037601bd82a02895a0513899b8477a13085f4c8a17033a0342c0d120d170351035d81b36093a0295228ac54060482459b822ec091488770ac00a53c3cd414046024079157d3219d01a160689068b81a500d2c06a206b9035d81b3606d1181622b98127408ef423c21925611e8bc70e9d2c275142c05110289014a954060482459b816c9168e302f436a039181856860c0657a396d1cbe8dab06d981c481b96156d0acd306c436a037181cb4307e02d922d1c2ac8b02f42260242c0f34a923148229118324ac15860d886d406e301c441cb4307e02d922d1c2ac88acb4226018300f348caf432c2f888477a11e10c908649459982cdc166c048243292246c0cc2090a4657a22180c0228fb455f24b6c733423bd08f086484324a38281c360a6a4515814a90a1c0a1b0329212090cc2091b05a7816c916660aba42ae222180c024c16080088ef4324216b0142c05110289014a954060482459b816c9168e0cca0329216a15ba4302f436a0386c1c6e167f42d102fc8157491cb443b813190914897f42bb071dd1a3e8d264338819d80ce006a91237881a823c237182ada55921f14893a0232302891ef87d1866f818a8164c0afa4715a1c591c5e8718436a036ac0db00db3037d01b800e540dda037f023b90c8c84ac0277227a827243018110e0abb470da1c390e2086d406d5836cc1b8c06f106db81bd82af0aa5e1ffe29ec07ef81fc01d0e0760077983dec0fcc0fce03f603ead5cca8a660533814b00a5c053004dd013781e768f2b54a783d3d5f4c8674068581a240d2c06a206b9035d81b3606d117d483edd57ec1c77468fa1a411a4c86710673019d80ce006a403548bf1116662fcf03f8a119010cebf3a479c8ed2164c062a0f0b2bf242efa704e16d4854202ea02bed2c9e277e11de864842d92be210c94050e02952a445092405a857d822528087804c4424522639133c151142fd015195524100110348a8e05532150117360b9e23970ae61787231fd7d2435ec3a7471ae5ebe1c774e35a72c41a3e86904693219d00ce20ce6033b0345c0d300d7603380357c0d7806b203548bdc1172c053e05532be140b64af8856b8057e93aec19210ca48b4f4ee904004477a1921166e0b360241219491236066117bc02069088c084e493f0649441585870195e8c4f0bd121b502f46704e080088ef43242bc4116fe8b5a059b82cd812be048243292a80c181e09a64b41a11180bb8aefa080288ef4324219251ffe0bc705e782a6c3a7486bc46bd235ed0d7c8d7e4338833980ce80cea033b019f80d020d1f035001ac41ae606c6068b0366c0d600ceb099a0bc4116660b37059b012090ca48c4a048d819845e2c882b04a5025c912b604ae07afa5870195e8c4f1793231d819168729436a0369c241a576e16d4af1f436a037181c742a1b460385ca823c22da90e6006604603817293826871e423093018200220692de0844602b8a234d24fc16c9168ebc2e1ffe07f142f42c72863f8bc202c38bb4608008402053f025285de29d3a435e21af90ce20cea0687834a80d6206c603580b7482bf40aee4577a8760189484180287098e8200271dd38d68d1f4348234990ce806710673019d819f60689034b01a601abe06bc0359036380d521ee016e902dfd154c95fa04af82ed815dc8aef44d32876008300a3f131d04004477a2da90c928fff02d60ba6c38ee9c6b468fa34990ce80671033b01a240ce00678035e01aa410348b7f421102578175e0a8f120002a990904a774453b8242c1436065813fd032bd1ebe8c731738017290c522e72436a01bf01c360e37039481688191685d202ea02af913be8877022c048a8200223bd16d4864947ff82f1c15360a9a0e9d21af11af48d7e4338833980cec06b10363033c819d6081a4211025784800048244858a96c4ff4295947afa1960195e8c730bf20334d0c1c2e7002e5218a419168729436a0376c09685e1a08f08e3b438f236ac1b5c06ee06ff81b900968090a446d84f8820022da90c90864947ff8b219175e05c01670ab711178e0bcf02f402a6c15341d3a43f8a1af11af48d7b46bf219c419cc0674033b033b80cf40d0f068f834a80d3806a006b981b081b3e0d16035a0342c1b360ceb049d086684e32249005038587058e01ea603f02b7dc1034ae115712016c95bf48b4702fe232dc0cb0052a4657a28ac0c1c06380bf20cd38477a19210c928fff05ad02cdc166c0482443f019490bf808d3081c0198416148f4f4657a317c189e322e080088ef4324219251ffe0f2b45fd8221c5bf48b37059b012090ca4aa030469819840a54a49f4657a285810940c0a154909728477a19215bde192611de86484324a3ffc10562ddc05fd8b7980b648b4b05a5012090ca4865808e5a32bd0c38a3f611de8b37059b0120910fe2a0302952287d094c045e083908ef47ff813085ba48b3716e5012091e9eaa03050b852a8477a16c916960b4a0241247e41174043c091506484324a2cd80ca4866116c38caf8200223bd0c90864947ff8b1c95a52853e16438b4c81274219a12480281c2c382d5c468fa1a410d228d264338833980ce80676033801a100d140d4a06af835bc0d980cef067b033f80d1006b206bf836180da006a206bb01aa4154cad6316c0020690a90ad7b44158b5c0098406525279a1984166e0caf42412a80c0a548a1707a7a313c2f4486d406db037580df804ac573f040044270212c5adaa49f4901040047ff820690a90ad701279a17f8166e05d1443f82bac20e42cd80b648afe4ebb040047ff81008151c07e04afd016440c7416f0430e0646820022538129e0b9f0b7822069151c15c60800864947ff825dd0978934904ad8251c129e094b07a7a3cad0a20088704cda3028195e866103070b4f8103484b004af03d7d1e76851c0226029a9136692cc1c1504004324219c119ce8671033a01a981b360aa643292213c166c93b2080096cd025e29d18129e081a53a1819c149d86b2a0c928b7f435e235e91af68d7e449d09240140e06710673019d00cec161c03460347c0d4006a60358835cc1a2c0d3e06a58342c1b360ceb04bba12f112b609471684ab1d167b410011ffe0f2b44438b3e113941cf9025303d7d10348c7604af03ced08980a360228a548caa243ffc59ea3d3e0984adda080086484324a3ffc1e5684aa4443814400804041a041b8266d154c8c0a02a4232bd0cc20652459b07ae82d94100116d48fff07dbab23043342cc311da02dfd0fe286bc46bf2281c164c0671033b0347c1a8e06a60675825dd0978a340164422069590e0bbf0253019190c543d3e0c928fff165e01fc5140e161c163a2cbb91ed84008200223bd16d486484324a3ffc164c1e1645df819190c38062a062703d3d195e934949ab825380cc20d1f434821a451a4c86524338833980ce80676050d019c00d080d6f069b01b400d440d760354814a924dc89d2451701209121e045c02d9291e440d411304d9c3ffc178e05e803f8a785958d819260c928fff1634ab1e058dc0b6a4324a3ffc4e32161c02e522e5847682c740fe3064956380587058e4866e066d0caf87ff8af743f8c19251ffe05e803f8a19b819b4161c195f0b6a47ff8afc917e4093a16012afe116d486484324a3ffc09842c3645e3817a03a7487f1435e235ed0ce20674068781a801ae60d9f06858366c433427190503817292c380baa06038322d195e866606678198418e6065247afa1438166c0cba53fd031181e768f4f4226055f15de423bd08f08b6a4324219251ffe1c6b433a0342c0d120d17034a01a580d440d7606cd81b44580e0f4f50cd09c640a00161c02e522ea8180e05d20657a19840ca4850e059b032e90a5485b2461d828ac54060b4703f8a12095778890b036a037181214889754432b064f6122dac188e291b12ff0b6a47ff83edd4e3205ca45cb017483c2c2bf611da07f18795a181138d43ffc178e05e80f0b07f185b523ffc57ae07f142f40af7447688b9611e70a6fc0b9484bc49a483cad1c74894707a7a221c0a2006d4037a099b8d16a13082dcc2b060d2e25b74c3bc2da91ffe0c7f1548824e843340a070b0e09c640b948b961577aad601e9e862912480ad681e569c6b433a0342c0d1206a206bb05df55de4206914fc2a9a08f08b6a4324a36d80df80e0a15cfa1750268ea19b423b04d450dac8daf46d701b600dc80df715d1229580a2205120485232bd112e0b5754430a6a44eda13d0272411e15726045142250225c26a290b5036b2277d1b5c05110372090a8477a11e110ee088609a8a226c1b5486d646d7a36ac1b5c06d806e901b901bee090a448d8120914360b370245214a90b648458051582d1c09dc892e446d84e4832423ffc16fe86bc46bd219c419cc0d1f068f025dd38ee1c6504ad83ced12cc8f5f4226028d84c3e05b24aa621b501c140a6a450b014a954060cca0a35088702882a93820023ffc560c0f2b44438acb816fe9357035e235e91af68d7e4338833980ce80676068f81a801ae606c206cf834581a160ceb04bba12f117f6094702530206912bc0f3b4226011451b6c8db7436a036ac1b8c0dea152b228584cdc3ffc2f4486d406db01bd01c360451422604d451e7686d644af836b812ee86e405b523ffc1a3e86904348a19c419cc0674034201a280d980d86036801a881aec0bfb152b228580a180a1a04cda4fa4175c05b245998abe8477a285c38d684a4033a012f11a160d170351035d81b360d1f434824935540606710673012090d780d36059b82dfd4d9016ca16d48fff07dba7859164c062802ea0191918be2ab407a7aab581e569c6b55522aaad0ce8067106b90362c1b360d5f06b381b000ae0ab3a110e177d06db01bd008a284cc49a8a1130b05419251ffe0a170e35a12902a7086740348249350d440ce606c70aae10cb00caf4639831c81ebe87e04258815184d58160a0c9086524312028bc937411902f4486d406df81bf011dc84ee49a8a27a8b03c347c1a8e06a604bba12f11776094a2a250b7f435e235e90ce20ce6068f8351c0d4c0d1e04bba71dc38ca234012cd08870288026692c3a114612ae266e128e266e178e0bcf054d874e90d788d7a46bda19c419cc0674034d01a800d620d73036101b181b3e0d1606858366c127417ec07ff8a8ec1e568bfb0443823bd16d486484324a3ffc43341e16050389c641f6e961c02e527a980fc0aa56450b0a96c09048b4b02d922ccc166c06524330832bd0c4c297c0cc108ef448702cdc143c050c3a7108ef423c219211ffe052a45158a80c0904890b059b824290b6488970665011450ca48db646dd21960197486d4036c0311851e08e0e07a7a1440948411e10c908fff10cd07858140e0fb74b0e0a86d12160a1b059b824290a5485b2444b828ac168e0cca032929c6454420f4f4252022ec188c274a39fe93514475836a9125c8dab1ba508ef423c22da90c908fff02412246c121488861501814a9142c0a1702870a7f81e9e865242e52118452468e3a459981b500dcc246a11de891e024801248493e16ca0c90864947ff82858142e050e07a7a194908c2062903308a48d195e8b330330224691cce8db31b9f04004477aa5ed08120872021d012000e6c073c03a083a180e880e8a040301cf909c2296153b10606060d81348739c3a2d0bd01c10073f26ee453768bf2060302ffc1ce4a9be45d78a6fc16fe96ed035e212f10ce204a4069501b180d9004c6464321438625c8f38e5342da90b9495553a5129ab0739a306c08980c2a47232392d0da80db306e3036ec2af0045142208221c110c5632099c29a6039d2a64d182e9d9e5348a3ce269306484dbb08e5c12ee84bc44af82dfd26ae06bc46bd219c419cc06c80643213980c3c1cb50ca5064844e50a5f851f08b960dbb08e5c12ee84bc44af82dfd0d788671034601b180d9004aa46432312d0c94050e394b05120b0025df4398423bd0c90a96042ca02ca816560eb703ba03dcc0fc80fcf03f403e990b648d7346bb219c40ce806bc034881b283a7404bc54b081fa93ac85b4a19be9c7a4e2c8cdf0270a8d985b52192517fe060125d9064853ba274e90d788d7b4338819d00d400d9b0b3c852a8477a19211ffe04a4050b84958522288f2149d22f3c3a7486bc435f219c419d4069a03610a4a51a6605fc465912688477a192138d69c7753ba219d01a3e8690493721a580ce20ce60659026391a640d3602431519868f834a80d4009724f6122678295423bd0d788d7b4338819d01ae60d0b0f2d05b28e3ba347d0d208671067301af01afe0b7f44a5814f82e8c23bd52161d3a0e35a71dd0ce89e0a11de86bc46bda19c40ce806a0068590908324214380ca48d9b4e58a19d01af674ea0c70322e195e86010627816843304592cb47c11e10c9285ac0246032fc2d14242c24142d5c497419250dd00e5a049722d5c657ca3843a46a721461522f681c74964b436a0313c0df8276e16d48e464723a1b501b560e3a06fd059cc2e54100508f0a7ee445581158115c0907024203a3c1d7c0ec607638103808200906075729fcc1274283b14260281d460c1bb81bfe04b413d70b6a5432a28ac14ac28960228a11301d34a8af1390a17291c8c8e4745ff8a2100da80dab0f570e97871d238ed0e3c86d406d5836b81b7e0dd6037a01bf01c8c06ee06ff837983a4684c10477219101914150a04ed83a7d0e9c9254092b0e9785b52221c11360e97543b83a69510805ca471d21b501bac06fc0723012b03a4684ec05e389f603a742e5817b41d234723a36ac1bf4167303a724941142e095f0295277bc5bfc306c14760a36143522f683a468e46436a0376c0de20dee04b501300b3942da90c9285ca4b47a4b7438f429a9142c284f460d8113008a288870abda1b501b7e0dd6037e01c081c8c1d234615223b917b406010645012b009dc28aa1d34a84613fd0e9f8705238390da806d8071d03929390ca0f91b560e3b1390a39190da80ddb06ff283c8377037fc2aac27ae16d485c005e98305c3a468e464723a39290da80dab036c01bc41bdc0dfe06eb837a81bf40e0e05038a04408a2844c074d2130450400a6a450b27fd8515829585032074e4276212b1180c266a13941254074ba495824a08e9f44ad831d84f7c221c11360e974260012b050028a2b052b013b00e9c8a170252014a9249a06a053fa04bc8535226c8142c0e9a53fd03a7d18ec27ba0a2c04ae02952493412ee86a04a8e1d3a86dda9e011b660bd307259d2393b589ea44fd20fa707d727a585b5219254f5a8c2e030d030d8186e05c102e2019504334093a05038191943368bc70433a7d68e3ba285c926c60542f4486d406eb01bf01c141351442f811d811d60daa436b236ac1b5c06ee06f7837fc0e080de60a8501ec512d427b60228a221c1e5c84ac0260013b82ce407a9492b0f3e82260225c1e7c8a3e028b012b814d48977450b124d93b322f4c182e2028185704784324a283c0a10833e405027a213ae135185e9961f8200a11e10c92881b022081078107c083b0228a1130112e090a4f59032bd0c70278a0669a2b28158e0bc6455d2259d13fe4a2614ac0a57028e02469191684e4059f813b062f4342c211e49361b6c8dbb436a036cc1c740e4b4e430dc6437221b501b5c0e46038f27218477a192138d69cb1033a019491a1606a205191b0c85b5219250bec0bee10140c2a93ab935185b5219250c340c3607dd2281c43340b260c8d062115dd0b6a46d9246651b660bda22d30b6a46d3a36c90da80db30723038f80b948bda05ff8616820021a480d500977425e22eec106e2a9a12ee84bc42e81d7e8200223bd1034867043392339d0ce20ce6033a01a041a3e06a606a58342c08e888e7425e2243c0ba0048245532233c2a442da90c928c36061b83cf90f62844c051b0554513fe04f64603154a85b52748d17b4172a16d4a15e45e982f680b948e3e46d9836c89a8c10010c90a6f0449f03bd80808080e02dc02dd825ee8efb468fa1a410d2286924693217a0382006710673019d019d4067606a501b300d480d7606cb01aa40a800c86432122a990a90863102c001949196616ca46d223df07d7a1f081d940fd607ef03f9809c2258d133d89b0547ce25d10a8282da90c9086bc036001b3016fe8baf025902a3c12ee8691433a035d80b64a5d0516a058704050155542e9030a92a028606032c043fc2ef419210a1808bb02952274919940c46237b25d10200224e84d1e081a533e012f11a3e86914338819d00cf80d2e035e01b301aec0b7f42d922ebc3dc026924d43064847ff819281434052a4517014580b50860a02a3031ac2ef42da90c90a2d40b0e080a04ba0955542e9030a92a028606060d819601e7e92100ca5095b04af812c5341c19c119d68671033b0347c1afc097745bfa256c12be04b105d783cfd0f648a36116a097412aa28bff2aab09474c790b5a12fca251c4c6225d1132f25751175e266a44a5098f11e5e8a5e0abc25690110e0c062aeb0400440d219c10ce20681068f8351c0d4c047444bba2eec3d662a9a0800893a131e020690ce086724673a33ad0ce20ce6033a019d81a3e0d470353033e80d000d16035a0342c1b360d7e04bba2dfd1776095f025882ee8154c844802a02927d15ce058208d90401441582528094c0f2f43d5214402b20958e437a2112896741001080425d1130fa19c40ce006bc05bfa12c812ee86904693233980cec06a4035485571166c983a08008d1f06a381a9812ee84b202130212846808b7f46bd235ed19cc0674068b0342c1b36927e11de8648433801a101a5c06bc036602dfd0ca484b20330825dd0d208d264673019d80d4806a90aae22cdc4bba120a080088ef432429749080425d1025e2347d0d208d264338833980cec06700342034b80d7806cc035201aa416fe955c425902cdc166c0482432921984146625d505b528b504050257c52e82174861541818183621041e7f25cf45e388b50efcc100111de8648425e2347d0d2086914693219c419cc0674033b019c00d080d27035e01b3019de0d2b069b01ad81b0c0d8e035101aa410348b7f52d1a32cc0cb80b3b065b014a909048a2b05170146024dc097f03d5277e00a000f2f449d25278200223bd1ffe05fc12c9229f8106c059e4312012243f74052a44e903cbd12740a2b129407aa8553295cc0bb80bb60c97059e832422dac172c0bcf124b812f11a3e8d264338819d80d9806a9126b895594ae006524330819252c3822d40657a180440501d9b46152305caaac23bd121e04880839065812b02251c1296094e0797a1ea9180c05100ac821bd11bd486d406d5839681c8e5406080084bc468fa1a410ce20ce60338035fc10348a7f487304004477a94414a4a8671033801a101a94081a44a7829fc09788aa6434821a450a908ce6033a034ac1a6c0d7f0351035d80b648b4b0241228780a54893a0515894b91734062203d52140045a8177f428803cbd0878263a0ba285fa0797a94a00f54845c13a50500028808b50bbfc10011a3e0d7306cf812f1269205b245cf817401296094f02e702a99103491cb065d219c920128ce605a58352c2a4410010c90a4fd43388347c1ae604bc42d921740129e0aa6440d219c919ce8ce6033a0352c1b3610510a9104004324219c00d98081a43292253c14fe04bc526f0aa68324214f8154ca4ec025e2347d49bc431e08008b9f04a7820690ce086724338833980d620d7306a582bb90b648afe0a910d1f4348a19c40ce80d4a06bb059bc2a4410010c90840211f3825dd1a3e86904348a1a490ce20ce6033a033a80ce00678033e033fc0d08068a0693834b81a640d3706af8359c1ade0d8f0366033f81a560d36035901ad81afe06d00351035d81a0c2497124ca14f8154c893a042702a38109611ca124f816c915dca480031081ea90ca48500116a245a8477a192116b40b37059b04a5824143eed0ae0923e128e094b04a703cbd0f5485100ac825df437a491b939be09fe028001ec90f54a48052422188814340b3b220d0648432921679145e91ea0c9085b2523c8194927d28cca0286052a8477a19210c940622050d014a91974849205cd816a1151c2a9a080088ef4324290d8154c884e05470212c1274161c116a0913c0b64a45a0329216a10924052a432d032dc2e8c1921198c06640665014a9134c09e6050b03cfd0f648a362eff08ef4324219254872065242cf21984091204880487832bd0a548a2b0517828c82efe89c604bf8289c0a2409ce02620f1b8324232cc196c174611de8648453b81530173c0b9b11fe8906116b405821212a19701676052a424121240123c10a211de864843292167911e404890487814a908e80a2f05190235c089210a211de86484324a16c94800048248e58194920aa0661066503f190a548a16050d814301e5e87aa4b0e01190163e0c06116a0580c657c23bd0922091f085108ef432428fd116b40cc60329218d919748b4b262f064842d928fb50c9406364637211a8583423bd0c90865242cf2331c091214aa12b6095e025803cfd0f648c1b0226028d8bee410010bd01c1011da28ed8479c04bc44bba2e7c129e0c864364236590ce20cea033801aa0c6ac23bd0c908d1f434821a450d2486710673019d019d406cc035b01a881aec0d960643219091874065246630331c0b64852a4244859e82e802e78b7246dd8472e097751cf08ead0964234045bfa54706a3c10014704081a4338233ad0ce2067606a381b201afc0540032125af05bfc1a990d508671067501af01b2c16ad16ff08ef43242347d0d2286924b76a19c40ce80cea0c35235bc0d440d960325032193924065a0659814a90b6484920b51237b025e21a492dda8cea05dd0365832141001094c0837055322eec16fe86bc46bd219c419cc06c603640352c190c864242a42312d0b0072560800864847ff830b81d8c0f7f07e903f6c16dc0b73064d01fc90fac96ed02f4057d5382004e1025e225dd0d9086c946cb2251c0ce20ce60675019c01a4e0d2e036201a900d500608049d08d00103484a603d42140037728cf608008402042795128200220692d16894a0253025f80f5085100bbfa56391456088b0226013483cf419214568866a066f88c8516f605be0617819380ec20b6e05b981fc913f6861e46368be603af03ddc1f940fda377322cf116a88c4d1d5407b407c701f280f9c6ee6461e875a03ba07b78f0ac1001461487460202016e10e34100111de9f78117b2201c11e6076442f40704044ca2270435321aa10d5286710675019d80d780d96069316b18477a19213dbc05b445b3a8b510bd01c101172275e544b0a2654338819d009120b3b036601a8888ec10010bd01c100fbe089c1103486a64354a19c40cec06bc069304b205bfc1f081d948b4613f607c2076503f581fbc0fe6377322c944fd81fa80fa00764077d9e95820028b050a6c0a6e03e301f410aa285e8278722be43ad01dd0f6641001456e22b943a3010110e347a5545001d920b7013a603b21e958200223bd44828816040b81148114c08aa047f01d441d6c0eba075d81d840ec420f51138a8a681d5ea29d114b24e983c2c1d9213e609fb112287648bd0216680a78104f0d75228003b22281c45189d3a435e24f580ce20eb246b9a2869141a353d279e06740759235d80b2217a00eac0eaf82aa214f03ab23abe0c9085e80dbb016d116ce859c0a7102dfd0d788d7b4338819d00d900d9b087f864290af075682aa22a9d0a808d474352219c419cc06bc034802dfd177625de44b0867406bb016d144ac0c8646cb233a80d2406a83aef0d1f03531f08869304bc83488353cebbc1921173c0cb302aa216791a9c8ce60d6d0d73435d235d90ce20ce6033a01af00d480d4f0e9d21b2827d027dc1d3ca2121d3704005115a14d814dc0eaa03da01f181f1c07c903e503e6c0f9c055143532353d0ce20674034201b301aec1e7510af0f868200286c5093c093f074781db00ee80eea077703bbc1dec0ef70202016e0438c8c7f10e8227cc149c0a46027d027e813ee076a50fb0ed28200a11e1164c062a02320446c191e8729439521cb10da80dab06d9837181c540dfa038b01b88211408ee446d811c011bc090a42b9020a90a2212c315f508ef4270885783c2c0edf43b8a14f021c017a042cd015451ae686ba4338833980d540d5f067f034ac1ab406b206c70875943b021694579a15c5117c854402431d5b8324232c862544e9113140544076723b990a20755e26008d1f4348a19c40ce806840366035d83cea215e1dbf0efb4336027ec0bd01c1009802347d0d2086914693219c419cc0674033b01a100d9806a406bb01aa43cea05400aa90b6a4324a8655185c061a061b019581d8e07e807ed07b3015b604e110cd0866c1fcc866c04fd87b783ef005b450cc8b6785038c8b8bbe8729820023f990bd01c103efd06485081a30bc1864064e064f03b181efe0fd207ed82db816e60c9a10ae218690b3a17a90c0a27cc13f6216c0fe5216942d7216f10b5a85a40fb8a17a0f0b07f285a705488200217a0190c96ed0364236590ce20cea033801aa03d36206a42ce07f24503885a842bc1f5a422897a0485e1ec38200217a0190c96ed04bba3659109e0cea03540aa7827082b78efcc19b014940a4e03f921384420a84004503884e908040a7b10a4a2ce810f421144f61a22e81acc922a091521144477a16683d8686b14359219c419cc068406a5035380d74048242a8a57e02d8c1001423c1e1603ee214f00b341ec34358a1ac91acc86710673019d00ce006aa03480353819ee0d5b040d215451516084f02ab025c91564855844c3843e8200223bd11e40b3a1084a19c40ce00d6f040d2844c3ab21f720a780aee4359233981a9c06ba02a8a16c5151c0a8b0b5106b10f0b01f710a782bba3bf41f5a088c269a08f08649456d81fd13d8e1e4a0f6607b40419c8a0f028403a9809c220f4452720d982002833c0f8489fb02f4070403dbc1f780b2387df01e3e881a507021a990d528671033b01af01a4c1c67261904004553a1551109e1f4644bba541035e41488149411c4492681b311b368671033a01a981af67c22140e5e023f16a05844f982938148c09f70270a0c488700821c417082be08f08649504024380410e20b8105788231165c0b3207d3a7fd8793c100108040a7e02aa2154517961d3a42a424de46bd410013cb22094040d2828d0ce206bc0e9d02a9d0aa88a8f029f0b7f87ff819e81a3e0d2a06a3835cc0d8405b44f36a2cd8166e0bcf025c017f010fc263a0ce08ce74338819d01ae60d9b02da279bc5b3c80a83b388eae4759a7ab43a7481e83a7c1e591033874e816fe853e0aa9205f1015081f00eb076723bee0eae3c2d207243422342d0ce206740353035ec3a7481a640ce1d3a1034a1a991a9e8671033a01b301aec81863a7c1e260aa906bc46bda19c40ce80d7306cd816d1404e2d9e0eb80fb347a5a2c980c5413514e6a13478200211e10c928fff0f6f07de0404684020f7da19c41a3e0d2a0353035ac0d841f0846bd235ed19cc067406a58342c1b3611c402da22d9d16661e6f02708809c40568b3207d3a80203fec12af025e23c9d0a900bcf02a8a20cc23c605fc0fdd059e8fdb23af829ce977d1c8d08ef432422d281696467208009e59040d27fcd179e1d3a435e235ed0ce20674068f8351c0d4c0d9b08e2016d116ce8b3305a3879bc0a80055145438213c12e484e10fdba11e10c928598059903e9d1f668a07059307fd81e4e84a407a5a18a808c80c8f42be21ca91b561c5a180c0616494f160f83fb27ae10ce80694034b035581b36055608e2016d116ce8b470f3787f350d4c86a94338819d80d780d2604bba12f10964095e05bfa252c09c21fd343ae03e9d1e4e9fce1e6f1fb6475f03ea91e548f3a42261ec0820022a9d0aa88a87054782a38109e0977468fa19c41abe06bc02b802dfd0ba00b9e05cd87eac09c27ede11de84880244898e8fd987eb50eb09ebc1d5d0b6a4324a2fb817de14e748ed0acb8efc878583e9411e10c928598059903e9d1f668fbe47f523f9d163e07f847f5a3fc91fe687fa47fb23fdd0ff88ffa47fd81ff91fdc8ffe060303fbd1e4e862a07a5a494124e2931d428b097f820027d910eb80fd64336027ec0bd01c10027087b780b688b674fbc07df03ee2206a3df68671068f81a98f4dc19c119d68671033b0347c0d4c0d7e3e1104004f5c219d01b361f674f9707d19154e86bc4427950582aa27c9d2a381a9a3ec089fb076503f78ecec10013dbc1f030f2c87c4d0ce20670035e01b3010349d3a08e2016d116ce95f2027087cf93e8c0554435421aa519d4067606cb034982648441608009f2e0553a2a3c109e0b7f44bba2e78b12c3b281fbc04004f93a7cb8154e8a8f042782dfd12ee8b9e0349233a81b2c0c860efc8faf86a721aa519cc06760352034982630150208008554435421aa519d4067606cb0349812ee84bc4427812c812bc110505bfa3cfd1f5e894b022607b00797c10011a3e0d47035307c211afc86760675820693cda85e83dfd1d3a0ebc825dd154e8bbb16ff1efb43388347c0d4c1e9b076503ebd1fbc7ae6080088ef432421a100d7806cc0e9d047100b688b674f758120916760489032923328f724100111de864844790124827d2865c0295249340d449e11097908ef4248888f8200235cd1aec8671033a019c00d78069106a7874e80aa89eb8025e220dc40d416501d6e0f7303f21d9d8f4aa78203c2a8d734a8e1e8985f301d781eee0fca3b3b053c3a8504a4263b0aae159f0c060443858d42c46185a140e77de1bdc26ce15fc2bbe09c277e60800869106a7825dd109e2a9e15d415020c0205a1157d06f106f515368378963d82c89d1e872321c910da80dae072d039580b2242be080086844685a19c40ce80d1f03530339c12ee98d4154f040044fd817a00aa8883709790516398b1e720e9d07a243d1e86844f461e598f3aa7a010d988a7b033881a982aa435cd1aec8671033a019c01a9e156c02aa229e85bfc10013cea86cc46cda19c40ce80d1f06a381a9819ce1e6d103508ef4324247109c3c35ed27208674255708ef486a06488200223bd0c9085544553a2a3c109e0977425d229380ba00b6742da22dfd1af69390033a015011b364352169e120a080086844685a19c40ce80d1f03530339c1af6081a4e9d01551154e8a8f04279e018200278943c2a1e380f21078d10d089e3f1a17040043662366d0ce2067403530339c1af6081a4e9d18428f17878d10d989e2d1b3711c402da2471023402d9e3a7475720d088d0b4338819d00d4c0d7b0e9d015512a280a7f16ff040046b9a35d90ce20674033801af01a9e1d3a02aa22a9d2a280a8b05bfa29fc40d4281ceacc23bd0c908b2a059585b1841b819d01a9e1552080088320419812f12a18155209d012aa11de8648459502cac1f8e05b14b521d3a85bfa174025d477b93be407c1466f8138415ae1dec26a3094a13150b260e620747c18569d3b238d066c0908a14a924cc1af23aea1dea3bc10db2480e9d2e8336014a90d4086a24338819d00d780691036507594986410010f828cdf0503875893b481db30ecf013843b988d1f4693219c40cec06bc035482dfd154e855445479db48200212f112ee9db84353219c40d780b7f4e150257c096404b1078f21e6110348f564253028d80f4085102f0104004553a1551109e0a7e103506704675a19c40cec0d1f0353035f812ee8b7f44af82eec0f308aa744dd82b48ece414f83b348d26433b01aa40aa88ad20270846649a8c744430b410010978897749a48252c129e0b9f03d023c790a2009be0603023983b0a86710338020690844095e0b2f84bb83cc419f80d4006b10ebca22f80a548b5b15e70400442781098154c95ee11cf0d1f0353012f10ba015520b1404e102c702c680f828cdf050383db9162e07b8490e0425c21528729436a0396892bc5aed173e321a3a7415523ab23dba163c1097090e042a52f661ca62a282dfe0aac2aca173e12f2164c111b26a30478463b811c00b220c8e4394a39590e5886d406d7036cc1b8c070603710422811dc8a6a4230962686e301b889c8c2898b1041668577474f816fe8bcf2bdf0bcb27af09774a860aa7894d128685e782f2c5bfc3128579c257840d41668e92c1925189e0c870657a30585e3424290a3c32be1b4e86d6436a036b81c8c072e238d0e3a436a03918e91c2b4c0b4816c618569cc70c2d0c2b481d06168e8586498e89818591c8c8724487d01b501b5c15e2072d03958e7fc17584ad441c417fe06010b258c2b877703bd8249a4c020ce234de1c74871e436a036b81c8c07290397030ad0c2c8c8f4647232ec831c2da90c928c8f4647218a4189e426608008977425e212c0094c206a18569cc90c2d064942d60731018568616494321ca50e5486d406d5838e81cb40716038e04718251a057c465f0b4685d584ac8200223bd2a3008e7423a21ea909fc07b24234023382adc206a2646369e1c7c8db306d911db871d21b501c14093a14d5072e46d701b588efc18080c00592e0c020bff2c9704ae09a310710905243e8af142da91cb4872e436a036b81c8c071e083386168200223bd10e4043a098d0648435081b2436a014aa0d988d9b4338819d01a3e0d7b0e35a25dd09788e7344af91ed84a584bc8200223bd0c908872021d039cd39080977425e2257c12960b7f435e219c41a5406c838f306484659830e8b53419211a3e86924338833a80d7806cc06cb01949190c8642461d031985bfc312c643419211a3e86904349219c419cc0cea0366034ac1b2c06524263232c8643412f1129671c60b64864245a38317c669c10010978897744a50257c12bc717a19ce069106bd812f1129670aa10f64b16080084bc44bba2528129604b1025805b805bfc30684d7c100111de847c0479071210a1c052a493d81a810d448671033a01af00d220d4f025e2252c3854853605370aa68e1e014a90d4286a24673019d01b1c06910365012f1190c84a438690a170e19a19c41a3e06c60364012f1190c894b18970648435e01b3027d2065242d922d9d38529c190d9316e116ff04004321232190c601c1d429b029b816de0c4b46c7233981a9c2a9a16fe894b025e21a4119cc06b6056b059e871f236cc1b64477e1bac06fc025609df8200219211ffe1a31426105b9834741be8424f024fc1cdc040409802347d0d2086914349219c419cc0674067501b3019ec0d2b06c301a881aec0d96032123219187606524663833180a5485b2450d816680bf8087e131704004477a6dd1102e0452047d83a380ea20754075b03aec0ec408070203023cc11ee1b760dd006ee10ce206bc05bfa61c82a700977474da256c177404b104af819091d3c874c4365213f813760a36033a01a880a548a16060d85d9d0da8093a0705029a92c3840620c908d1f035001a980d900977429521909190c850e05dd02dfd31088d7a46bda15d019cc067406a58366c0ca48631066305fe05b3c1921147e1b9043388347c0d90097743212321917740cc7061d82dfd0ca48d7b433a0d9b832423ffc1a4e069e035e02dfd30e4097745dd012c412be064244bf814690d92864a0665033980b648cf60695836180b3405fc043f04c68433116886b9a5ad86bb410010c909ab64535814d814dc0538073d03aa81dbc07b407c701f280f9c080a0407816e83574861c061d818800f449adc0d8586c8914560a3f0da7816c91ae68d764338819d00d9806ca03292331c321423bd0c908cca032921b311b348d9e4338833980cec0d1f069501ac41ae606c8068f03438097889774577a16d10c84848244a38256c09e00458024302b4818be090b07aba25992f0c84fe04cf01b50098c86fc072302fc813be84e10b0e01448a80c1921362605b24d8c81909198c065248fc8499c36641b210d948671033a04fa50d4447d211de8d7346bba19c40cec068406a3047d0241423bd0c9088f20d7086b9d0ce2068e069701b3027d2065242d921ae91aec8d774673019d00cec0cfe035901a080d2206ca06a302bbd097889774321214a9117c866203190261811ce8966424704d2833f01ac41ae60aef42d92476445f423bd0c9084920519849642d9419211666059a07c326b540ca49aca0d990648433086ae40c848cc7031903d5d09fc1acb0a8684bc84a39ac8833881a9855346b0c0a5486a2433a0353c553428580c9297a24bd0858700da80caf439801804330432191b2c8cea03540aa68200223bd0c908fff0d2e261c82a7004bc44bba61b5128e094a04ad82eec177404b105db8257c09640872021d01cd81cde073c073d81d041d0c0e8a023d011f01cec873a4321239cd09fc06c84364a1b291b2c8d9744dd828d80ce20ce6033a033a80cec0cff034f01b300da40d2b06c301a881aec06a80683869b834e8864a0d3b216680bf81a07098d05b245a51a708324219490a34050e0a5508da0473966d832421870187606524d2e816c91994052a450b0306c0898130b0bb3a42280da817a107050a6a82ba0aa68200223bd0c9096ed05bfa12f112ee86bc46bd235ed094806710673019d00d0206c8068f034bc1b36064246432621118760aeb0329211d0198e0662031905d3d10e6043a0405813484b342dec0b7c074403b082dcc2dda16a3025e21290ba7c6588345a874403b0994e8200223bd0c909a04440b8229808a808aa0403866b50d9086c946cb219c419cc0cea035e01b300da40d1a069b01ac80d2406a8025e225dd335c0af242bc21740166c0b7f42552194917760bba05db813a1154e8a3f05ad0ccb8200223bd0c9099ab4205020181016047a023e066b50d9086c94365236591b2e86710673019d019d406760347034c80d3c0d5f035e01b300da40cfe068d034d81a7406b20351035d80d2406a80683812f112ee99ae0ce322cd80ca499cc45b582eec177404b105db812a9138c18b00665a28fc09d08aea154d0b7f44a70287c0a548a320517896682d9266f016fe894e02e802bcd15dc88be42b8a2bfc473c192116d604b104af812a933628cca05a5014a9239409cb0af10648432921468931c30f8996c3219187c6422324e19a343388347c0d900977432122ee8c4bc19210ce0068406af81af00d98197d0ccc8321932c853a6080086c943652365919cc0674067501ac81aec06920354016c9097889774cc2820690964084f05bfa1740553410010c90841a041b82bbd15e68571461d90518200223bd0c908b37059b012090ca48a330cb221b250d948d964673019d019d40d3a035101a480a5484bc44bba287d129c04a60b618b7f8321218c0c4bc19211dec1300468fa1a410d2286924338833980ce80cea0366034e80d440d7606cb01909190c8c3b031018eb82002649c31ca8b730c39012f112ee8bba025902edc0c8486c84364a1b290ce20ce6033a019c00d080d5f036601ac81aec081a420d020dc325c05b24577a2bcd0ae28c3b2ce908ef459b82cd82be4048248dea28ccb41c100111de8648429b014e01f36080a05b7864210d9086c94365236590ce20ce6033a033a80d0806cc068d01ac80d440692025e212a90c400af245772243c13960b36310d0648432123219187606200c7b012a809788d1f434821a450ce20ce6033a01b301a7406a206bb18eb832421a311a348d1b4338833980ce806cc035081ae81a7606524663833180a5485b2459b8a1f82002634c312e86c846cb219c419d40670035e01a480d500b7f425e225dd0ba0094f05532213c40d4100111de86484617830c818660b6e0afaa5bb40d9086c9436523659097889774338833980ce80cea033801a100d140d1a069b01ac80d440d76035406289166e04824c57820693158884f05ad0aa7820021068106e2bca080084aa440d22128109e042605532249915d40a3f09d104004477a16c90af08aee441b012a9117609cb024121248295423bd0c908c864c42230f818760620059b82dfd0d788d7b4338819d00d3806a006858366c98e412092632194a0c9086424643230f818760b7f435e235ed0ce2067406b98366c21fe16ca0984186145b902dcc30da86924c35233a818760d96190d09774b70a2ee89df419211a3e86924338833a80d980d960329218c0321419211ffe174f45bb82f9817ce05f405f502fac0ebc077807bb83e581f940fd747ed01e990a0017cc4338819c00d08068a0697034c81a6e0d4a027101384307e8ad230830a8b154f0ade0c1d87d4849d05870203060ea15ac053c219717f64515860513064895e025801e71146c3d7a080088ef440d2252814fc17e2025e212090d20869246932339819d406760695836580d52098b432122a990aa8887702b5015210b00058104932222c08a295232f4504004477a25dd09a206914349234990f3886740675019d8146c06a206bb036580d520f5e42952190909e28a1b031a0120911a4091f040d22d9d14fc056a02a40aa68477a11e10c92977f428881448195e97eb02412246cbc3c586c37241001166e17e2040d25f8c12ee97da4a620e6a84ad97e084a5010f0be7c25780f38844c060d026cd27ca4d460d228692433a033a81aec0d9602d921909168e0c5f03060cd3825e2262d23e61a4208008d1f069501a800d4c0d730364012f112ee864246432251c1294095b062f818702ee4081a43392339d19cc0674068f034bc1a165ec60da80e5a233508ef427085e842f3c8a2b052b014a914360482448d85e890da806fc04efa217c85ac369c9a8c217cbb2c166815ac16d211de84784bbe01e71095c0f5e4bc181349147e051802632120910ee090b0244016d115a4093a0bc321b501b6c0451444b842c49a8c11e11b8c10422bb7099f02952285812740a6a470524ba09a8c133812cc84f00295228581836093a0bb3a29a90da8382a0800884f04af012c00f388f5e44dd828d8154c853c0bad07d48378837b896cc100514be1018472d21cb90da80dae037e01b5813be88c6105504784553a2b480898093a060d855282b00930b027c222188214100111de86484b76812f112ee894a04ad85ca50ce206a006b981b202bea0642464322dfd18760d7a46bda35f919cc0674033b034581a160d9b06758194910348cc70663010981094052a42d9224980912120a08008401432423ffc0ce00d6706b781af0103495b605bfa1088109e042604af012c0185e0618061903b180ef80f7f07ed832681fbe95f543cf21ec10b0806ca46cb226ec146c06740675035d80d5016f703eb22a9d15a40c1b0226024e81366958046f7a11041b560daa105508ef42cd016d10b64966d4569823c82d442bb915e48b37117d0d1f4349219c419d406bc06cb057d45bfc30f812960c864b1204bc828706528b63040086bf220690cec33ae2d5e8671033801a1026688d064683a33a80cec069206cb96b08477a192116540b2b0b6107ea868fa1a490ce20cea033801a101a0c4cd20978897744a5012c840d45ab10b648d76433a01a440d945ac20bb82a9a0f7407be08f8a1a810d448671033a01af00d2206ca05bfa5ab44bbc1b2029fe8bba0c8508ef432422ca816560fc707e7816c916fe951c1ae71697433881a040d9015f505bfa35ed1afc8674033b0342c19d64cd20ce00684035e04cd116fe8d074afaa19d86cbc57b05b544fa42d942069277a321a08008b7b03a201e592bea894a093286c88826819210d9806d206658652823c216b00ab88abb448b85a2833a0ce7851906528477a1921141c098a1e3d0b4a237b062913b70c1b09b10c17063b0bc685a505b2828e0caf836421b250ce20ce606af833f80d6415fa045f0578860d89b285b5219250c340c3713b7040147232391d0da80dab06d3837a82bac20aa08028b6a429d03e7c2c3492e949538e1b82d0891a838c236cc37f41b501b4e476e16d4864943060305c976411e10c928a0f028501ed9180c0887056f026692bec185a1bd455be0c928caf4b0021cc515ae0dab07238616823c21925110e0ade030b239191c8e86d406d5837180e1c1578459702cc82af410b840d428dc48543219217a1a4a08a28e4b46d98dbb8260899685690305c615c1130260c1cb921164d4608028b6a4539014e855dc16782da42b78110e0451430a226691356130615bc08870abd08871335099744d50a6a8260a1b591b5c379a09c8937a1b5f06d406d39353859f018b025ce47d6167c47d61c7c8db306d9144e836a0369ca2741921186415c6169c0b4b0a9111cf1c8f0648461781860320c2cdc166c4fa6166e411614f415520d508cea1a0d15e20b9515e80553a56d02aa41a991a9e8671033a01a101aec561e1c74871e436a036b81c8c072e080c0c2a837d037f809f089f2427f09c784ab011104cdc100111de8b7f435e235e91af68d7e4338833980ce8067603408351c0d4c0d4b0685833ac08e888e7499a0562515ac056a0a8b02a99109c081a42a4222c8119e120a1f2c0f9e16ff0400423a2239d106c084e10350b6a47232391d0da80dab037d038e81bf405ca44ab83168982414d02af08dc6437221b501b5c0e46038f0566115bc0c06060d8c2a85b523ea81f0e0fae02e522b6c18360600185508870603099b844383018a91411e11b8c12d82b0d068106b9853d82da410051b4e06f106f7020a9098049d21836044c0228a36d90da806f106f7013004d9411e1126c049c12150dc646e521b500db006f406f3813044cd422c82414225c4854100115ac4ee21b6c8dba436a01b601cb40e0e2a4f040145b521c441c7405ca4539814e815b6159a0800881a454782a9d154c8ad60a81150608030b6a42f92172925501c8215b6044c060d830a9267426ce0de20dee25650dff4380236ac1b5c06f2037c12b2837d037f8138e13da08f08a26048522258135c89b344c7813200c2054ba09b804a4255f04c10999050c059d021e824542429195e8c7205ab0cd3823c21145112c090a4513029a909a8265a203029aa1bb60dfe025a04f8836a0db684cda11451bd48dab1b6f0d7349f8a19c435e423bd090051d6138c273a08e8931211cf0400441b054082b502a28553c1500553410010834083604bb22a991a4c86760d53040144f7227bd146c08560969097743388d1f8288823284efc192520304a720800868103460347c08e8897744bb2106809b812aa234a2d9e0c90859a02da235cd1aec8671033a01b300d9406424643218c01876194a2030411216d4864942fb02fb830a421b8787c3ffc298413c30553a1551150e0bbb02ee029ec0c8493c243652365908a40ebf433a033a815b60d76034902d9d168e14ae44bba26dc0e988c1b0226015a10e248dab06d51351852581480148c09fb027e052840b688b6742cd02ce80b3814ad0553a1770295c13e9433881b180d900c4b0c81086e0e9306484353235390d5086710673033a80d980d8e06cb0194918965072080088ef4324235cd0d748d764338833980ce8067c0693834b80d5406bc067b034681a560d5a06c70353c0d9413f14553a1551100e04060479823dc177605dc05db02a280a7804a9032021558111e0c4b44d3016701964097f02ad2262821f4100111de8fff02048102810e40873021d021d81cde073c073d81d041d0c0e8747450202c08f813e34270815f828a20b6746b9a35d90ce20674035e0353c0d9413b405bfa1790154e85dc09fa864285a38510d0bd04fd20802843424750da7436b236c90da80dae06d9839180e5c0e3e206306484a0d850c427680aa745bfa1af11af48d7b4338833980ce80d7306a58366c0b68854842ce10cd832421a991a9c8d4f4354219c419cc0674067501af00d980d5a06bb0365816fe85b4453d016701566865245cd0331832042ebc283093f527870b6a432421925154e8a8705dd81770176c0a8a056d84fd40c8486c84338834b81ade05a8433083328134e0e73460d811300ad092a60388a1c490b9486d406d5839181cb610180657a2ff8615427ec10dc1ce21674059c27d3040046b9a35d90ce2067403380353c9ddc2a3c40d423bd0c908684036610d286f7a36ac6d541001081004090205039fd279e13d609da02dfd276485e4029e055482a30aa7832421af11af68671033a035cc1b364f220c9086a646a7a19c40ce806cc06bb016d116ce859c20a305b448898b6789ba0648820022a3c0bb8081a4321219c10ce21b2227680b7f42f202a9d0aa88a8f053d881a853d017982aa42dfd0bc80546063302a9d0d4c8d4f4338819d024bc8d7602ce05b4853d137888450a6a8200216680a7810cb42da229bc0aac8d73433886aa85b52192517540cbb18b70e5a472fa1b501b660dbf06e584228477423bd0c9086bc46bda19c40ce80d7306858366c0b688b67459d01670869435cd1aec8671033a01af00d940b7f42f20319c32141b606fbc33986a5c19210cd805e602aa21a991a9e86a84338819d019d406cc06bb036580b688b6743212167087fc36ec228c4c8c6ff41001149e10d043422342d0ce20674068f8339c1af61349040d22dfd09604d2a0d98934f1b3705a919a705560ab10401443592de8200a217c84c419c40ce80d1f06bd84d245bfc2f2c4bbc2f3c98ac36b838d4281c647c1925140e417608f086494301032bd14760a6a4513013241214889a136512cc1c8d06d6493f1018839481cb81c7c4cba080088ef423a2239d08b408b7261d0a062383062009550e3a438f21b501b5c0729039712c088eda281c874c213c4bbc1b50394c12c040d42d58183447820d7886710d830a171315048243292287c146614aa0ba012f2143c120a2592347e129c12f20b381295090504004477a22d81166081a42330482896384bc86e3a37291b5606d806f78379c83344b5c657c277913be84fe09c910b012150400449f12f785b522bd915ee8baa0232062e830f0286865d41001093c09721d97047842800119014d488ee428890cc860d82b5c30a432bd0b94923f0e5d129f157706d41b4f0732457da36b8717420e811dc842a10550a6a472521b60707410c84154180493fc36cc72fc1b6070fc2cfc48d413004d7c28e8485424291cbe8db31b970c2743010caf837d037f8138e27ae0c64194a0da80da7105506d41bdd0dab1bff06d41bfd06710d0904b212ef12af05e70b7f85fb81438263410050840042113bf06494647a3239189e41a61e9484a41e4d12920f2d07a242520790832422f9c17d405580fa912ad0c9304c0135d05a0121506cc0ca504bc45d989728333019a05874366c8e2422e8245416a4565c1b5071d442b480c438ed0e3c8dab06d701c480e180aae159d06164387236ac723c32bd0c1830aa215a1ca60ce206cc238906020cc109264519865283c4212903d343c5909481ea208f08927024a0a6a85b5219250c500c4e20570478448b0123053541925191e8c8e484a231380ccc071e4657a36b8397433981a5e269a0ce08ce74338819d00d400d9b248f0c06132f040144d9210b04d7c285c09480972468fa1a410ce20ce60699034d8138c273e0a5486710d41081a43388670850d052a8647a3239189c0c73195f0d5f035e015c016fe854620ab065248630d73856b91c682570145892842da9132c899a45d5895a850b8129012e48d1f4348a19c40ce806cc035104710295434d919cc1a421ffe074a42f887608503814003d5436b838f43b5918ee3b9e140e05020f1904301055086e0f0904784324a283c0a12480a10dc1d9a10dc1d2a0802886e03c483c5c2236085f1055086e0f19104a1c7506740d130d270697120b833a069882381221825701458278c1808144e266a18f6051c04f7229a90a20271e0c928e3a438f241f50da80dae039481cb8191c8c8f4639105b85e711fa851909a6868b233986cd4237841544250615c25f8268439190e4886d406d7039681cac427e18568bff209707a1431501190191e89db4395236ac6fd437f84f742f285bfc23bd0c908a1b0287110d83160660850d852a86730d2b84bf84c68477a192114140a0b0a55094b16ff0b6a4324a2ffc0c0205ca4657a16a48e6c2d3824141680330419210cb80cb6131d0c7219a704014435010c441541a8829544258200c4738723423bd0c90891f05a78239d0ca490c60d030baf0b9508ef48e4064886d58dea836a0711831e03058669c287865d410010a7015c6166c0b37221b061648248c2b83242335819ae194a0c928c8f487904170613c192116e40b730ca5040047ff829ac0a6c0e7a075383aa81dbc07b407c701f240f9407cc47cd81f381014080f23210401481a221a80862403211de84744473a243c123e120a11de864845a70169809048b3b0ca50adb20890da7436b236c90da80dae06d9839180e5c0e3e2089064844730462023088cd6066b81949230c1b3221a08684433881a982a8c100516d4885f08b2a15450d4c8d4f4354219c40ce80cea0366035d81b2c05b445b3a219c10dc082a4783a36c9220a0db303e8238f817b40bd30b950e3e0b950401481a210d88064454810dc0f0742a8a1a991a9e86a84870019c40ce80cea03e221b301aec0d96089d216d116ce8b26223d064844f9814000a040a0703d123c1d0fa085514861217a022108d4f4354218780ce20674067501b301aec0d96032922d9d198c190a080288670437020a91e0e855146d3a1b591b6486a646a7a1aa10da80dae06d9819c40ce80cea039481cb81c7c06cc06bb036582030109f02da22d9d220a1f420ca48cca0a550db2480e8369d0dac86d406d701ca40e5c427e16960b4a0477a19211674059c0241219491a1c86761b3d0671067981a9885c422fc4e94192113f610c242f40190919660cc60ca510e021f70cb217f506d41c8d085a0aa30e46439221b501b5c0e3a072d03958843c16902b04369d0dac8db2436a036b81b6607290397038f8843c369d0dac8db2436a036b81b6607290397038f8857c23bd0c9086a646a7a19c40ce806840366035d821a005b445b3a2cdc166c048245a786528477a12601264120a0b4c194a08dc242a0b3405b442ac2413035d419490ce21b320c92866603340b0f84fd817a00aa08c864354233a86cb41ac919cc1aea1a9c8ce60d65055142a8217a042f4100508f088c60230908e8846090a86d706e485b524294324c1b5072d4147816ac24ba0b5424ba16d48c8f4647218a08344323d191c8c72031d032bd0c4c172a16d486494647a3239189c0628082b0caf8433882a884306498433010d841542da9191e8c8e4314105e82952146024142429105486e446d706d6823c21268126e242a20ca19261c8c8724436a036b81cb40e560647a3239189c41a60c928e3a438f21b501b5c0e46039481cb8184e8c8f464723138831c19251c8c8724436a036b81c740e5a072b105d86390caf831d05ca85ff85ca826004d88647241880ccc32be16d48c8f4647218980bc4172a191e905a065d8caf85b52323d191c8baa031c05ca83242359c0d98058245a5065282890caf867301ac8577c19c46b9c33986ad4305c2e541b506dfc2da90c928bff0300902b85a58482830b24100615c236c485411844854305c16d4864942e522ff80c1832be0c180601195f0a170252098e8221090a84db902985b522f6c0bd4172a16d48649430b230ad0c00060202e523058657c1458095c1342080088ef47ff83de80f9807e6203904004477a1f380fd040721b6638fa103484824673a19d0685c192519b60cde195f04784324a2898144e0a560485232bd112c0c1a1367082a471f236cc6d9423bd0c9086704673a19c40ce8069c06858287d192e120a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21408 25503 == pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21408 25503 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 11 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = true) (b69 : f 69 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 97, 99, 137, 138, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b48 b49 b68 b69 b72 b76 b96 b103

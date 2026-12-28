import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119307280490633)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (leaf 30239321546759) (.fork (leaf 56627600613383) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64325524299827)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 99517816152213) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323533) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 114912858267791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 46734814781461)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568904) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 70926084186217) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956185305) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424137) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4489729) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 117657408552976)))) (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091)))) (.fork (.fork (leaf 11677319203) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28e09264c29743da617830fc18228a41930b630ba64fd2613b20a8b04554dd263d460adb054585f6c786133499de8824f246931e8d068f4f5267ca21ea296a4c5f6477a225498f41824f272930b590b4c8576262930c83049e485261a420d809f24c791c128e0cbb0b5d827ec15ce1ec71f908d3c278931e730f994b1263f1209e5061d824ec2e16098b05b587f2c6f112f899d5882d4a6f1308c90f3287c5277130acb16584ae263f120adb0f6d82a2c131616cb0fa5832243f921eb098c4c200470220d809f44c7a342cbd2e89852e87b4c3b6a2e09057587bac13d617830b8582a2c2d160c3b056d87f6c78423cb105a94bc264ae20a329b84c7b4c14660c93051d8cc26111615da9184c262c3db53d0993e887b6a5a131fff06c6826343c7d39098fff8595c109a08d69084c5c341a862e098eda8b9443d45260984458206a74130b3505964a8263da60bc31cb08f0266c220a329604c26ac2b36396105dc4e0262e1608da9404c2974157a08bd1ff8c2d4c5fe338d10f514dfc61532082093f8c26ec164d3bf1848285d1257e308d506c04cfc616c61ebc91f8c200414ba0a35045082f741112159b0b8582b2a43e30a5d05ee8e58419fa15b89378c5aec100d3af1865987acc129932f18ee4879043bf609bb0f5d4d3c644020b949278c33cc146538f18f6982c2c1916170b05458776c66e2163b15584edc614661fe306794cdc614ba08db0eed8228c6ae30d7d06a9495c62e160c3a9cb8c7b4c11b60adb0b8582a2c187617db051987f8c1aa52a718f6982c2c1916170b05458236c3bb6163b04518354c40e30d7305194fec61466098b049d4dec613ca096505e182974177209ab0ad585c2c111608db0eed8766c114621b185a98fac63e7a0bdc9758c5f0c1a1a16a29358c2d8c17b93ab184b1828ca55630d5305a987f8c79630cb305194b2c63ce20c889a58c200410c2096106c04a2c611460bc30519482c63cc60a329f98c2a2c17352f318b2e85ef458612731840082e8414c20d809998c279416d2088d05b0822243b6a1ecb0b45827aa62631fdf0feb82ffc185e0c5f0aff82a3c3e7e087714e887dba78630b6305a94b0c610fa1e729a18c79043d420c789c18c576418f23031851c820e2406325d104f24ff462e160b0b06c04df4612c61db293e8c262c3e953bd18b2e85f6413fa15d891e8c223416c23f511da8876d24ba30b790fbc834da53a3088d1f684c7462b360bdc90e8c79642bb13ed196d08b18442c226d184a587d2c2e16098b0acd830ec3db625e09a68c5c2c2b3524d184b2828ca71a332510bed4a34614260bdc9868c258c16a520d18faa82f727ea309e505b482d84111a16b09da8c7bac15160b4a99a8c5c2c3bb523518eed8f5462e160c6a96a8c336c1116171a92a8c7bf43e893951845587b6252a309bb0efd8772242a309bb057d4f9462b6a2e51856d82a2c3dd5265184ce829a274a30bdd1528c350c3d453251854582b6a44a31e9d0f994f14618a20a5104574d146137609c705ca4e1462b6a1ed91828c57ac13160caa9fc8c7f6417712f9184dd82dea6f230ae50f9949e462be60b949dc8c57cc3e652b9184e98567418d21f3305ca82b9c197616c69cc8c26ec138d299184dd85a9a6323159d0f99486462cba1da70fb3824f411a61efd0b694aa46150a1e4706a3832ec13760a8705c3830e42e71289184dd8f202612308010fc4827941b0208c90b90879a42d612b118570877843c81231185aa87dd27a2308010fc4824441a220cb09c88c27943da63c2112b087a8a7c233c2105194b846132208c89b08c2e6c1516163a9d08c32ec154d2a11860082a9c7f820cbb0b7082f8461c12411845987cca70230a5d0f6982c2c77c22c609ff0c29743da615cb16d08ef862e1617830fc18de0247c3165d04de82ef42da535e184b2856e24bc33c2110704e78614ba0bdd0b1a890843b353ee18f0485b9414d136e184008d0043f113ae185458322a55c308010fd08db0245c32e2105694f38614ea17b49670c2004190215d710704e3862d7609469470c32ec61c308bb0f204838614ba1ed315b087e0c72c22a2105194ad8613ca0a5d0f698328c2d46178312b0c7fcc14653961852e87b4c3f0634a090b0c20043f1209e515d08360419a21fa10b58894841ad208c89630c279414ba1ed305858322c3d16170b05458262c11b6163b0fcd8aa8257431f890f308c4844a4208c896d0c279414ba1ed30ae582f2c3f96170b05458262c11b60b9b049d8aa8678420a330ff98a8842d4634a18ae182f7249431f890fff85a7c119130a1861c832e241432e210eec4fc8619d21ee90ee44dc8613f61dfb065d826ec16ce1da7171085b4a5a431f891d1087b4a4a4309e50f3485b442d61312184f2835a42d221eb09710c59742d060883049e4e886106608c89510c27943fe609430f514f08613ca17f305e185a8a4843088b06754e086171217890684880862de21e409fe0c5974154e16a7065d826ec117609a7057d87c1c127a178904418b30417b129c18eda87ac416aa0b909f60c798419aa1db49b60c79841b0126c185ee8eb061b021f9b04c587a2a4583170b0eed8354a59830c010b2e87d6413fa1e410be085f6241830d4305ba4fd0619060bd897a0c32ec137608bb057d8ad063c820d0905c448d0618020afb0f838a5042f1217c10aec4a50618021ebb057d8790412120b889b20c26943e323c8104dd877ec2d0e0b8704e387b9c187222010b9c82e5418a23f818fb2877225f030cbb045d4de0611b60ca293c0c76f42bb13b81860087aec15f60b890bc4824246b030af10f2049606160e0887065d876ec13f616fb0ee4858241711268184f282de413712a8184f282594178617b89e40c30042cba1ebb0f838291c1a8e1da70aec85f6413fa093d0ade82a143e0a0af10efc8f40616b21e409680c274c3bf60c0704e387b9c44020b95067282b943b921f330628823c43fda1f289100c900413a53c018ad887ee42e71340194008360248030a0b0f0587cca50030c8b054582f2c1191) (ReplayFast.packedGroup 6 0xcbb0b5d82a1c188e082706138361c18721df9043a8583419720b3517944b45611b631850b8582f0c135615b8988ac879411b60adb0b8582a2c135617db13f285d3c3b5a169d0f0482e2411f60cbb05038289c124e0a69052687fd43c5927e584f28be9445f21de506c789a042c121f510f4787c64134a28911694487963d461e430f4782694172a16c70f63832ec2d760a870b3d8361c18720cb90f9c82664151a0d509fb2c7a3c3e3209a505ca8e64479012b658f69830cc15ae1e0f126482b6c514a0a8b0f30823543dd61db49f32c29742e9a16530faa8a34274cb2fa50b5187a8c784231a50eed85c2c2b360c3b10704a19614ba08130f618fac42ca52fa5856d8c6141516081311544ae9614ba1ed316028aa141466096315108594c534b0d7d05ee4c69614ba1ed306a982d4c1ae60d7d04b187cf47e8932a584008776c2fb61fdb0b8582a2c2d1629f89452c200411b60adb0f6d85c2c1516098b05858572c3dd61f4b177c4f49613ca0a5d0f6987ffc2d461ea319628574c3d8608f306b98354c3bb60bdb0bed87f6c2e16088b054585a2c1a560bab06358566c1196086b0b8d85a6c169609eb062c82f7415621f550f9e832f41a860a150b5a87bb4119a094d0bb882734100a17850afc4cb1614ba1ed31ba285c2c3bb60d5305a98284c12c60b631fa2c28cc6c220bdc9ba2c279414ba1ed30fff8332c11361e9b0acd830ec146609b304b18a88416a60bdd05ed85f6c3fb6177d05be8270c1afa088b054585a2c113a092b043582d2c13d615cd0fe682c64156216b50f26830242fca160512dc4b61613ca1edb18c28262c3c2a310498c2c7b4c11b60adb0b8582a2c187617db17c44aa161876163b0b8582a2c15d60c8b100249216164216b09c42c236c15b6170b054582c2c3dd620049b82c297416161e8b0b858262c15d608db0fcd85ad43d4608bd05ee4a41612b20bd89882c7d2c156121058610879027c0b0a090518829a26c0b0a5d1a7c8354c16a60a1305b182f74580b159b0fcd85c2c13160aeb0f458801655c231189ffcc356412792ff98eed85f6c3fb6170b054585a2c1616159b061d82b6c13d62ae1174c4a7e6161615cb05a5827ac5df30d8115708872475f315b50b9085ac265f30af104c448be613ca16c50f098354a69f31ddb0fed85c2c2d160b0b0acd827ac55c228189bbcc2adc195a1eb69dbccef442fb23d790f9c48de62f520b949ebcc26f412792d799828827626af31fff0b5a82bac3dd6170b05458332c11361e9b056d8bac47842089d0ee6857343c260c089a3cc22b4147d247985738579c197617bb047d87fec2ff61dc90f2887dc43e521f9d0bc448ee63f7a0cc29edcc9bc43e512db98400835844ab125b984f28202c3c2631b986a98776c2e160bab0635827e413093ab984818fb4255730bc30b52828ca45731f8904f287b4c3c4a0c5f040587c52517308010bd0859841b013f39992887a8a5e7308010fc482c2c2b962b3999f483602667337e91f6848ce614ba3d9904ec88fa42d461ed9149cc32f46273177d05ee484e6111a165e9f1cc572c1796170b054587cac17363d9904ec488e614ba3bd904be8b7626873163b1ed4490e614ba097d062c4a0e61296174b0b8585a2c18761f6b1ed487c5277b3080106c0831643e16088b05954b76610020a5d06c082c2c3e160c8b0b858222c151608db0595858ec18b23da9116cc5df42d453cd985858322c3d16170b05458262c11b6163b0fcd8f6a474a13759852e8252c47d2170b06a18c74246b30d8104ec833043d6135598445829aa4ab30c6106c04e5661616170b06c54c56611820c8890acc5c2c2b9608c8972cc29743da61da30bd18261254b309290ee44c9667aa20984912cc200413ca0bf10ef8836046dc20b0b04b485c2c77113f998650836025f331f030541824f24f331ee3049e4ee6615f2093695ccc35342e9a0ab30f764f66614ba0c0319344d666131625998fcd82f7273330a5d0f6985e0c3f060aa29f4cc23543b692e99852e8dfa47b521db50ada87a8c117a2fe89e4cc2be43d1d2c99867c831ba69330af90f9749266186a0d809c4cc20043ffe1e910560823043dda08cc9b8cc279414ba1fff0bf8830d415a20889044e824543f9a16a306be8224a623308010eda856d4503208d5061a8eb02743308bd150cc2df417b932199ff08e04419463d0910b04d0667da224199d748dfa270330a8d061f4a06614ba1db50ada87d545fd3083505ee4dfa614ba1603040182f7257d30a8d06a74cfa611a208c891f4c252c3e96170b04c5830ec3db62c6894f4c30042cba0c19050c857625dd3257105754dba6151a0d5e9374c7b442d613ae98acd82e6c3f36170b05458262c12960bcb0f458858251d31e8d0f2f4c3a6180216c71cb487b1a5ed32251062e4dda675c2163a93b4c5c2c12961eb095b4c274c11761ebb065d826ec3bce1ee71e244e5a6197616bb045d8201c3c8209f10f2887ca24cd30a4d0b164e9a6193a0c5c9534c2a34169d32698f0182f7244d31e410acc82a1258d33da90f514d1a613761ee69234c23c42f123ba91c70833ea40d309ab061d8aa04146537a98f7387cca4f5321290f944eea61802165d060c858642e093da984f287b4c2fe6256092d4c5c2c2e7539a9846983114110931a98fea8360243531fb305424faa618a22ea98f8c85ce26d530a9d0f9949aa62f120b8904788b8a2655316f30f9948aa62fb60d529e54c5eec174d2ca98600822ec13f61e410bc88772261531705044285a6417c52f29860082aec128e1e4105e0877042e092329846c85cd42b412d298efd8581c4ca21dc89c94c2e5411ca1f329894c9ac42ca521298ff687cca7c5309891714c58243b9136298ad282e524c531f1b05458306a545338090f514c8a63d7a085b062d85c2c11160c3b066d8a2c250530c010b2e8288c3d760afb0f838351c10ce1e41054c82bc42fb23bd10aec826241b060a450ade8321243931f8904f2835a43cd208c89364c23ec19760b469564c30044b020b890aec823ec1532)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b1581820ec600527038f5287c527607376905194ac0e14ba1ed30acd830ec78052d038fff82ac43c460b0d1481c7c7419e531038f7682d32420717d50f8e4f80e14ba1ed306598798c534a08a29501c274c15ce1fe71e5e4f00e41620bdc9601c27942cca0c1311608ab3250071fed0f394c00e18260d529001c7b4c11b61ddb05a98354c2cc60d730f398790c11453dfd85ca8bef46bfb16c717c08e7f656220c0094fec274c138e1ee71f7ec8cf417292efd8f9985b94172926fd966e87b4a75fb1ed304d985acc7fe122fd93be87b4a79fb09fb0efd82fec197609bb0edd82c1c130e1da70f438ddf618722b7c93bec26ac187635b495beccaf42cb9337d861d88df6701216a29ebec597413a609a50f8c8bef419ca0ae50bb28772413f61dfb0bfd832ec137617bb05838791c148e1da70af38ef443bf21f33049e8578c3e092fbd8b2e82e547c9216c704e3832ec13760c4704d387c1c2bb23bd10bec87964127a1df9175ec56f43e0936bd8b2e87c1c3b4e2d48955ec95242fb132bd8f8c8ede2457b17d10f204f2f63be61f32965ec204c146534bd946e8d4f47a7a09e506bc82de43ef2098f0f47858dc767b373504d2826ec5a01233d8bd287cca7a7b3c99169ecdbd470e9353d9a768783417c2081116ae822ec3d760cbb04dd829ec130e16c70553877ec2d0e1ee70ee48880452aa2ddd0ed685d3c5f4a1ea30f218f2644bba0c390f4788f76134a3ddd8f8c87ce25bbb3c9914ee8977619ca093116944a77613a60c391caa87a3c172a0c690b72831743e660bed05398354419712cdd846d8776c3d460cb305a94a37619920bc91b2e87a5444020ae70f73832ec137608fb0f5d8e5745abb0c0105f085b843c81395d8600823c413123bf50f20891e43d1d365d9e4c8e9724cbb08db0f514e97613ca249d04c782de470ea1da11fce829b43c9e1e0d17448355457d13f9d8f068300413a60be1040885b842c6e1e41045d87aec197609bb04c385b1c154e16870f73830e4653a0b950b9487e945ed1329d8fc482194112a263515ea82322493b0c0104f28ebb45fda3c1d155682e2411f60cfb057d832ec2d7609bb045d8361c16f61e0d191687de43d1e163705d2831442b620b95043c85f442e7208990f204f0763b5a174f1b06823c413120afb04dd8271c5b5a0b9497f6ce7b43b5a174f1b068300417c216e10f20822ec197616c71b144e7b618020be10b708790411760cbb047d823c41b113aed8af88efd458da16891a768783451d934ed84f287de4102216369476c300413a60be10f20822ec15761ebb065d85aec137616c7055387dec3f0e16870f738f9b415ca241112564f9b613a60b950b9487e94174a31ac9536c7a8c16a60d5306b98f2c258db35ad0ed682a242e9e360d0f068893413ca1f790f47858dc174a0c5105ca87b1c2f3a3db896d6c2e943d1d35ad8f06827945a5a1f79186a4c6b610721f331a668317413e617090f2c829e2555b16c704e3832ec137608bb057d88032495b1ed3043285d941b1e2acd0f4285c2c14d608db0eed8222c2d460d53051d881c25a5b09d30478856942f1208fb067d82bec197616bb04dd82b9c17ce09c71be64c8b613a60b89047d833ec15f60cbb0b5d826ec15ce0be704e3856946f9b0b9515e682b9448212bcd84e982e5410ca0ae50bb287ccc1b1e1fed156685c2c11b61ddb0f5182d4c3c8616630f394ab363da60c6b061d82614599b0c1305194d33613a617290fd28daa418b930cd8ee4827ec3bf60cbb04dd823ec3d7635810bc44cd3613ca16c506c7879644682176512c0826ec3bf6168704238271c3b920b950b048e0c414622ac89126c27943b5a085d05ce85e742e9e2d0d1bc685b141b1e17651fb24de365f4a16a30b618d83413a63b750ee4827ec2bf61dfb05fd85fec197616bb04dd876ec2f7616c70fbd87e1c102e1e870af382e544e1a09a50ed289bd410721f330b84829e43c8a1df29386c3004172a09a5041c879e42d420a789686c23c4441a2a0d04c482bec137609c70ad282e546c1b08650bb28ea541b1d2a0d8af88efd47819220d8ad28f7d2781b15a512068c0341729240d843285d9456ea0d8e9806cc3a43d1d200d860082e242f123bf513fac7dc43c813bf584f28242449e933f5847885e2247eb1e310ad04f7d613ca16c506c785d94172a09c704dd82bec77020a6d193a4dbd645ea20f4937ac30043d760afb197c8790245eb22010af385eec2ff63074927ac363c1a1216c51fba85d3a41eb22b51bba4fdd62be20909172a4ddd63bf61dc91dbac33947ec92b75917c88d443d0923758f6982f542d6a0aeb0f7585c2c15160c3b056d828cc3b8616a29b3ac2d4c140a0bdb0445821aa64eb09e50b628363c11e2282904848262270eb098f0f068e6d260eb3f550ee4481d613ca09c506b182a94100927b58f698772c3f96088b04c5856ac127635b5965a828ca4b6b1f6d0ed94e6d63f123ad5189a892d411b6170b0ae58232417921dc90efd88ad6137637350f474b2d613ca0bc31af0492d63d463c210f478ecd43b921dfb179ac26ec6e6b09a50f8c8f202766b1f890f6982f2411921fcb04c5824ec1466393585a18afa2526b09a505ca4c4d63f1209e504248799461aa263584f287b4c2da21e6904dc826ac2b56170b04458212c129608db051d82ac43d463c2105198ef5616860b9095eac7b4c2b961fcb0b858262c11b6093b0f518f0843c860a3305a187a3c1a9e0951065c4eb56199234d51c6a4cb5613ca1ed30f8a8aae42b7134d58f4689356155a1e4e9c6acfd5441aa30d586c6858da41ab0d3117ca4fd5644020ae70f73832ec137608fb0f5d821747aab0c0105c485e24141235809caac26943d1d29558af8878242c12174f172ac363c45f21e1311a882e1254ab09d30bd485b94171208fb057d832ec13760ae70b5387ccc2bda0c5c97cac27942c9a31150432822543eca08690bd4831a41b1e16c5168a85a8c3d4616c30f2187a3c452a174f1d4ac8be43c2632590eed48a563b5a0b89047d833ec151a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170b044582a2c155609ab04ad85f6c5e35349b8fc4829743ffe0cfd041a8960c13521f1c978dc29743da61fd9168d832cc2e8622fd067e8c6ca5a3709e5052e8594c16a608fd0ef2856e2423708010bea8270c7fa616a30b5a8236c3e82170b1f49877ac79c1341b8400829744dd63fd31ad985a8c11b60cdb056d85c2c11160a8b048d8566c2e3617db05ee822f43e7a16b50b29824845be60d8105a085d324dd708010fc48279414ba1ed30fff8b1ac3eaa094306a187cf41466325306b9823cc178616b50b29824843bb60bdb0bed85c2c11160a8b058585c6c2d36176b06c082d04119a1eed0be4828a43e2a16c505468f64a58d7080104f28297417ba159b0fcd85c2c13160aeb058d87a2c55c23cab065a824841b020b4115558950c541216c506c6878dc3f6e0bb7059b834dc75573313049b4aaae3da60cb30f5982332795716b506aa83634569524ab8f1b87edc176e0d371ebe824da7e5732331795ca4ac5455372b852e87b4c16fa0d7d0f61856d4146609eb065985a2c3fb616529495c30ec2c76170b054582bac11b60b9b1d15c8c4c2d452a2b852e87b4c5f9615b50575827ac7fa6170b0b458566c3fb62e8b05ee4bf2e10020a5d16e5828d416fa3fd31ad98afc43b692dcb84008297417ba159b0fcd85c2c1316094b05758236c3bb61e8b0eda85a8c1aaa08d506c085c841b1a2f4a9c65c27943da615d3137e85b1446a52f4b84f28c6943c2a16b115a5c2a342d6d334b852e8d7cc3d4608db066d82b6c2e16088b05458572c10561deb048d87a6c2b360a5b061d85cec1036171b0b4d8316c16761eeb0bed8de2c3b6a363310684de2e10020a5d0f6988c2c2d6a0d55046a87d542f6a0d8105ee828842c421e2115458ba2e3d860d7d05198258c2ca52a8b8fc4827943da61fff057e8fa4c3fc60a1305198f70c2e3a09630f0a87794102a1db30ed482bb41191230b840087e2413ca0a5d0f6987ffc196a092106c0835041682174119f882f7416fa17d5041a87df43f6a0c4d06a987dd41a9a24830ef287bb414660849148149fce4ce61f551979876d455e621f317194b7ce3d9a0c4c9af9c2c2c1916170b05458236c75e521f3957087984191628a505458ebce68721ea29579c350c536532f3852e82bac2dd61eeb0b858222c15160b0b0ae5830ec1896171b0b4d82d2c15b63da90f518a8841a861f3d1f198b8cc72e721c90f588f9cc42e7389905c84f9ce3f120c290fe4823324ce70a5d1b598fecc17ba159b0fcd85c2c13160aeb0f458f8cc3b6a0d5514d94fece10020a5d1cd982df4146a3fd31ad98360411aa3e330eda4d6ce1616383306454e6ce636629b38546876fa63670b4306aa85ad441a63fd29b59c279414ba3d330ff98f6a41876163b0b8582a2c15d608db064582e6c19460bdd05be8834c2b6a0d551570876fc3f1a08769e99c29743d4608db0b8582c2c2b360bdd1b198f8ce55c22e3386c6821da6c6708011ea48b824146a2bf09919c2974128608bd0f9e876d464a63fd29c19c5c2c151608db0b1d8cf4a7fa70aeb0f7585c2c15160c3b056d8cf4e7b5216a291e9c35043ee93dd39cb88808a5ba70bdd12a188df42b3539d3852e87b4c146626fd0b858566c56060bdd05a98e344544132d3852e830ec2c76170b05458236c3bb60b9b10d887a8a41a70a5d0f6982df43d8616b51774828ca56a70bdd1a6882baa46a70a5d0f698d94c17ba1d9b05cd8222c151615db0b1d8324c40a53653852e8250c3e7a37090b294c94e3da60aeb04f585c2c2d160c3b0fed828cc1ae616529029cf2c42ca53f93852e87b4c3cba09430f9e858d4146608130b294f64e2b7e0b4f0f5f822bc14de33130f774c64e13861dc315894fa4e100216a3046d85c2c16160a1b06c0828843be93c938600859742f1208fb067d832ec2d7608bb04d387eec3c82093d0acc820825627246305194cc4e2eca2e129189c29743b6a3a190ada4d44e10021db5130982b044ed2159a9089c2f743d860a329709c26943e322fbc9309c200414ba1db50ada8fb0415820bdd0f5882df43e9623090b514c04e5ac61e611df185c2c2b9621c91ef14ef8e15d608db137e8fb0440453de3852e87b4c2b363ce30eda87bac13d60a8b0b4582b6c3fb616a306a982d4c1ae60d7d15814f38e10020a5d140482b0417ba1eb105a587d2c1516098b0f7587b6c2b6a0b7d0b514cd8e100223d106908ccc25ac70a5d0f698ca94514a0b530f5185a8c19661f3d12a14d98e3bb617db0b8582a2c2b360c3b056d8ee8c2d453463862c85e1248c70a5d061d858ec2e160a8b046d82e6c74a137a385ee87b0c2d453ba3852e87b4c3b8609c305198a88417b935a385ec8226473471ea10f204a68e13f63d550ee44868e3b820d509f51c5974414609d29b51c597413a616d3046987bf410c616f304294b28e18021ebb057d82e242f120a0910104828e3f46086304694bc8e52460a329b91cb8842fb1272384c38361c197616bb04fd833ec3d8e1dc911bc82e22724708f10f944a48e16861ea29891c30042cba097b05bd832ec137608bb04d387c1c17b217d9064c82264127a1f590f204a08e3f2a08550b5a4808e4a8616a29fe1c279414ba1ed30ad18768c17fe095304058bfc27b8709e504058c6143d4525c38b5d82aea738709d30bb287a4c7df921c3840082794154a0d6305a98794c1a060a030f09857e440ea0c050b6082c6271870a5d17a182d4c1aa6176314684bd0e14ba0a030ffe82f72768708010fc48344416220bb89ea1c32ec160e29e89aa1c7e9450052543852e87b4c64860a33061d858ec2e160a8b0eed82e6c534a0d529921c29743da61ec306b982f7473060d529c21c23b43b652843864c824f260870c010bec82f6417823d009bc1cc8a43da527838b2e8288c127a0d8304d3832ec3f4d2d8384f2827141aa52583903487b4a730733510acd4a60e3f121ed30fff824942c920d490bb488ae275071f8904f287ffc113a0ca90ad487c5269070d630b024920e12c6174c9c41ccd441a55288385658272c2e16) (ReplayFast.packedGroup 6 0x1f8b0b518dcac2b861ec30fb082f4414663bd505584c8be3da629cf06598294c679e0a330f6185a8c11b6170b0f4d85cec19e639cf1de7c7ffc106a210299e7c29741876170b046d85a8c16fa39cf98d98bc3a539f0a5d0f698594c1afa1fe30b518236c19b6170b0445830ec2e36294e9667c29743da60bdd0acd8766c1736170b044582a2c15d60b1b046d8776c1936163b0b518c59c429e165306b98a53e14661eb305a64853e3da60cb30529828cc3b861f7305e68e7847e1e16b49e27cf01c2ba623b69a27c29743d4608db066d82b6c2e16088b0545877ac3d36159b061d85cec10361eeb0bed82f7413ca39f70ef28fc3c7d1d218f86c6830da7d1f0a5d0f6987ffc2d6a0b7d0fbe820d42faa16530fda87c7419e60a33054682acc16ea0bf69f87c35545e1f0a8d05fb4dc3e7a1e1ea3066d8222c2e361f5510644f43e3c86097704d287c646e6a09bb0b4382e1c138e1f3905ca85d9418713a0f8f698e7dc780e15d311db8a0247862240f8f698776c2fb61fdb1b3185c2c1516168b04758226c15b609eb0b5185ad43ee60d7305e6858d273ef0a5d0f69879747ba615d31ee18dbde19661eb305a982f6c1116171b05a64f3de13ca0a5d04e98f8dc164a17250f92822943b2e0c4f048f8767c173e085f052f82e54101616c70f638271c197616bb04dd82d1c134e0d870f838f6dc64ee1e5d175b4c9de3da63c070ae988edc6e920a5d0f218c8cc1a861f3d0f8f82d4c1a5e3663065c8e19c2ca21f3691dbcb74c14b93db784f2859742d8a39370677824f4505217590484825125d6f165d0f69859f4127a39371c788f74c2ba626fd0b858572c7b861e4305a1832cc3e3e0b53069787f6c1972168b0b28827ac3e6e21c915708d44c5ac5393784f285b1419de394914144f8de10021f8904f28297476ce0911068882c442e221717042b82b5c2dae1dd7050083404149209490feb8202c6eae1e5d136b87a8c11b60adb0b8582a2c2fb636d70ef285b145812325704cb4db5e61a23dd2936bc835c13ca38d70f0a877942d8a0ab104cb8fd5c129538d79ee982d0c151a0956906bc36342c2d3f578b858b02464ad375784f28297468ae3c5705ee8566c3b36170b04458236c165615ab0b518c59c3bca16c50ae28265c14b209b9192bc5a5c66260c969e2bcc8cc3eaa2e089a2bc279414ba3c9711f487a8c11b60adb0b8582a2c11d60a1b0acd85e2c3dd617db05ee8865c3c2a1dc50ae282ac43ec121978f698a024780e0d530b5a835cc10260b7305fa858d2792f09e5052e8ab9c2ec20b61198b82f742b36170b04a58236c156216a30f0a8c59a662f09e5052e822f412861f3d19f38a05c15621e151e0382d4c6f621ddb0bed87f6c2e160a8b0b45823ac15b609eb0b5a8f4942c69281784a582d2c2e160a8b0475830ec3dd617db1fc985ad267cf09e50f698d98c46ea165305a9878542d8a0ab11b298252c3b860b730b858286c17e92ae78b0b8b39c1a861f8d04ab4b39e13ca0a5d05ee8566c2e160d8b046d85a8c62ce1dc50ae287d8276cf09e51bbd87b7c107e080b101389a9c734e23271c338cc9a62cf26fd12a14859e10020a5d058587c2c19161e8b1b8285c2c11160a8b04c5824843bb63da69c33c297455c21fa10f3087c2c19161e8b1b828ca9411160a8b04c58f69e19d6163b0fcd8fe4c17b939a79f95829743d462e09046d85c2c2b3620d09353c29743cba3ca717958d7cc6c653ca791938ac9c694f0a5d0f6982c2c191635b30b8582a2c1afa1ec30eed858ec40a52b2795708cc9e1b1a0cb69193cd7cc3d4608db066d82b6c2e16088b05458572c10561deb048d87a6c2b360a5b061d85cec1036171b0b4d8316c16761eeb0bed8de2a404f36631a638270c2faa3fd31ad985a8c2b6a08db066d8846c2e16088b0ae5820ac3bd6091b0f4d8566c14b60c3b0b9d8206c2e36169b062d82cec6f1534c797fd8ae1c6e0a2ae1065b8c91c3d4608db066d82b6c2e16088b05458572c10561deb048d87a6c2b360a5b061d85cec1036171b0b4d8316c16761eeb1bc54c91e3da628470ee187e341abe24631c23c2d0c146528479fe985a8c70f616b5046d829d42e161deb0bda4ae1e10020a5d065a87f5417aa33071fe98d6cc2d460d81046d8336c1682170b04458572c10561deb048d87a6c2b360a5b061d85cec1036171b0b4d8316c16760c4d05ee8de2c3e7a174c9983c200413ca1dc30f7a8b01c1b022ae106a0832dc780e16c511a987a8c3f1a0cdb06af8222c10361f749e03ccb4c73a52c078f6982c2c191635f30b8582a2c71963ffb8b1d828ca5ff72afb0ee188fec17aa25fb177d8d7ca47f70a5d1ea4856d464662b5292fdc20043faa0bd506c08bbec11aa2e08977dc279446a6292b0b628e74a55f70801052e8ff4c6b6616a30eda856d411b61fd50b85836042b360cd505ee4ddee14ba1ed3103d85e0c3f060ca3046d82b6c3db6170b05458262c161615cb0f7587d2c4cf5367b913d820024cf708011a3d876d448f6227b90e48a29415821eb09a3dcab8448f70d8d0edb4e1ee100216b50fa08fa4a40f7080104f2829743da627f304058cd2c7e56253b061d858ec2e160a8b057582c6c3cb608db0eed8322c1a360b9b0b5189cec17ba32d3045e87cf42d8a16b50b29824845be60d7306c08d94c16823e64939dc29743da61e5d05be835f42ca60cb318d985d0a4a770a5d1a0d879741b1a2b5b18cd8200414ba1ed3136d82df42efa0d7d0f61828cc196616530eed87f6c2e16168b058582eac18d609eb1570827e42d6a1e370fdb82edc1a6e09370fa08b84c1b0208650bb2858843f0a0b36936dc279414ba35b30b518ab8415b61e370fdb82edc1a6e0a8b0bed8ed6c3efa0d530b628eaac166d3b5b98d98ad2a56b708010fc48279414ba1ed304e28f74c4dfa38f11d7e8574c1966170b16dc8c61416a615cb05d5831ac2d460bdb0fed82df42efa0d7d044585a2c1256086b04f585ad43e820d81058c8588440ea34830afc835c42f0a0a6504644c66e2b8616a3046d8336c15b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d618b2e85e249ac308fb0b7d832ec3b7609a7044396586e2c2093cb4b0c2a741a6a0b2cb8b0c7a0ca2c316990bec5858613a616ef051f82c24171208fb065d8249c15ce1f33054e82394165a17f515015c9863e6a3cf6a930c314cbc821ed338a09cf042d0a6c010519822cc994274a12c9095684d54250613fe082e22a0c30c010f50828243b9209290f149ee8413761f070ed391e865c420bd8bdd0c274c138e16a70f7382e5477220c5cb1d0c200414ba0d7d0fbe8ff4c2d6a1f410ada556863ffe15b728d0859f42e266b4127a0994842f7d51a18fff8edfcf8820abf055785944d54266a10fe8856c2cd43097b1891832ec134e2e20b550c300455fe0ad304419ad046b0142a18400835843b6a1ec104ec53286d14274a184fd877ec197609bb05b396286d24230beb450c29743ffe4521046b9f48417ba159b0b858236c3d461e43064b964848e43373504d287c6411e209bb139187ce47afa1687061c5f4862cfa171335a093d0416ae55218bc499486f0820b88a290d408492425921bfe085e22d243088305695248618025e2105c4823ec197608bb1ac057886ac42167d33e09ad04f0815621852e82f7476fe159b0b6685c2c11b616a30b61910842f521fa91501832ec2d8e0b6705ca8341411a544218600877242e121f710fbd8970c3c815021bfe085e24e5020b88bfe0c23ec3df60cbb0bdd8269c19ce22e0b3e0c29741afa1f7d0b898ff4cc5820a3eb9e0c300414ba5d410b3e835f43efa30bf0b518ff4c13760b7b0efd8271c194e16a735a093d042f120b89216095b043c8209090b778265cc58156c184a087dc43b9216090b778265c51494ac18fff8235c3c7e62c19570856d285830c010fff913043c821f713060877242c121deea260c300415420a09048487724166e16290ad858306c6021f710ee4858243f1a0b36a7a0c597411f61efb065d85eec134e0ce7179f5ad062cba08bb05dd832ec2f760b6705d38bcfaba830a5d0f6982f742b361d9b0b858222c11b615db0b51835cc11257141852e87a2c6b66098b06be89662bc831fff32009a80413761dfb04e385a9c3dce0c172d8085e2417121e8d046b921028483160911ff5f10614ba1ed3360085c4c14660bdd05a1911065452159abc20c30041a122bfeb420c8ffc3c814841840083004c5024b813dc08790412821f7106c0877246b6617a90fd493c02f7031fff048487a343bdd4b8184008300414ba1ed304e987ffcd8020a33045987ccced020bdd06be85c4c6b660d8104a08790414120d090ee485efc12521e2913c883172ed030801060087e6c13161e8b06c0825043c827281850494a0611e21dc8b140c300418421e410fb8877242c121e090bd487ea414ba4f010b518236c2e16159b05ee859f4de026c010489827bade0374010f6953c063da609d30b61835cc3be67b019208828cab6031efb2c8085eec3e060ce7056958c0613a6178905c485bc43ee21dc90bd487ea4172a0c5d3c80c59cc2c3959018b2e823ec3df60cbb0bdd8269c19ce093d054182b4adc030a5d061d858ec2e160a8b046d82e6c534a16a2b500c597411760bbb065d85eec16ce0ba717cc82b4ad8030b1306898edfae8030a3304598f7fac8031f67185f87c0c15a55801860082b9c3dce15e7065d826ec2f7608fb0f5d85fec2f120b8915ffc79043c1223ff8fb8877227bff165d04e98260c55fe0ad306698302c3e661ee704dd8769c6d7a0c7d049e4abfe18020b6704738339c19761dbb0bdd822ec134e08870f7d879046e4617c10bc449dfe51721ed89dbfc29743da60bdd12bf8566c1ae6237c9abfc2b443be9257f852e82f743e2633090ecd485fe2c262cbe9f3fc2b4419a21fc29b3fc22ec3d760cbb04dd823ec3bf6178905c4833c43c121dc89c3fc7a442ee9287f8400879842b6a1db504fa82b04196127bf840087e243ffe0bb10bd887ec410e20b49053b8203c141e090f0f878580416020c490f248ccfc557f1e8d0afb4cafe13ca16c51dc082dda597f3c4f0f694d2fe142608131e034e2fe4b3e09e4945fc34243c8130bf8b2e8769c3ece2f3f849e82b4c2b7a08d29d9fc32ec134d2b3f85b482ac2667f0a5d0f6989abc151e090b1d2f82f742b361d9b05cd85c2c11160a8b04a582bac163608db0b25829ac1936099b0f9d858ec3d4616a3061289d7c4cbe09e50f698ab7c3c2a1de51f5787b4c3ee63c210ee182a34179a0bd105fb8e7842d6a0d8d04ba8b40c186d2adf8f698bc3c16860a331504825dc12e608f30fb9835dc1b0a0bcd05bb8d3bc3fed275f8f69856b43fee355f0519835cc3ee60bcc9aafcbabc3da5255f8b2e87c1c3b4e1f671f8f8b884127a159305694997e1ae63eae9d2fc59f4184a331f0f518236c15b6170b0545831ac3dd6166d17878ec7c5f3f09e5052e8775419fa1f7d041a87fdc193a299f05bb8967e3f0a1de505c24a67e3b260b09059682e245d3f0927065d823ea4d3f17130be64ea7e2eca1e5911a0826ec2d0e084704e3831e4172a083905d28960470613f1f8b2e8dc8c5c420c7d0b694ec7e1aaa16b4958fca64418b9331f8f69886bc61de16a3046d85c2c155609ab044d87a6c1876173b0519825cc5fde1ff70ad6827943ffe3fef05bb859941a260cf30b7a87c72403f1fff18814ffbe4fde2f0e97f7c20d4122617cc93f7c25dc3fb236ef18d987754106a3bcf0ffb833cc193a1d93058482194165a27f114fe4dbbe14ba1ed3047e8244c2ee615b90ffb835dc69df0b090bb282e2442a229fc9877c29742cba1ed30b618270c2b861ec305be85df41afa20d306bb828cc18760a3b0b858222c1296164b05358326c17a217cd0ffb832742b5a3daf05c282ddc2eca1d93058482e2411f61efb065d85eec134e2a030673824f411c608d29ed7c27943c2a0a8d06c682fdc186e09750558486be16862f0e9f57c28cc5d5f1eb3065982d324d5f1ed31a278b33c795e36f71ee94f2be13ca1ed30f0a877943b8a15c519178776c17b617db0fed8d98c2e16088b054585a2c14960c3b062582d2c15b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71413ae482db42eda17570667859fcb162090b0bbf9aa442bde4429050982efc16120b89174f824b2885309e5052e87b4c17ba2cbf0acd878542e16094b046d8ee043d4616a304dd8790c1ae60b87051982d0c195e0cbf0f8c87e34171a0ab904db858fc15222ae10f585d7261802165d0fff93b24143216190b678242c44020a2f0b739aa442d760b8f0ba3835129d9377892e648880415ce1ee70af3832ec137617bb047d87aec2ff642c98bc48f554a5015cc9852e87b4c3ffe5c490b7f9aa443bde434905ee8566c2e1608db1dc087a8c2d4609bb0f21835cc2d0e0b87051982d0c155e0abf0f8c82ae43e720951061c8960443a143498600859743da609d30fff859f414261fe30bdf828cc161208b305c4823ec19f60cbb0b5d822ec168e0a2704938269c15ce09470fa2824f43e660af3049682cb4149a09a10ef187bc444d15c4984e98582c18161f33057387b9c197609bb047d82c1c3d761da7202482e22c093424114a0501263ffe0aaf2fc4c30046e462e211ad15de2614ba09d30fff94a2410ba08d70b7f879b42c160c0b0ba985eb43c7e1f330bdf9fec415ce09e705ee9750419761dbb0acd8b014f882097b05838261c3d0e170b0adb82afc11b61ea30f2182abc17b21651065c856c43f720c38a944c297418a66a913f84835f43efa0a131fe99022444020a6d0ed685b9c3dce09ef0b5d826ec2e8e6c08a044c7ffceb617f0984f2829743da609d30fff82f74597e159b0f0a85c2c129608db0f5185a8c3c860d730519822cc16865a09055f82abc3bde37350f8c826ec3bf6160705c387b9c15721f3305488594412a20af30adb87724156216090fa8829a2b4132201053685b9c3dce16bb04dd85d1cd81237350f175b026e812090914145d0263e8a0b59137a590262cba09d30fff878f43f460a63049982bfc121617ff35488207c10ba5bf10509831fc16120b89136482d12b7e30a5d0f6982f742b36170b046d8ee043d4616a304dd8790c1ae61dfb05c3828cc168615af0adf87c64dce20ab90f238251c12a20cbb0b5d8772411760cfb1eaa59bc614ba165d0f698274c3ffe46710f1e87e8c18c60a6304998775c15fe76712cb89fdc417ba159b0b858236c3d4616a306b9828cc16860b8d0adf5fdc6a6e23ea30bff9aa441426081f063f82c24171208fb065d8249c193a092ca9b8c300416ce0ce7065d85eec117609fb0f7d85e241712784120b8831fab2e3173f1db38fa8c2ece16bb04a3979c282e3171333488207abce315af3738c7c64134a1f04bb38c29b42cda72610b9f519c63ffe7d312c589f1c42e2e16cf0536859b46ef6094ebe38c29743ffe71412d588235c976216ff0f3685eb43c7e17bf3fd882f74ba822c053e209aec2ff630a5d0fff835f43efa63a10b518ff4c2d6a28a506aa9aec6936215b6a5d8c29743ffe6a910ef79c6c41afa1f7d05098ff4ceb6317bf05d692b043c7e15b70b5a835549363168d055f5c6c614ba1ed304e987ffc17ba159b0b858236c2d460d730519822cc89620aaead58c7b4c13a60a6d0ed6859b4ed227261354885bbc147e08130519822cc3e5e44b184d297a446e6958b1852e87b4c3ffe17570b3f829b43b5a166d0b1f82efc2efe08130509828cc17ba159b160285c2c136e08db0f5182d0c3f1a0cbebe98c274c3ffe413106b682db4199e167f062e85a9c13761f6728988ee042bdd5131b548962842efd4131860087b4c3ffe6ed10b8b85b3c2f0241d105c79aa44d8020a330459970c4171216fb0edd8221c53d15c31852e8274c9ba2094f3de882f7476fe159b0b6685c2c11b616a30b618a7a4160e0cbb0bbd82b9c3fce17090f9985ea43f521df2bde8c29741afa1f7d31d085a8c7fa628a50b5a878dc3f1a0d5505a753746bda269d10b8987d3c3c121dc91ea1827ead3a33b7f3e2082e34169d51d18f998f50c15cd41d194f489604bda315a512345bb462cba1fff29309ce4411ae16ff38a09aa443bde475105c4823ec15f616fb065d826ec3b7609fb05a38269c15ce09c7044395d44e1a2167d2cb05c3462cba7a510ee487d94168a1f4505ca878142eb22abcaba8c7ffcdaa21e3ea3a8c7ffc2c120b090bdf8284c770209bb0efd8271c3dce7a510ee45b54610020c0105c4823ec19f60afb065d85aec137608bb04fd8269c15ce1fbb04e39ee443b927a5131d09d1441b021f7110825e94614ba1ed304e982f742b36170b046d856942d460b9506b982394f601745184008300414ba165d0fff859f41afa1f7d31d0824f47fa616b525608360412aa15b706108b2a43c821e9904105ee463ffe1f6505ca92e46134a0aaeb9c8c29743da6729105ee8566c2e1608db0b51835cc3d1a7691354895a443da609d33930828cc11661f2f04d28ee04bd2309bb04e387b9c72517691b93087cfaad233cf70b7759a462c12090934205ea46134a1f190b825aa4613ca16c510bf5ca461802165d0f698274c2cfa726132088344c2e261613051987cfc14fe08b33a88878241a1246112c0085e243e6608fb067d82bec153a0cbb0b5d826ec117609fb04d387eec2d4e1e410ee4824f418ba1e990aea82ca41041751186008597413a60b89047d85bec19761dbb045d8249c134e0ae70443824f43e661e8334b085f64cc231e990f2051846180209d30f0483424e7c258010f2087ccc11761ebb054e832ec13760aa70efd9cd82c8231ed3393093b843e7e0c1f29f085e2417120b090b04829fc12260a33045991f84137673e114a051f8613a61dfb04e387b9ca6c21f32b9f0dd384180153e186008597411f616fb065d876ec117609a70443824f43d0617d905ec87a647a0149e18400827944efe28b90f6287ac42db20cc10b8c53b862cba1ed3050987f8c146608b330b097584a5c24d6105c454b86180260e12270827bc121216090f209d3862f821f7114a88daf289c30c013c20834243bf61e4104dd85f046d7960e184e9822ec3d760cbb04dd85b1c154e1dfb0f7387ccca6c209ef054e87824e6c32a59062e54d862c1208e50ee4878a41729) (ReplayFast.packedGroup 6 0x8f10bc4823ec19f60afb0b7d832ec2d7609bb0edd822ec150e0c4704d382b9c2cf6080706c38251c14ce1e6705f382dec138e16a7044382e5410ca56f90b0a914142d8a65050ef785d9418722b7d0557594163c1a7904a282c30bcb5b1790584f285b14b00a1f293e029b8143fde1765061c8adf4135d6e05852e9a7e4e80a16dd0f0782fbce4c217650546824fcf7f20c3904268adf416a17c05847785d9418722b7d04975d016800a0aef0bb2830e456fa0b2eac02c274c3fda1ded0f99823943bf230a8a002c7ca4151a63f93dfc8363416a21e8d2b4885d946ef97bf9860082e0417822f290efc821142bb163f9840087e242cba0bb1043889efc16ee0d3d1821824f41906370f0afb5a7e610020a5d0bf487fa410320b17063b85e3c3d9e1e0111068e1d2adf30801052e87ffce9f217e90ff482064162e0c770bc782b3c3d9e0bcf0f008d2f4185d74f98fff96b6490f21f7f067f8283c2d3e08df363c8783414ba09d30fff9ca64e2f21f3304599f1a43cba28091e03935e4acf20a1d0439825bc157e0a8505b18350c3c323782a6bcc7ffc3e522003054885c2c3bd66ed9055f82544155d71798fff825cc11ca0ae51e03877bc12de16130fcc8c6e2acf309d3057285d943e661df904398221294f3165d04e98288c19721739053988ee2b8f30879061c5b1e613ca1fff05bc87de412de0aaf0adb831443e324218a43cc27943c1a7f3905bc87de4dd32659936cc831d4a17253b90f9492ee49b7217370628824ba97730c9706288585aa77309d30ff687ccc15ca0c39366c858ba9b73165d051187ca418ba7ba105488787411665ab905a98598c3ce666b90b17824dc15862ca90fde825642bb166b98b2e82ce43e863348ad5cc7b4c3bb60bdb0bed85c2c11160a8b0ef5830ec10360adb0519922e43e461dc312a187ed415aa1f74a45cc350c12467198a85cc7ebc116e2d0105975fce610020a5d2d9c87e5410aa0c55050f82b7c2bbe40d8ad9cc29743da646390ad185e8c106615d70b878774c7f860b530f218776c17b617db0b858222c15160b0b0ae5825ac169666390f94826bc18a24e590bdb87a94fc316639b62c826ba8c735a39381c5e8e674561ea2ad1cc565c2eee099f2a1c87ca4f742485905a98598c3ce60a85059c824baa87309d30ff685fb43e660ae5061c9b364125d7039bc2c8297413a65dd90ff687ccc12e60ae50f798f01c3cba27bf35549f1a4e4c20d53137e85f6c6cc6170b054594e62bbb30a5d0f949ee84152208b33e348797450123c07100185c2c3bd66ed9054682fdce4c21e8d061f5bb6610021f8906a1975642e221fb51b318f0c2b5b31fff05478317c17fe16ff0fef87834f1b21e8d3b485b3662cba0a230ff682ca4d8b223b90b9c5e36613ca09d305bc87de43ede1daf34cc821da81b309d33cac8257cb6b21fed0f99825cc7b861e43362c82cbab6b31f293dd082a44bab21e430f398598ceab20b52aeacc7a8c3eea2609066d5d5663fb6168b04f585ad47d11795985c685fb42cbe1f293dd085ad415ea08b31aa18ff4c2cc63252a72cc200418026c590f9482a443ca20c510f2085edc184221c906c087ac4168217411b3a5b16613a61fed059487ccc19720ae5061c5e1663c1e7261342cc7a34127d48598eed85f6c3fb6170b054585a2c1616159b0b1585dac15b609eb0f468a60c3d4616a3068f8ab8446255399b40c8566c18760adb167085a5adb3309d305b7826bcd33217b6b2ccc274c2d5e0d6f0edb9a66615ca0c5113d45c66614ba1ed30acd830ec2e763b7105ee5ba668d321f291e2885adc12a20936a34cc274c3fda17ed0f9982b9414dd729984f28274c3ffe1f7f067f8283c2d3e08df2f8c82de43ef2096f0557856dc15ca0c510ad887ccc3e5208790539832e2be330a5d04e987ffca2321ddb0bed85c2c1516159b056d87a8c2d4645190f2e8350c780e0abf0557825cc12a21f33050e87ca28a3309d30fff9f1a472c208b31bc8825baa2330b5306a985d8cd5517e1984f28776c2fb6170b05458572c2ed621c90f8a5e86612a2081d0f945a8663cea1ea2a50ccf3dc147e0c3f17d28a94284330b7b05c38271c2b621739043c82e52a83316a333548bc2411b5781998c987b4ab0333a830fe65a0663f1209e504e998ba417921e8d054683634d9d27691055b830fc13760c0704e385a9c3dce6ee90f99822cc3f4a1fed3e34831743bca16c50f0e83034ad223a9f0478831bc3e523fe1150482a44119216a3335485b445b096ee984f2825cc3d3a0c5d0b9482e5411ca56910b629f1a416863dc2a974c7a0c629162e9b074877243bf609bb3674c7a34151a7691061f923a41aa67c690bed82d0c7e7148e984f285b1477025690b074c279411521e8d054683634ed220ab7061f98da411667c690b6295a4480d21f650ed28d142c6d35fa9044a9b5a413764068b6b4c7e243da609d30f738305ce4d21f330fb68767412e61df30b6185a8c11b60cdb0b858222c2b961deb061d8206c11921fb5051982644168608f4b934c274c2d4e1ee718c883172f8d33dd3165f571a6180209090f50859e43dc954698600822ec2ef61e410484946a43dc9486984e385a9c172a0c69062e501a63d760afb1eaa57ea657227da904dd82bec59460b890bd482e543d8e1dc70b5d85eec114e1ea721d4c587418b97da984e98271c3dce2efca6d4cc2fc9e8209bb0bc4824a4f74179a98b518ff4c6b6628a538d4cab847d3151a9860085e241712784122109daa415421678bb54c30043d421708b354c5a8c19e625a9046d56aa6117629a2b554c597413a61fff0bf182094dc025129051e8290c2c860b330b6b823fcda5217ef3548877fc2cda090b3a9491ca2c1530b89047d832ec13f60a27049387724149a169d049651ca63d5e4b2904dd82e1c7bb94b29857d87d9c2f1208d3047882c144e461f38b694d64a4aa52752984d287abaaa533b8104dd82e1c7bba1eaeac94c29b42cda0d3f042e8ed9aa25366f1054a87a54c8124e28af14c5e24c0920b88a714c274c3ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8850efc82394dc2962b58f1485ca41a5244b4ae5ac5974137a1fbd0bec5d2d69e6a08f1392285e22896b1789067d82bec2d7609bb040385a9c699a1f28a05acab844dd17f358f5885ac43d222f38a79ac300413a609a70ad38769c174e5125065d85aec137617bb047d85b1c154e0b670fc38331c1ace168705dd85e2417121f710494878a43c820c5d3dd082e5412120aa10af98da8c3f66080d2e3491c8410717a3584e985ca43f4a32a9062e5c8d63ffe16ff0478856942f1208fb067d82bec3df60cbb0b5d826ec2f760c4704d382b9c128e09c706739ea1417297fd5857187ccabfab0a5d241289dfc5172179904ec8346417b97bd584e991b543c52172905d287e942f1208fb057d832ec13760ae70b53917543e6565d5b4ea830ba8bab1fff0557967563d3a0c5cb4eac200414ba17e90ff48206418ee1ecf0f008e1d2ddab174f051f8227c10fe1ff7393051b56bf8a4a452a6a9b3543d1a72d5a16a829fc155a0a3ea16ad73543e5a1f3eae6ac32b468f16cd58fff85bfc115a17beaa6ac7ffca24a41e5284a82c24a4aa0b953faa85bfcc6aa539527925fd56b6aa1f710bc482bec137616a70f468274cbc2a5594adaac274c834a7e650f9987fb4e2c9635584e987dc42f1208fb067d85bec197616bb0edd8231c144e092704038789c17ce08870be3999543dca1ef30af9956542c9a0a4d39ca5995613a61fff057287ccc9e4a6c552cf296852a4ab09c72f52826ec3ee20afb0bc45b1563ffe53950fb885e2411f60cfb065d85aec188e08c705138249c100e0947052691e5412de1fff055787944acf21f28a3cac274c2d721ee50f79857cce72b1e350b1654e5613a641a52ab287cccedca7e64b6cac7b4c14662a0919be5565613ca09d3364a858cc15ca41a50fb885e2411f60cfb057d832ec2d7609bb05438361c14ce0c392e4a9ee84165217ed253c9d85416f20d8d189882ab43e5d5c958fff9c252d92b09d30fff87cccfcca1f710bc482bec137616a731e29c2569e4a16fea84ac274c171208fb067d82bec2df60cbb0b5d826ec3b760a870bc38231c144e092704b387eec100e0d870f1382f9c138e16a7044385f1c172a66153f0a9b85413a616330af99ee84125a1ded05265f85613a65e158f799b856c78a1f32a70ad50643da57615863782ab43edd66158fff85bfcd82a4f24ad0ac30042cba09d30f999f994183a1f29263282f0466916c15b20a878d41a5a164d05265905613a61ef30f999db943ee259e505269d7943e520a730f1a830042cba1e2d3ef2824f42f261efd0afe82ff43dca0bb50fe083034157208390b3c5f7962cba15d50410876f4176975e5860082f0477a215d90b2287e4ab3cb165d060e9319413aa093d049a9059283cb0ae72c00832ec1a1208fb05c45db961802165d3db282e2411f60cfb065d85aec1176087b04638289c124e09670f13879041a6a40e50f168293419e20c1d2632824f42f260bfd3ee287b9281cb4f650f7285914181a15a0a7b2c59742eca1e310fc982ff42b417b6586008342416121e41045d82aec197616bb05838331c1ace1ee522d287e4aaacb0c010ef382f9c197616bb045d833ec56817165860083424145a57c4a0b2c7bf417697e6586008274cf0ca0b89047d82bec197609bb045d82b9c2d4e1e410f9998f143ffe16ff0fff95194c78a4f24a632cbcc413c60accaa32c34d42c9a6524a232c26342b6d786586008597413a61fff068482c243c825801045d82aec3e660cbb0b5d823ec160e0aa70ef38331c2f121ee504948e9a42dfe0aad0f1f91694127a1e830bec87ef418fa1e72a2d2c35647e8179a58ee1828cab34b0bff055682cfa934b0c5f05568347aa34b15ff0556824fa834b09d30f799da92bd4b0c010b638bd04138d76a586008274cd94a0b89047d82bec197609bb045d8249c138e1e4105ca857cc74116ca5860087ffc1a121e41045d8d9fc19767725047d82a9c185a17890494831742dfe0aad0f1a878fa9e4b0aad0f1f5dc96180209d33292832ec11f616c705c482e541a1215f30f2082aec2b76367f0b5d876ec1a4e1627133459496180208bb05138249c3c820a4d0684834b2a24b09a70ed382e9c197609bb0bdd823ec3bf60bbb2a9059896b84a742532129e094e44a29d136125c8963e5a0b56a912cf36414b9622586008790455fe5644ae12c7cb410fd6c258f96859ba984b1f2d045f5d0963e5a089eaa12cb5443d4564258f9687efa884b09bb14a05e0963e5a1eb6ac12c597c3e5a0b5ea412c200451720d81048c82762804b15f70f9687fdabf8b4a4521425bf16bf120b88a7e2c2b8c150977c5848e99aa2af8b1e41062e8e84411757bc5845d82eec197617bb058382d9cd48963c58ff68e9a2878b170b058d5f7162e6a23f4aee2c220ceb8a1dbb2ce25d716180215bb0443879043eb20bd8ace2c5bec67e969c5852e85b74127e2b650edb587162cba17dd21a29ee1411c61fed3da282e54b18a08d327a08c2fc16ce0b8904dd832ec3bf61687042382b1c2d4e17e7062e8d50c101a1f43041c951a2b18b484511f0879cc56d21de705f385f9c197616bb04dd827ec12ce0cfb2f14961142f117b458f638271c2d7609bb05f387d9c47c23542a1a2c274c2c664da90f7985bcc172a09c70ee3826ec2f760afb0f5385e2412520c5ca8a2c7c1c3b4e7444a0a2c2e54fc8b16c704e3832ec137609a726225591611760bbb065d85eec160e6a4585d39ba12948b08f13cc25c9162df61efb0edd85eecfd097c458b95859ac68c56c45aa2287b4a988b1f073a22c7d9cdd09544586458d6cc15161dc31ffd561161712784104295211618020b670673832ec2f7608bb04b387bec3c820b8906848242410a547858550856c2f70b0c0104e987ccc15ce16e70f73832ec2d7609bb047d8359c3d762941185f82e24517e0852bcc2c5e24b30b08fb0b7d87bec19761dbb0bdd8269cfd0b088706739ba162cba2e211f8f82b4c17b20bfd049e5ea1613a65285057187ccc3de622e0a942c221473521df8a142c27943ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b5057585bac3dd615eb1fe985c2c11160a8b04c5835cc2b960c6b04b582d2c2ed60cab0464887242d621f1504ec82aa43d4a17f933f65f276427208b6ae4ec350c3c321ebca64ec2d9c19ce0cbb0bdd822ec13f61efb2a905a27683ca2200a44ec2eec7952093ca84ec59743e0e1da7142185762be3b66a10fc8856c29e3b6bed06728a7f2ae3b0a4706a3877e43e097b1d84a083602b63b66a10ad85ac762b96421d0b858350c4cb9631d8ee19df12863b09bb35f65f47616ee0aef1f6885bba9a3b08af047c829baaa3b09fb0efd91476197609bb058382d9c8239491d85858572c55c221c93f9a504763b4e6e84bf0ec7d2c6eb2098b0f6187b6c2d45561d840089dfc517224850b2c5687610020a5d0bf487fa445f9521dacc2977b41711421d852e8572c1796170b05458236c173637a2b20ec7b0c122666a8bc0ec20043d620ab1051082f42e03b3f8105ca540763b2630beb00ec20043f1209e50bf28359411920911068882ac2cfdb09e50b3283612f7db09bb2df6c7aec5ab96bed84e9877ec2d4e1ee70ee4884a418b97ded865d82d9abbdb160914a88957a9bdb09e528f687de4431d65ed852e87b4c1aa60b530f9e8ac0c1ae61f22a8f6c7c2414ba165d307682fcc3b2a090b110089efc151e0ae70f73907943cba0d3d065d826ec3fee08fb058387aec3b4e32bf0bc4824f4780e34bf14048b3041aa60bd912078320c2bed60eda63697db4ecda0a8eafb6caafcaeda466d1ed4999b2aedb0d5504f282974da5a27bf383a966143fe63da905c4830ec1476163b0b858222c15160b1b054d829ac19360b9b100f82f742cc62f9f1b90877242c121e0905bb89a7c3fed766d84f28202cccdb6d2d13df519b614ba0c3b051d858ec2e16088b054582bac14d60b9b0b5a8be7c17b94c6d869e87834b55a6ead34368aafaf0db17c304e885ee2d0db4fad0faa82794df5a0a8f0b6282ddcda5a370eb7d6c7c24cf594fad8f8487d549a5a67ad97878350c3d4608db066d85c2c11161deb040d85bd43f6a0b750fb6825dc15f22a11383a83174133a1dc904fd877ec197609bb047d82c1c3d761da737e25bab63b42412d056d82a2c3dd616112896857dab55b09e5040585c547b520a8f061d878ec3e12170b0b458212c12960aeb0ff582c6c2fd640ad0ed085844102215f714e0830da815b2abf0faa95cb4137621910b3185d32ae5b1dfb0b538bc3c1a8616f50fda82dd43eda0977062e82be4133a70750ee45b4b615f20976a696ce83c151d752d856585b2c3d96170b054585a2c2b360adb04f59e8e2a25b1db505aa8bc3a825b1ea306a18bc3abc5b1dc90504879029c5b1ed30fff85f343b9a0b73044e5e8b618021ee10bf087902945b165d04e98564c3d26422d849e8238c3e655c2d91a88e2fad85b1e130f29530b61802165d0bac82d64885b6611049e5e0b62cba0a990b4c920b6eb8a093cb816c7a343c1a602d860099734151e0c5f05ff830bc3fbe7dcd24e690f343b9209fb0efd832ec137608fb0f5d9f032879b1e0923065f73613ca72d53b4882de43ede3d7d0ed75973613ca080b0b2694532b39b165f065682d7a939b09d320f28d9fcbe9a08fb067d82bec197616bb04dd827ec140e09270ff3859ec138e16a70ee4878242d3a2a55062e82e5414d209ed0af687ccc134a1ef106c6828342c621ff50ba8877cc3c5a0b9306668f24abe9b382106005bd3610020a5d0f6987e5410aa0a1f056f8597c2d6a3fd3057587bac13d6170b054585a2c18760adb0fed8a9b2aa9b0bef117c87efa8a9b09e50fbc88584654a16a3143f87f0aa29b0801052e87b4c9eea6f8d04ee857742b461da305d1820cc2bae0b3f2cd28594c3bb60bdb0fed85c2c1116168b058585c6c13d6404d0bdb87e34137e0d550ba685ad43b6a092105a083602809b09e50fbc9c6a465496f8d840082974a81a638d0bf487fa410320b170bc787b3c3c0224d51a5e58e3613ca408d05bc87de4b3196d8d9e00857629b1b1ed305a98354c71860d6304098f022b31b0d8d12555a6363ec60b530eed82f6c3fb6170b044585a2c16160bab06358246c2b36086b0b8d87e2c13d616050602857e4d11a4c8d045f831341aaa174ca646c200450321e130ba0836042c421e210bc25a23610020a01068082d5c3ec22818a046c200414ba1ed33f0699834e5aa450d0fca8215415be165f05af85ad45f4a0aeb04f587a8c2e16168b061d87f6c16a60d5306598b2f28a1b6ed505468f8dc127e0c3f17d2928643d46410d85a19f1a2fc1b1597050f8267c1a3e49a5360699836a41a460d85c4823ec197609fb050392bd43b91520d8600878241a1230ccbe06c5e24deea0b88b606dbb546c0a740d86c685cdaa81b09e50b0a85b14901a6ff53806823ba901b334d293a5c036770209bb0efd8271c194e66f50ee45bfd610020a5d38fa87e5410aa0a55056f87c042cbe0aef05568ee044b0216b504dd8ff4c3bf616070b618772495ea08a90fb282d7c82ea35790fd75c7d691ea09bb0efd8581c138e0ca70ee492bd4e5aa5691337ac7d94172a1da5393482a3488e94af58b2e878242d3a0b893054823ec19760a2704938259c149a1e2d0efe87fd414d23ee1363a523d618021ebb057d85e24171248e9396a9bdd61a123580a7bac20043f1209e50b4087a04176217b1043882d242e921e0f0b878580416020c490f24857dc155a69750b0a85b144d5e370f05bb5a5d613ca3a0f05bc835dc7afa0976a0bac79642bb2234104dd85a1c108e09c7053c8c0c417297a75840089dfc51720b9911ac5c9d610b20afca93ac2794162e178f06178202ccba96c758fb287e4a98eb0ce504ce82e5418ba4475bc808274af0eb0c01253c87ce417820d50b83ac279419920bc93dea8202c162a1e0d391a9d2d4151e0c5f05ff857fc185e1fd70fef98ed4a76b1e8d0f9f58ed63e6a207b396a90794a4aa164d315a82e5411e21789047d833ec15f616fb065d85aec13761dbb06238251c3cce16a7044385974d56a5ab50ade94582b56b63c505f15aad613a6) (ReplayFast.packedGroup 6 0x96105858322cd206170b054582d54b806084b0ff582fac3f6a5c42b351c288cb96a0cc2bd51c2794b5860d7905bc83454162a0be50b0a857a49946090b32515328e104a16f52c519928e1aaa1db533c18b8cab147166d060093c8c148216410638829c4161e0c8f3791dd70c146d4f2386009408cc6460841062087c44112209d70beb8785ca647081136e158c8efa46432386c687edafa477a231993836341a6e093705db87cdc3c6e478328a29f914f78a551d0fda826ec3bd60beb065385a9c2e160a8b05758322ce6fa4082bd11d288ce44608110f1b5288e10220cb6b911c36341a6e093705db87cdc8f061fb50ef582fac2e160a8b05758322ce6fa5542b411c274c164a172505ca5408e13a60d6d05b687d5c199e1f5f04bf82dfc136e0c5d055385a9c197609bb045d8e7f4a28953c3860082e242f126301352e5770e73fa467cb6e1c56c45f225144bae1c2044b30a0d88b2e1d0974f78a551d28a15670e13a64f1d062e858cc15ca785d0b0e5070e13a639c3042982b942de60b95062e82e9488e946c38f5d8d1a4ae055ac3840082974fdfa68c31ed4830ec2c76170b054582bac17361db50ada82d54898717553c61c2f74146a0d80b461d8bf4ca0548c38400827943ef27efd157091d0cc5fa73030eda856d42eaa67438b90836028e8709e50b8a8f6a41876093b0b858262c12960aeb0fe587ac42b6a09910f488c242aa87425d04dd877ec138e0ca70b539020caa067bc4a8a1df914c28709bb065385a9c81055e4386aa829743da616b52e2182f74106a0b7d0f5b87c8c193a15ad05a194514146609bb239e5710e3f120d43106088c4418520d90b221c2004e17a1dad0f5b835542d6a0921041a935f45c261765059b896e445f23883062c55e0eca066783a47e829728f070801052e859743e12166d212e826ec3bf609c7065385a9c3dce4083045d82eec197617bb058382d9c174e0d551710876d415a616d3057585bac2fc639c30b31929742e16088b059b87adc16160c6b0acd8206c18b6788306c09d20cd9070bdd0b3e89e62e907080106a188c4419821ebcbc41c2974101217850ecc821643bb25c9d05ee5020e18022d5d31fe9c1d4171263012f1655c0e11760bbb065d85eec16ce0ba7397e52c0e151a17f6b981d640c439215cb05e585c2c15160aeb046d82e6cf47155038ed09940e1aaa1db4a281c2d9c174e48bcac81dfb742d616903852e82c2c19161e8b0b8582a2c131608db0eed858ec3f360d5323be82f728c076c4504a18d7cab4070aeb0f758ff4c2e160a8b0acd830ec15b63ba2ae01c29743da61e5d2ffe85c2c15d608db0eed82d4c3cc61f3d055e87c8c3b6a1dc31d818d2c2bffb0b0b1a589aff43dd609eb054585a2c15b61fdb32f65aff610021db50ada83354635163fd8b369661287fb60dd377e5f7f614ba0b0b0f8587a2c2e16088b04c587fac2c361f9b257e5a7f610020a5d0eda856d416aa17552cbe5fbf66be60b432b7e5bbf614ba7b5d32ae82f72adfb1ed30645948946b660a8b0f618ffea95fb42dd33ce5cbf63f5a2e213d2e58bf614ba1ed3057587bac7fa6170b05458566c18760adb3c7ec7a8c1a860b431089523f615d61eeb04f585c2c1516168b0acd830ec15b61fdb06a99e5f48efb0a5d0f69835f43fc638470f915cdf6100234b10eda856d416aa175511f8836029afb080126c69a6343bb60b711fe85e5f6cbda0bdcacbec7f5492f9697db83a9c0b292fb17d513605c5f62faa0bdca8bed51f4cd426bbd0418833942b627a7d04dd87c1c3b4e467daade93ef2f4fb160704238271c3dce65bd05ca822ec17760d39065d85eec160e0ba71b91551f6cd426bbd0ee482e9418a215b10be893ef41376168705c38271c172a5c79175453ef618021ebb0f838769c3c8208991b9156ef619da1774b5dec597413f61dfb065d826ec160e1da717108dc8c17b20c991ffc556f65c422904b2dec3004a17a0ae505ca82e943b92083104ce829a42b625f1d049c8d0c2dd7b08010fc4827943ffe0881064082a043c220911068887d24122e17170ecb8215c2eae08d70b6b8775c14020d01052482524f67a1f79106b522f65c42665cb85edc1d4cb9950bd84e987ccc53fa17a506729ee743b914f3d854e82b942d261df2b39ecac7ca289473d84b993c72f67b09e5056c857a4dbba4d3d0b8a8f6a41876170b04a582ac441ad4d3da41e904f42e5a793d05368595af27b17c50b368f8dc44021ee704dd8dcd4192d413dbeee87cd42f8a09e539ee8835cb07a2201048582b9c3dce15e720f287f5c197609bb0bdd82d5c195a08fb0bfd978a4132e16c51d328be947a49583db83a9c0f4c059483d857c8325ae07b0c013de295474fc8a425d2cc29c1d413760b890ee48329c2d4e0a092deec7904151a6300a5eedc1d4c05973dd906b8fd4416c216ad3f6e5f7763d1a1656aeeecacfc13c96ddd8ed09ab743da608110b0b8f444129623e90b85830ec151a095730eec2d0cfc3a0a32bf6ec252c16961f4b11f485c2c1516098b0acd87bac3db63a2ab56ecf6a41876170b04a58f44441ad42dd84e185f543be95cdd8b85830ec7b514cdd84dd87aec9ab954dd84a582d2c3e96170b05458262c2b3608ab0f6d88ce2c1bb0a5d3bae87a8c5c120adb0b5e8fd22eebb0a5d045e832f45af21db4bdaec2974e6ba0b7d0bbe8e142e6bb0a5d0b518ff4c15b615b50545833f472a14d5d8600833842bc21e40b2aec20042b361f9b0b858262c3e560aeb0f4587b6482bb15b521508fe62bcbb0a5d1cb082f742d4608351f285997615a64a5d0b695e97615a65c5d0b695a97619e25e2ca52ec597413a6169304c9908b284bb1ebb16ae94512b8bb165d04e985b8c19c6545d849e82a4c3e65445d85729e176174a0b94ac2ec7a8c2d460b433c0c5c176196e084d0f2f5817613a67e4505ca87e943e660ae7228e87b9aaf3b4c2d05ec59e7617ba0d4311885ee7618020c51210c856c4113222bca9cec7b4c3b861f730ee8876a2bb3b095906ac910b29b3b1f8904f287b4c2ec2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8f0635830ec130a08f3051954d2e13ca0b6934a58263cea960b433a8996872ea971f890f5188fa411b62b89129088562d29716b906aa87e243da61db511e88b82466620aeb1fe982d0c1552170b0525830ecf34a0bd0b525c2794185e080b0af49892ee09622010f73826ec3d76484aa625c59743e323bd10bec85764127a1e590ade95c72909756530f475c12e13ca34bd26c585b143d1e0d8f04d28b57411761ebb065d826ec130e16c70efd85a1c172a17650fb28263c18721dc905e48ca729b1734bd34fc8b4f2ab170c010b2e9c18cc6c61e40acc5c27943ffe4173047f82bfc19ae0a0f0b0785b3c2d3e1e9f066f859fc918615b73f858350c16aa1db5057585bac2e16088b0ef5830ec10363da92e499018c1af20b790b7f825bc155e09e906129cdcc46220c3128795fc2e3ffe7b7321059dfcc2dfe750b061285ba411d21dc904fd877ec17f60cbb04dd876ec160e1ebb0ed38e7f49b45750b86129302cafe6081130859bdccc5fa170b0eda8236cd431610b84f287ffc16f2096f05579aef4c4160aeb0b858572c18625b1d06288772411520ced12505882eea265772a105c27942fe61ff3058a9b5ca9817440b057585c2c3bd67372a205c29743b6a15b534fe95dcc14ea1fb50b8582fac11b60a8b0f9182e6c543177f3a0319940aafe709e50fff903cc16f20b150b0a825bc155e09e93ef995e0c2dfd7df384e983094a3e60c0b0b0587ccc15ce1ee7065d826ec160e1ebb0ed39770aa3e70801052e87b4c3ffe55130b8582c2c2b360a5b061d82f74aee616eb04458206c186250f3047a85dd4168609230baa828ccc6e60d8104b983084a6e67f730ef7923ce1376176514fe543ce152208112d8e503ceea266f72bfb9c7aec73fa4fbcb7b9c30ec7b5262fd2bb9c76d42b6a175531b95edce3ffe16f905575adce2e3216d8a5b9c790c47b973738b7a87ed2a6e70d13393a58dce10020a5d05858566cf1856d738400829743da60a333f7e830ec2c76170b054582bac17361db52261856d282e71f8904f287b4c15b244930b1287894124a0d2505cb85ddc11ee084f0b0f82a7c2b3e179f06a485f4ce81a1f793239951ce15f2092eb239c2974f5661e5d06a182d54ab6615e9041293ecc3b422ae120198a8a416154fb3840082794b9261db50b8a82bac3dd6170b054582c2c16b60b4b056d87ac42d620ca30f488f9fc1b0155b384008279416c20b692e49876d4122a0aeb0f75827ac66c6170b054585a2c16160b4b0f658360462b21eb0bd59c2794c4660b6105b490acc118a0915305950ace10026503057587bac13d6170b054585a2c16160b4b0f658fd443d6208890f4888522c16709e53a96824bccc661dc505628317c11de090b04d287c64ca060801052e82bac3dd6170b054582c2c11361e9b0acd8276c16960adb05ee8fd443d621ea30b3e82a443d221e4306c082ae46e320b87044f826ec2b5a501cb319c27943e2a0b6b0bb585c2c15160b0b0f759cdf2c4670a5d0af482094efa61da1157082c2c3d16170b04c582bac11b61f9b05ee900cc2d460b7d1d8f500ce13ca0bf304058317c2cda65c2bbe9c279414ba51533c6982fcc10161715062f859b484ba09bb0efd8271c194e16a70f739020c11760bbb065d85eec160e0b6705d3835545c421db5056985b4c15d616eb0f7585f8c2cc64a5d251685c2c11160a8b0b7a8227c11de0a4b06358566c18b60b4b04c282f74f10616b10fcc82f42f1a70a5d24a99c54c2cda425d04dd877ec138e0ca70b5387b9c810608bb05dd832ec2f760b6705d3835545c421db5056985b4c15d61eeb0bf1928b42e160a8b0477831ac2b360adb04c288b6417b9495384859c54eed260c5ea8a9c2794122a092f3329888043dce09bb0f5d9594e5aba3734b329c29742cba60530b369097413761dfb04e38329c2d4e4083045d82eec197617bb05b382e9c1aaa2e210eda85b4c15d6170b0acd9b20ac0a709e504e98317c2d8a08ef04d287c64d3262d5d045d87aec197609bb04c38791c2d8e1dfb0b4387b9c172a17650fb28239418721dc90f9987ce411e221a8b4c9dc2f46e6a1dad04dd8227c138e2c0505ca979742eca0baebb49d940c14ba0aeb0f75827ac2e160a8b0b458566c15b61fdb05ee8d5c42d455c9385aa88422d92770bd1dc09d24e68d22200aa49c209410223b3ca249c20043f1260130ed882ec42f621fb104388345c14ee1f770b7b8203c121e1f0f0b0082c0418921f0904f2857a4104a46130fbc9944c3b4268c31ed4830ecea27170b2a89c2bacca05651384f2829749bda166d0ed682a3c3fee0d5504059018c2d6a08352b0982f74599e4440ab09c350ca84a20c8a309c279414ba0c370f7c82044df464ded0547876b4101640630ffb835543b6a16b50fb0820d41b160b8b0b858222c2b36171b30315804e91867aa30ed09b68c8fc61ef91dcc5df8e100216b527b1975628fc709e506c6828dc176e1fb704db8785c196e1e372371821dc1016406339b1857a4104a51e31db3888043dce09bb1b9a824daa3c709e505bc82f94182a16151018824dcc8862201179a87b9a8dc7090b061292b8c2bd26fa2a571c27946962096105858322c3d167efd0b8582a2c13160b1510188212c15d61feb046d82fac2c761f9b049b9358cd77a1fb51f909790a9ec70d4104909968aaec76b63049e835642cf216fd05ec5ad8e19325cb5045c5cd8e13ca1dc52cd158d8e12b217d1284e82f642dfa0978a6b1c279414ba1ed31a588218412c20b0b0f858322c3d167efd0b858222c1516098b05bc8212c15d61feb046d8592c2c36163b0fcd96e8c16aa0cb505ee8270c3e460b4304ba829d414667dfd0afa82c742ba17863846d87ed42e161deaa431c7c642fb17063844c87e4415716063906482f7280c709e5317e85854cf056fa38485859b484ba7e452a8e9ef14a0466142add1c5ad414ba17d505ee8350cb8861ef50f915f68e18025d9d0b2e5b68e1b1a1f36a6d1cb884eb47782d1b915568e1a86410cb2d1c20043ec2395906c05668e6962) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x312117a18c62297f7489d0f205cfee129626d10b858566c5e857dfb85e5997ec7fc16dfb84e98313c199e082f28e8597ee7e622f42a2fdc20041b02395904705a7ee4da216b10fc48948419a24cfb1ecc8ff84b9f56efb861d828ec2c76170b044582a2c3c561f2b05958322c17363d993af558bee12965cdd2a6e5f3ee15f20d2eae7dcc624624208c8a67dc20043f120b9b0fcd82a2c13160bcb0f458232462420d80a87dc7ffc159e08df1bf4879b43c7d6f7b84009f5ec14b9777b8f2283362aef71fff3dbd98dec11bd7b7b8fff8bd0c6fd216ff39bdc29b43e7d537b965e8794ac6f71fdf048195ceafaf71f95042a8315414aa1f01046e925eacaf709d30b058302c3e65597b85e2978a2d2f71fc52164525eee336517ab8bddfeec12bd517bb33d9f9ec151a567abf3dc87242b96170b0575826d47d11567bbddd8257accf717fd353d82a3412bd5a7b84c989e62d4f70c753fdd887242b96170b0575858442cbe1eb5048187f7c5aba425d045d82eec13760cbb0bdd960943dce0b6705d399972ff77719b3ddd57eee3da61feb040d85c2c11160c3b066d8f842f7777dbb2dddc3634116d6bbb8fef8240ce7771e8d385e54eee13ca1dc504819bd32fb7716f5295d85cb414da09e50f698597c2cda1dad0fef82d7c10160903205d9bd342d6a0aeb1fe985c2c64a6089b061d8294c14661f730ae656aee13ca1ed30f8a8b12449a152bb8f4690aeac577513b060050aee2cbe74bb0ed09016cce765e5aba5dde2ec3fbe70bb202d9796af17759852c5dd5474f78a42c8a45dc2a4c127970bb8b2f82d8412064bdca05dc23b412c64f3b1314825329e770b43047682dd2ae770a6d0b2f59cee2dea713b1ed4830ec1276170b04c582bac3fd61fcb28cd87a342cbe1eb504da82c8cbd360b750f4e87db418ba501b0b535c4ee82763e88a89dc27843fc21e40a09dc7cd480b61f8904f287b4c99b6703b04a58352c2e961f4b0b858222c2d16098b0ae582d6c1876081b0fb587b6c14660b43055187dd416ea1fc304c8856cc6f11703b8fc4827943da616b10f5882644ebb6170b0ae582d6c18765deb046487f0c14661ea905a182a8c19b616db044585a2c10361f6b23f55d76e3f1209e505b582bac3fd608db0f5a92b6cbbd608c928cd87ebc3d525e9b0f8a8308c15ca0ca505ca85b1c19761fe7279e9609295b71ed30ee587f2c1116098b0bad824ecc0360a32a66dc279412e6655b0b5887ac41522099105979d56c2e160b6b057587fac11b61eb52f4d822a4a3361dcb04458592c17a216b904b282f0c3e2a0aa306528790c84ba09bb0b4382e1c6141755ba80d93c6c53f9655b84a58352c1696170b044582a2c2b96081b0f759466cbd361eb4af2dc27943fbe080b04819bd34136a09ad2ce682cbc15d61eeb1fe98327415f2170b05459c2f4149615cb05ad82d2c5aba16b12ef587aec17a21fc304dd822a412e66beca02dc2794122a081533cd87f7c12060aad2f7559e6e3da616f5374d8252c1a960b4b0b858222c151615cb061d8206c16761eeb0f5a9466cd3360a3305a19a5ac7085699b84b997a6ce3370af905975466e3f1208a904649fa6e13225bbcaf4ddbc6caf556e9b8b5887ac415220991059782be413a6425d04dd877ec2d0e0b8704e385a9c3dce5d1b04b987ccc53fa17a5278d85c2c15d608db0f5a97c6c3f5e0c3905e1832e43c860aa2af8dd3c74de370c9d2c1253c6e3f1215cb044d977ac11921faf0554826a49e3a1765064e82bbc16be0b1304165746e3f121ed304e99f86c2e1615cb061d977ac11920a330fd7822a411661dc9222e87ccafc371f890f6987fac11b60d3b320d828cc1476093b04458262c2eb61fcb2ef5823243f8608a90551877243c860ba50f8c82ae2c83709d3045982d0cd2d61db30f9987db4b3a9501b84dd90972c03709e50f698574c16860b750551856cc3f861eb90f8a51fae16ea15b30f8a56fae13a217c30efa52fae10021f890b5887ac43d220991159c577ae3f122521170887ac2ebd709d90400829743d627a752fea9587419821e5d0b8c547ae3ffe178f050f905cc2d3d5eeb84008279414ba1fff22d585e543f2a0855052a8777418ae0af70f7b8593c143e1e1f0baf8237c2dbe1ddf048087c0416ba08dd0eda82bac2dd61eeb04f5857ac2e16088b054585a2c13160a4b0ae5834ac18d6089b061d8232c1256171b05a582b6c3fb60cab1ed4945ac9ad70d7905bc87de43f5e0b2f045b877a4a925696b8f6982d0c15660b74a8b5c7e2413ca1ed31ea48ff4c16860b2f0519825cc3b8608f31e1087dcc1ae61faf0ae6823e416be0c9d06c6822dc439216b10f5882f441aea0991045482aa4fb560c5923d5823149f561fdf16c1877142ee20d4ca7d5c242c2b5a57ab8af490c7484b947abb7a685e143fbe0aef0485856b4184a15e9247990972fb574dab0f6c936742cb14dab84f2833143d8a165935b9516ae10020a5d0fff9662c17d217e90ff4820643e2e0c770b3b85e3c3f1e0a4f046782b3c139e17cf0f0085c0419ba3c9904f2836342c6e1f7904129a92c12165dcb3565878543bca1e8f351582b141b1e1f1904d29ecac3cb25e2b1f90827ec3bf60cbb04dd82c1c3b4e20a0bd95db4ac1376168705c3830e42e721f3905488790c47d21eb0b695c30042cba1ebb0f838769c6e462e210eec82d642eb21e41049e827042b821ee31548578ae3cb2176505ca85b1c138e0cbb04dd8269c3e0e20a0b515c7e242bd2166d212e826ec3bf609c7065385a9c3dce4083045d82eec197617bb05b382e9c1aaa2e210eda8b82415a616d3057587bac168617e3251685c2c15165a1d0b7a8363c14960c6b05a587e142d620aa905e85772e3f1209e50bf985c547b520c3b051d824ec2e16088b04c58252c15d608db0bad87f2c3d6216b10eda8264412ea08c9065187b444a421fc2b565c7b4ca69615e90b369097413761dfb04e38329c2d4e1ee72041822ec17760cbb0bdd82d9c174e0d551710876d45c120ad30b6982bac7fa60b430bf1928b42e16) (ReplayFast.packedGroup 6 0x1fc306c0902d4dcad65d78f4682cfa8baf1f0d0446826fc171a0b3ea4ebc200413b21ed9376b82d2c15161eeb20ae5bb5e10021eb13e0385ac2adaf17430f5159b5e2c020b010624937b2b5af273105b09fbf4e1ad72d7b2438ad2aa5af4b87052e58b5e5f0216c6a16bc272c1316083b06a99795c16a574d785469e55aa9af0b0b0f4585c2c13160aeb046d87e6cf47170d78f468e062a1af1ed33f7e9ed5c2e16094b046d92fac3d461fcb358e82d0c7f617b578ae5830ecf4ad6b578f468253a96af1e8b1ad99180cef0d63578f4682a34156e6e870b5b5b55e16ce08e7065d876eccaaf09a704439111af2af0d1f28f585c7ad2af0af9212b9895ae2af0af904d75455e15826742b0abc872497d5415784f28202cee2d5e578b098a20adcaf1f89046485a44624208b1058682f42f4af1ed325f59877447d14a578f719c95e15c6545ca92bc33e410dd6257867c9315a84af38111ff089b4497d608aea62bc2be42c5d7457917c8784cb8596457a9748597288af3d7d04d287c6418a26c86a42bc7ffc3e6a769706c6833fa80af08bb0f5d82eec197609bb0bdd82d9c3dce0ba7171085b4c945a0ad2a5cbc5c34ca05739784008776c2e160d2b063585f143e3209a538cb888047bfa17650ff78b9641b0a1f21062c5c65e15ce1ee7065d826ec160e1ebb0ed38e7f4989576978fff9ca5c1b1a1f7ea34bc7be43e12166d04089bc9cdf4572978fff8363411fe0aff046b8335c141e160f0b6785a7c3d3e0cdf0b3f9449c3df209e50fff82044cace16ff040585f1413d25f272b8b5dc5eca0e4a06ab8bd9b9c152a1f090fff82b64adce49b104f287ffc2e1a62fd32839281c2d8a1def3473826ec16f6168705c38211cdc2e55e7061c820e43cb20c310f8c95b1cdb196e17860085974160e17070443832ec2d761dbb045d821ec134e1fbb04a385becb02e1699054c930b4127a1e410b9a824243fa215a0ac0bc200487ce4fe70610824243fa265a30ad087d043baa16b4a7f3c200418021e4104a082bc4cb4609890490858242d6a2ca904aa8208287cf0c0105ac8790415e21705052282622abcf1fff377382d642eb261e70bec89e0cb96a1f3905575879e1802165d0b4c82a6497f56ee78fff857643e320aaeab73c7ffccc4d66e784f287ffc2d1a0abf0b869941c940e16c50ef79bd9c2eca1f653473826ec3bf6168705c38772418723ea905575a39e18f61da70b2e8f20450521699048487f44fd0d6f678b2e8288c172a16c704e38571c197609bb0edd822ec168e09a704338f2045052782d0b4c930b41212255106c15959ebe4e0c2534b35e59e1712707535435a59e3ffe0ad933339189c13f61dfb065d826ec160e1da71b919f29c8f4166678b46829743ffe0abf254385c34fdfa34b10b7a9b29c1aaa66a7043282abcbd4e096f33d398bf4834e16b505a18350cd5526d95150493854784208db0b8587a6c2b36349b05ee59e9e100209e50ff98f6a4bf760c3b051d858ec3c76170b044582a2c2d160aeb0ad582e6c3d5617eb0b5a87f643f6a092110f89968c1a8623d2a0d3ddf8cf0c61ea2af53dca1c18620ae53ea3826ecdc8d66a78fff82e542d8e09c7065d826ec134e1f0727438dc8cf94f0aaf305385972d94f165d0fff995ec15ce1ee7065d826ec160e1da727438dc8c155e60a7bfb9832643eb2093caf93c7ffc97216f2786009ef14aa3a5985383a82e243b920a0905d48790410a26dc2a993c7aec3e0e1da722235f49e2cba09d3056985b4c18e64a2d0f99922ec2cba17dd063e833643bb17127b2bd82e52a24f09e50fff835e416f2096f055785f14b44e1da13313dba1c936146278b74823a43b915a278b2e9df1c192a16950b74823a43b9209fb0afd877ecd77a0cbb0b5d826ec160e09870fc387aec3b4e558b2223826f44f0609fd0b7e8ef443c720a78bbe3c5a34cf8d57c78461832e2cf8f1fff055f92a1c3b420c310be285974868e0a950f4a91b1c11760abb0add82eec197616bb0edd85eec12f60b070f2387e1c2c8e0ba70ad895b1c3cb20d590efc9c11c127956c7863c858e42bb146c786009931c13760b7b0efd8581c108e15b10fc8831443c821dc904ac8f814101a0978b263c300418f61f0723a3856c43f2242470f20827ec2bf60959065d85aec2bb209870fc382ce4ab15474784e9825ec1af60cbb0b5d85e1c1b0e0a672c2350d1e828e7d47845d82aec3d760cbb0b5d826ec12f616c70fc3877ec2b620c510ee483394e48e29fca0a3d591c15ca2f353723c2dec3bf61ee7285e5591e6e6a09bb05bd8211c138e29fd0ad89c91e172a0c23049c879e2848f0c010fc8831443c821dc904ac82824fb8a509ca223c2f64fb4617d8ac23d562c2f6666a2a423c59b4eb857047b02385972a08f782d0bec5811e2d322ebd0bec5fe1e18020b892f1493e1e3d420cd8bbc3c262c13862598b3c3cfa8c2ffd47878f7c83094172a35fd2d4352e1e2b6a6bfd38be54e1e174a1738b1c3c59b43fad43878b3682a3afb0f7587052e87a2c71e23598bac3c297416161e8b0b858262c11b61ddb0fcd8354c16a63e030f9e8a9c2fd0f2329049e57a1e3b4a4fc4b743c31d4950d4e87861291e82ed0f16990f7183212cd0f0983061282b4af50f090d2c2e56a1e184a4144b543c5ea43b914a878b8697baae50f1ebb0f838769c6e462e213ed182f62d90f421904dd87c1ca90f1da726255921e18ea170d375e905cab10f0a1104a75a21e3ffe6ebd3f839cb54115a1e8d0bdf5fc1e3ffe4a070eed87f6cca0e170b0b4582c2c13d64b0717878283a960f430706c687a34151a7e06a183c7ffc157e0c8d0b46878fc809a15b6aa83c7a34163d6507852e87b4c3bb617db0b8582a2c2b360c3b056d9e3f42d457e07b96a9281c2fb60a8b056d87a8cab4616b705fb822fc5ff20c3ea503c2d4c12c60b633e345881e2bd2082505c45f01e19820b2106c05b01e2b960bcb0fe585c2c1516098b0f958236c19160b9b049d8f6a42d461ea3052e8f8e45272277ea7fdc7e242d62252106688232499f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c9d332e5f7be3fee0d772af782f54b7d575ef90b0858baabdf08010fc487b4c3ffe0bb10bd8821c418921e490ffb900949c5a08b515cc5bbbe2dae1fd70485920f4cddf63fd2377def14aa3a697aad77c2c2cdcdd6aef841287be4d2f972efb7b788802a5df0903383758bbe99de090320b995dbca9de776ea677c2a3c10ee54efbf378dfa42b360b9b0fcd85c2c1516098b04a582f2c3d167f6f95709855abedf0d8d05db5bdbef7da1ee6a7b7c7684def5776f9bbc821daaedf1ff7065682a3a8edf0ad70aeb9baf2b6df0d1f3e2782ada96df0aad242b5cdbe3d5a4156a9b7c585c156e782538375f5be180208bb04fd978b29adf08bb04fd8269cc8ae44470443876ec2df60b890bc49e104d10d616f840998c7282df0b4334375f9beb89e7efd15705b9be179621c933eb5d9be1216486f396a599be3bf609c7065385a9c98ea1dc8a537dfbf451725c4ea937c5f144955626fa02787b4a84df579d0bec5f1be3e0e1da71b5e9915caf39746f84e898e3aa8df28b930ab591be3d463c2106a182d0cdb29686f84768df4290df0995344e5c1beee9e0bf3054a87a54132a1d9511008242c14161e0b057385b9c3dce15e7065d85aec137617bb047d82c1c130e0c67048387e1c3d761da70bfd87834b35d79af8b088253ab35f0a5d0f6995cbc2b461da30fe9820cc2e1e1fcf05ef835743eba1dd305e982ffc2ca61ddb0bed87f6c2e160a8b0b4582c2c2b960b5b05a582b6c13d658af0bdb9215c109a0b3eac57c27943ef221c922a69f2dc167e1da13f97d915c2f12444705ec8b304ff0d572f840087e24ca5e0bb10bd887ec410e21749053b85bdc3c1e16010580831245aba4decba97c22641932482cb297c279414ba1ed3211785e0c3f060c330ae787b7c2bfe1f23056d82a2c2fb6722f069887de482ee093f3d1690794bc52554cb917c76dc90ae084d049f508be13ca47cf05bc87de4b79e6fcf24179da5c3c6e0d37049b8b5749895482f86378253c156e1f2f1cfe9562c3f1a66a2b7e7c7cd4cf9e1e372c438a7a2cf9f62bb21e751f3eeb9e4bcf2de7c32dc90ae705ca5e7d3edc3c6e48572c439b7ea879f084d1b5e9915c17b27da3069b5d73e8b9e084f0b0f93eda8b9f7ccf2e279473c6dd27ecf35ab8b572a39f36e90f469533cfd9f7edd39819535cddee21c93bfb913dc2e161eeb1fe98566c18760a8b056d87a8c881e29b2be67c7684be9e68cf326787a34a99f094f34bd5933e55c221f33ca79723c536568cf86af820fc171a1e5f1570887cc404e5c8eafa7d230cdbf628e921645dd3e1b1a1f0923db87834fa9e594f053b8213c2b9e1e3715349230cd6ad7d4f8b7b8587c3dbe0cb722a78dba2aa9f16c31fe9913da8a9f48c314745e53e96ae0a5caca7c27943da67e4f0619876dc3ef24177342c5f93e13ca4a4f06bc87de4104a2b4b063a92e3c3b421611374382ada949f438f155f99e3c469263573e27dc35cb89f09e53f7e9c13c2e2a3da9061d824ec2e16098b04a587f2c97d5704f8f699435c4392404f8ae587f2cd63a170b04c58236c12762f22b3c7c7684104a70d7063a9ce3c971f65c334be5ce3e3d1a3498a9c7c78848bf5638f8be1876e2871f1f3522c79cb5abb1f1e15066299fda9b1f09e5048a85c54b1ee680ea2c7c2004a91e1da10fd087984d91e0d8105858322c3d16170b05458262c11b6163b0fcd82094c90e788f18c48d6cc7b523ba310f99723ca0ee29b2ae47cd29c42cd6c8f8fc485d24104a5176aa47dba1c5e1e588f3c47c2a342e3d588f852e87b4c53a2680f2a6b9fb74e6066ef710e49dfdc89ee170b0b7587bac7fa65a030acd82d6c1876088b05458312c2e36169b056d820943d46580f3c078b57411760abb0f5d82eec197616bb04dd85eec2d8e1f27055382d9c1ace1ee705d39103c536646c3171085b4c15a61663252e82a3414de08af20e1859f43f860bdd0ae9822f472e5440fb7fb82972f01f507739305603e151a6956b407c27942e2a3da9061d858ec2e160a8b06459dfdadfef372b191982f72efef094b0575913dacfef0801052e9a7ece6067edd227b82bac2dd61eeb0af58ff4c2e16088b05458262c1a56159b049582b6c19561ea33f7b87974197a16d9059085962fdef0a5d189c92782ddef0801052e8572c3b960bcb0fe585c2c11160a8b04c582bac11b60ceb05cd824ec2b6a52d7174c85a8c16fa17210b1a513de3b6a4fd70ada563de10021f890b249e55c1a3e0c7539bb85c2c161649d736bb822ac19560a8b04c582d2c2bd61eb10560876d2e6ef084b04a587cac15d61eb1215082e42daef080124eb8360411560cab05458262c169615eb1d7c525de15f216aeb8bbc2be43b5d517784009b1dc3f114177852e87b4c2f061f830f07876dc194608db056d87b6c514a170b05458262c3cc215cb0f7587d2c6cf61db4b63bc2ec42f621fb1043899b5ac8ef3ed10bb09b01c439243fd317d9bbec7b51507785469970c19f20a6ebfdbc279410163012b7dbc2544af6d4fb796ae9a5eaef6f08f11fc055ede2fda0ba50f9451ede13ca0a5d0f698568c3b461fd3041985c3c3f9e0bdf06ae87d743ba60bd30bdb87de4fe6e08c50f0a824548bae70b73e5b8594c17fe165d04e99ccdc5aba08bb0f5d82eec197609bb0bdd82d9c3dce0ba7171098ade2da64a5705695f2de3bb60bdb0bed85c2c11160a8b05858572c12b60b4b056d92facadad70b78ed09ccdc17fe715739dd5fcde866e1da10f0691cdccbad773784f285f0c3cca0bb8a39bc7984654a082504a982ffce66f6437063a9c55ccb8543378400827948bae65d7331b85c5443920d690f348572c2e16094b05758236c3b6a15b50f5182a34137e175504ba8db842e420cb0b31bd80dc16161f0b064585c2c11160a8b04a582bac11b6175b05e587ac42d621db5221b990de151a09bea21bc7e24bbd6099104ba8232419461ed10fe1580decfae0a8b0f7582a34972e09bea7ebc20043d6251570b5859f5e10021e4b05a582f2c1ab61f5b056d85ac442c24beb0ba18328c7cfe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee5302e7f906180217d733c382d9c2ece1f6704738339c197616bb04dd876ec2f7608bb04fd8229c138e16a7044387becc6020bd91cd19881b148315cb0555826ac11921fd93b9b7890610021f8904f287c55688216d104e88334411921fb506c0828a43e82387eda20c2004156226810f4894e3b48831e8d0f97711063ffe950104b794c9c13761e7b0efd82e1c138e1ee75600be6042dfe657b287d879b42b361d9b05cd87e6c3c7e170b044582a2c131654ef04018212c12961e6b05b582c6c15360b2b053582f2c3d162ae10b5887ac4155eb38104328a4d3670308010fc48279413a61fff0f8a8329410520b95125082e442eca0ae5046882aa415821def0f998316411661e850f5287fe472e5f9818fff8314c12062f430501878fc2b361d9b05cd821b4175a170b044582a2c2f7e084b04a5879ac16d61e5b046d8776c1a76164b06b587cec1796163b5d4082f642fb245a504ac9879b75030b070b838221c197616bb0edd822ec188e09470f3385bec18021f8904f287b4c13a61fff055787c64134a8f01043285794172ae081042482f25e1020a3304b9823cc3e660aa30bd982ecc2e860ab90542831d44345f0818f698574c12c66c2d05b27820610021f890f6989284c03a1ea9051982ac42d62416f06a082e431e031f8904f287c55fa0208a904248772411e2db0104c47ec063da61f63387f76c061802165d05fc87c64f5221ea50542877e411660be305de8242415721e510f207f4063f1209e50f69892842d4a082905199e07410261dc3048e833cb2a0308010fff85ae4febe1e3f0f3682eb42dfe577b0bdf87ff4fbf673fb0acd8766c17364ffb0b858222c15160b6b0eed834ec165615ab0b55858ec155e1fd9243182c1c2e0e0cbb0b5d82a1c188e0d8704a3830e524027eff0f10829642d0a8a018f09877e43ca6166337386480613ca1ed30af28799412ca24a1051982bb412c64b730ed96b0063ed20ae90ee46300613ca1fff25bf85bfc1016090317a1878fc2b361d9b05cd87e6c2e16088b05458262c12960b6b0ad582f2c2d56163b0f4588724d5fe096f27fd82abc3fb20af9277f82e242f124dff3f7f8799418ca24a10ef782f242c121dc939f0910943bf54dff8400876643c420bd906c082c1c12820d41065d82ac4fade16d105e489282fdff2681196a85b4449414eff847d85bec19761dbb04d38221ca08d5aff950482a8ad5ff0cf9367f85e2411f616fb065d876ec11766556b67fc7ffc155e08f10f8c85f64160e0887065d876ec2df65aa8b87fc870ca6f550ffadbf85972c1ff165d0fff9a21ca24a7b7f0f1f9915c9ade0cbb058396dfaf6ff0aad3fdb56dfe8b4a28430bec52dfe144a457f26bf54dfe2cba09d33b439c95afaff283904f2575fe494209913c0e535fe3ffe657f2abfd66148ddd657f857c82aba8aff1d9532bd82b9c2dce1ee70af3832ec2d7609bb0bdd823ec160e09070f5d8769c2ff60b890bc4965ecd4ff0c0138df91e8459824f86b13fc2794c8ee54d72ec7571fee0fe1e7f223f8242c19f2647fb1fe962ea88ff09e50aff946941016090334e25c1fe14ba1ed334df8568c17460d7f0b2699efc17fe59a5297759efe12160cf931fe9ef14e37e551d05c485e24137616713c2097094151a09bf333783554aa3e0bc90ba690f14923969bfaa7799fbca37d71bf867c9ca1aa37f164d259f8242ca0ee17fd1bf494fbc2b360b9b0fcd85c2c1516098b04258252c16360a9b05e587a2c43922ae10f58833e4e50e63fd3f2295474f78a09bb05c485e24daae0ca70b5385b4c2cc60a8d060093094c602666f0f2082f24a0c20b9104598e262967f533f04818a6caa67f706f3b37833e4d2f97d3faa77974fe151a15beb69fde4fc13461f0f0eef87bfc6832176ebc9fc200414ba1fff3b6f87e5410aa0c55052a82bdc2ebe08df056f8577c3e0208dd0fd79ef7c2ffa09030fef8242ca7de57df0b8582bac3fd658250f5a9ff7c8fbe09e50bf2887242e621dcb0be58222c2d1615ab0f558fe42ffbf162305468257ce2f61f310fba55f7e2b9621c923efc2a34e2f57bdf8f699277c12164a1f2c1285ad415d616eb0f758ff4c2e16088b054582f0c1876171b056d828cc75e23910a4efc27943fbe080b055682794de9a16c53e8e9c66cd92576dfbfaf9437ce5be7cdf040782a3cd5bf0903256fc2ab4e0dd72df8fb7879bc1206761538375f37e14ba1ed31d749637c15ba17830fc1857fc12063218ac6fccce41afe0bff306f94bbaa1bf090b2baf5837eecde585f2cd25fd7e3ffe1f7f067f8283c6832096eabafc20043f121fff2c2f82ec42f621fb104388203c141e1e0f0b878580416020c4922af937b4943e4024a2afc5ff46fd253ef0acd8766c173640250b858222c15160b1b054d8586c1936099b05f59e17c1aaa174d0b3185b4c16ce08e70673832ec3b7617bb04bb822ec134e08870f7d82be4df89785fb5f79f7bab0bf0801052e87b4cfc3e17fd360f9487ca7de47ef264f85e0c3f0608430621990941ade0d55374f8ab84b33e170b0ae59fdbc1a960b4b044582a2c10361eeb0fba87ad43d222498accfc252c15d61feb129087ad43eea7e9b061a87a446dc16e9f8fc48279416161f0b064585c2c11160a8b0ff58236c2b560bcb3f4d8e66411921fe50b6882ee2993f1f89052e87b4ca9de15a30ed182e8c16de5c2506aa9f47c16161f0b064585c2c11160a8b04a582c6c19360bcb04a68872419da5deb169082ad42f9a16a90ae65f47eaa3e21610ae585c2c1636791eaa8fc352c1116171b3c8fc5d342ce209af0bc482be4b309511f8fff87dfc19fe54eebf0fc7ffccc3e5a1f0fbf833fc7da2096eb30fc79fc1afe3ed10f375687ee0de6625250fd4fbca24a2e20a90fc7ffca83e1f7f067f8906412dd6c1f8f3f835fc48321e6eaa0fd207ce03e1e8b04c587e6cc86e37e8a40fc2a342d7d701f8546829bc137e37e90acd82e6c2e160a8b04a582f2c42c167ef8546832fa8fdf166f043f87efc48316bef852e87b4c108617b4a9f7d0794a24a) (ReplayFast.packedGroup 6 0xcbb0b5d83144150e0d87061c94e1b2c2317651efe7984610221daf1d9e8d9030c2334190fb785d943b5e9a1184d28b84c172a62d716ae6284613ca080b054787f7c3fae0bff0aff830bc3e7e2e335e08d53bc5365dc1184e9826943e320b95597085d943eca0c390ee487ce42e7216294c0887ecc150a64571d9f8791b302309d30f8c85ce43e7216290fd982a143c8e0947065d85aec11761707315d8c10b7fc316d5053e77f863ffef1e10adb8a744111a096f288f82afc184a0aaf047c8269597c2f9e13df6aef863bf609c70f73995ed58020b94e5f0c274c19ca0ae50f8ca0f84e37ed5e104dd8230c6f5183e184e98b5742dc208bb0f5db3984197609bb0f2387b9cbd0e1f32eaf0daef4e37e1dc904dd82544170e0ab8fcf0daef4e37eac0104dd8271c3dce7126e4f0dbbdce60589e18fc3825e3e3c30d31242b85cb4184a09e96f70bbb84caf61ee7266e90793bdc31fff0f9685efbddc30811250f6bb863e1a4a6ee770c5eec174e6456fb70c26ec3bf6ac00eb70c7ffccafd96e18fffb9b863d1a08fed370c32ec117662bac370c7ffc11be1e8d0b2f82ab549c1eae18f698574c5805cae1b22bb32846d79f2e18f0691dbb65c309d32f48bdd8325c31ee704f3a8b8613761dbb0ed3b5d83f9c3f4e105f485c5c3cee164f58709c1bc14da094efa70e53848ede088d3eee65387f1c21e8d5270df274de99c4e18536876b4147df8e1f470859dd61c21e8d0efb7a387a1c2706f0ed6bc38311c30b0d1b317c3863c1a7f06d870c2234ff6dd0e18400829742fd21fe9040c8293c3c02e760dfb0c200413ca08093a2b83614194215e52c0c7dd863d7662bb3e3775d866d7a64573c1679d86104a34bcd3b0d215c196dc761a42b830db0ec35bed6db07ed8610022823052e76d862cba1ebb057d87c1c3e8e1da71414bf58484de090905ac87bf477a23bf104c47f5862cba1ebb0f838769c5052426f049e82d644f01f56186c682adb6ac3090352207558612960bcb0f45ac5834ac3080105008340411c23d10dcb0c5ae5d2c2a721386b7a58613ca16c50b7785d94134a6f66d8b0c27943b420811055b87de58f41c16184f29a5f43b420811055b87de4b6ddee61a3b78240c3fadce61860082bc411e232f0db30c790c19e9d661cd30876c43eeefa6104dd87b9da741fa618f5da5a8374c3d3a1280d87b9b34c309e55750826ec138e16a70f73bee8416ce0ce7065d85eec11761efb4030a2184122e08f70f7b8343c111e1df71bf48566c17361f9b0b8582a2c1316094b05e587a2c151a17f7643087de50341c861bfb7a068310c309d34b5085894164a17250ecbb3e8340c30a733c3a7018669a2094ac030c274c8eded7a10b1282c942e4a0cf767d0c787c3f3e0b1f5bd0d1e1d4b41d7a1cb508300418e20a7106c471e8643924beb386b7ee87e342eba1058fb4e8337435ad743507ae8797421e1f69d072e87e7421d9769d07ce872742162569d0e4a852d4193a1d6d08b884174e17bb05ddbb6841b1aa5a14b506768702821dc8f6d0c7e7d2d41ada184e982b4c2da6169354d0b96843f3e7fd4f2d0fa6854b4309e50ecf87cdcd0461f79067c8d0642f5de9a1cf508274b534309d30f7c9a08cffa9f1a1848b823dc3dee0d0f0447877dd8343fea140d0c3634146dfea184f287de4a9de4b02cf50c7ccc10e63a68d750c769c3ece165d171082b4cb4f616d2cb50cb574943de6a19cfe87be4dd09c6a18546930930d4315f7068f9f13b75436425049f76a86155a15f6cd50c315c3dee0a1f056f822dcf93a72ef27b774a863d767c6ec950c22ec17760cbb0bdd9140b0543159b0fcd85c2c13161e8b3bfb7b286151a1ebed650c2a3414ddcca1ba9785973194394a117a19fbf44e6250d6ca50c566c17361f9b0b8582a2c1316094b05e587a2c4e624bead450ebc842b5dc8a1b2379cfec11b60cdb0b6d85c2c1116168b0555826ac3bd60c3b040d87dac3fb2bcc0d790db9c43c8e0947065d85aec117609fb067d9a5eb4e430c750f46b2c830e4308ad7d807ec8611760bbb065d85eec160e0ba7287f72c8618020c6f0f97834fc2c7e1e5f0f2b85cfca64e09bb0efd8271c194e16a70f73888042deac5214b108252c2e160d2b06358566d9241c52186008772c1796088b054582cac14d60b9b6490cbd0c3e7e59853de29881cc60253c336ab857c43c8259c3333782b4c184209090f4e981742fc624390b77821942f099621860087e2414ba165d6fe08bd0c3e7e59853de29881cc60253c336ab857c43c8259c3333782b4c18420a0904ac824243c3a1e9d05e482e94c38a605d0bf182f642dde08c9043282c1c197609a7049e859f417ba7c45059e85cf415160a2b05f58306c3b521fb50fba82cc43d224beb111c87c2c6ab21784efe0c20043f12159b0ecd82e6c3f36170b044582a2c13161feb0b2d8592c18560b2b053582fac2c761e8b0fda92fad9b820b3106a0826441b0208c90b10822a43b920ba505ca8219415ca1da90f0e9afb39b8308010fc4829743da60ab13c0e87d4414421ea905548ea7c1b0224390b7787d042f0a1f750f3e82cf416862ccd0b81647062d72241973608252ce7f6170b0acdbbb042cda7b7af760c7a341a7e163f0f2f8795c2e7e1f3f048599bbbcd83c4c117a19f7ec9ff6159b0ecd82e6c3f36170b044582a2c13160b6b0ff5856ac2d560beb0b1d87a2c3fb270d75e60c7e2413ca1ed34c60b89043f6a1e6504b2823241466099105a185bb411e9c4c1fc60859b4e6f5f8c1b86b831d5ce8253b4cc60c200413ca09d10be182ac42d6209910f48917ec3c4209214ba085c2c16d608db0551859d41686357f2d5d8786c2bca098b0ed59e1b32e838a410fc479d0613a6090b75a0ad5041ada0b6d04bf82dfcce79eb418600859742caa1e550fc087f743cbe0bb505e385f1c3f8e0cbb0edd85eec3c0e16fb04738321cc40e66873bbd82f636a8309d37f2087a341a7e1e5728a29f914b30a551d04dd9881c2f120ac7065385a9cc6026225050482424a0c2a1418ee4858cd0283)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63fd2a8e9f914f78a0ac7065385a9c2f120b893180b5ec43c82b371a830828254281937184f28223592e216690bf287854439215cb0ee585f2c2cda170b044585a2c3fd615ab053585fad72e2098f3a37afac44f69b971ed3882b4c2fc6098568b88363b92e3ca7104c7857a5bce1b171dd38aef83a2e317650b36b69c480ae0ad316ae87a4cc0ba521cef38c59b484ba164d04ddb39c6138e16a70f73b69c42da60ad34338a99c6f46a0a8d3337619c613a60b955d38c2b94ffa9da7185b3832ec11762d5d36ab729c62d72afb10652857a5d0e2166d212e826ec3bf6168705c38599c3dcebbe1061c87a3da8e208b3117e89ed53561d471bdd09f6a43b9217ed366c711c613a616330f728332490d20bed50307a1c63b42166d212e98ff4aa3a7bc52d43826ec2f120b896bd885ea4158e1dc94ed087dc4bb8a4344d7d8c7a3d4f621da10af4859b4cdddd7b1860094874121227f4d3d8f66c42bd2cdb10b36909741376168705c3830e587627d7f7b5887ac4bbd617a5054895f1c1a9dc3b184f28219418cabbe106c782e94a43a405716ae736c613ca15cb13da85c2c3fe6094b05b58236c3e2a16b10f5c8e4d41545d9b184f2877942bd2aeb10ae58772c2f9627b50b858222c2d161feb0ad585facf0dabeb18fda82a341a9e0d55279d6bac7ed6208b34d5888bf3ed6309d30b368593484ba09bb065385a9c3dce1f336558826ad3563170b04a5977ac57d1cab18fc489a042da208c9054687a74179243a8d158c5ab4dd0dc2b18af4830942cdaacb1186a82d842d5a94b0d658cf26574c2174f0f969c0f43b4294b1b7438afa3c963080104f2829743ffe0c5304058240df6620be90bf487fa410320b170f8b831dc2cee178f0fc78293c119e0acf0f678273c179e17cf0f00857a413ca0d8d0b1b87de4111a24d573b08231479329b90fd98c29743da69d310ad18768c3fa608330aeb85c3c1aba1f5d0ee982f4dfa6217b72cd29215bfa6309e50fbc8223545219d31ca98a34c41a6251a5242b634c613ca1db70fbc82235722195318f84b5f451fa209e5749885d5d3262d13104db664c61a624b6ef498c7ffd37a208d7589892dbc2b6db13184f2b44c63ef2088d1d5c953bc155a09e50fffaef44118a1e150b62b3f4411fe0aff066b8583c2d9e1e9f066f859fc3bde096f055782afc3cb2176504d2833e43e32b4310f78b88c47902f6e17e18788c63b42ffd12a6b9fb74aa9dfc318aec8f204110e09bb0edd877ec180e16fb3d0c8f8a3686379a90b61bff442bb23c8105838221c13760cbb0edd877ec108e08bb0b7d85c9d5802097934bd825b412621e310584b39841311ffd18ed08b574e6060abb0fa885aed13c1cfd1b3f7a6f431fa31fff054fa6f442d3dd7d18fff8203d37a20a0ed3e8d0b5c1912088904b88896377a3088d54889fedb37a3be510af48279413a6c1d10b1285c94114a1d970bcb87ddc19ee0c4f048fbd7442e5a1dad36d18327c3ef2088d65a87d746f9f609e505569b68c3ef2088d14e89edfcf35217af046285b142d860cef0f2c829e43f0e08470b5d826ec15762d5d1dc07074613cadf5106bc82de43ef25f6f2191bad45b9a281a106c68585dcda20897256f79b461802165d256f87c4411220c910f0b87a5c152e08250408856c412f60d7b05bd832ec2d7609bb0bc38269c1b0e1f072bb1773462e5a0d8d051b880c4126e1e170f1b9921c104a16b7546885a243d125bed04dd877ec180e6fb712ee8772351a390d129378dcd411e209bb06039bedb21a31e95110082b9c3dce0cbb04dd82c1ca90ddf51dba8b8d443b620917047ba3d478342088d40d06dd463c220d1705cbaed441b1a1e1743a8df9bdf6a30a8d06ab6ed46111adb5186c68785b36a31d9555a87ad46155aa760d5a8dd24d0ec1cb519a7c8e214580a79a915d28a1943d45e3518f06aa445baa21f0f0bcf9f4fc8645dd51d6a8ad54410ba4aded6a8c243c2b3e5f6f7aa8d53bdd941b551f2a89ab7c2e5a74d6f2a8ee54414eef95106c6878dbf2a354ef15346e54752a216f74ca8ccc9ca9de36e8d4a8dab7c2e5a1dad06c682a34c5de0bf70b5b9edfc53a208c5268eaac437ca309e50afb8595c1a7e1df704a78797c2e7e0b1f0f2b8347c2bd2f5610fbcbc94469321e0d435087684104a697d662885cb5f1c1f25184ca8765444021ee704dd87aedb8a2f8e10b968b574ecdddc5184f285b145abadb610b777314613ca16c50b778274d00a20d6d05b685d5c101e08cf0baf879fc1afe177f6828858fc1206b0517828df9bccfddb05186c6826dba0a3f76104dd85a9c2bd20a6d062e601463d1a8a115488bbe442bd2af90f7c8c30bd1221af918400829741b1ab91175c885fa43fd20819063b82f3c3c021e4f0b1b8240d372324d531257ae47f52215f7059f82adc2cbea3910b96b0e453742c160d1c8f264587232f4305018566c2e1608db5ab0826943e32f59104dda1d83eb2309d30b4382e1c138e1ee705ca85d9411ca0c39063787ccc3e7208b30f2196bfb932309e57e70878550ec209bb0efd85a1c170e09c70f9787e24134a1f1905ca85d943eca0c390637877242e723fe1136882f24152208c90b6882ac3f5230a5d0f698240d592209dd0ad18768c2e1e0d5d0fae8774c17a617b75148d66942ca61ddb0bed8ca942e160a8b0f3096bbb5923080104f282975de221f95042a8315414aa0af70f8082d7411ba86e1748887854e2f60c75584885cb53542697cd848c7b4df6c216eb0f758222c1516171b04ad82b6c3d463af10ba17bc463e12eb116d509921c17ee876104dd877ec180e09c704bb82695b62277b705ca76c46134a6fb7380e7ac479222ab119bbd9653c3b421dad3f6e9535dda221eb7188c82bac3dd63fd30b8582a2c2b36c510f688c2795f1c21e15227b9dfdd05421eeb1fe985c2c1516c511861d82b6c881e1ea2dc88c29743dba447f049f7a446135a53bad488fb9842cadc9118b969ab7b12230a8f0fef87f5c17fe15ff0f9f857a50c22e611043b7f8462fb23cfd058385c1c3b92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d30b2e9295c13a5aca98acd82e6c3f36170b05458262daac194a986009ef14b30a0b890bc4b5ec5d1525bdd59b88274bd15316b943246a2a610021f8904f287b4c3e6a1e0d6314bcca42e22476f05818580c6fd2ee290acd8766c173616970b858222c1516094b0ff5856ac2c768b290b0b87e3412ae0d55279d828cc541209651da162ca7ad123d10f994fd4a41b1a0c375d3090094e0de17fd0581bb8a484ba76df04dd82b1c138e1ee74494634a7dc52ef70fa94c2b65dc5285293837b14a41a624696e294ee984cc4985298bfe9097413761dfb05638271c3dce9bc94494c274c5aba16e1045d82aec17764057065d85aec2f760b0705b38241d5c51ee298b5cae6235c530ba7056985b4cfa4e0b950f7987b943e6608732434718a614ba0ad70f07825742eba425d7014b1225e05209bb0b5c9c1bc10222d5d0b70879ec3bf6168705c382b1c138e16670f73830e42ffa1db7045d82aec177640571d74832ec2d7617bb058382d9c120e0ba73e9382e5545e2c4716a387c0a7c05216b977b89617c3b6de029f4e4835bb4053159704278587c3d1a0d1f2abf8597413a6ba613a129c1bc2ffa2d5d212e822ec177609bb065d85eec3dce0b6705d398adb37937bc52cc29a5eb57938cc90ed0bb325c7920a1f062fa8e244691e3c984f2aa7243fbe0c2f0feb82a3c107e15ff05ffa972416f217790fbc87dbc10ee0a1156c487cfb4b9385c90408821db0b931e8d0f9f8223468321f6f74e4c2b65db11a9c98400bc7241302a848f8e4c2975c39209dd51c49975bc3930a5d40e485b752c9181c98b08bc525b592e6c94364a5b2412be09e50f0687e34116e1f7937bd65b27471270d6f364c20041502a3890b2b61b27559209e50fbca2b23b59308010f40a8e242bedaac9dfa482044116d8ac98f869bdecb89e2f430acd82e6c3f36170b05458262c12960bcb0f459855bd993164f0517a8e24f35d8cc9ca648593d69930a2f51c49ad5b2993d84904f287a35e292df497fa48577c116e1fdf0b2f8202c120609e53577a832416f21faf222b82cbb4193e9110b8687e3412bdff499719afd274712f560efa4c27941a621f795da487f7c3fae0a8f0aff82ffc18be1f3f04468d0643ede1f0943246ed2613ca080b6ea4a0d254712093f0b2b857dc167e0d1f48a49c35bc69317fd0becb32843e5d83498aef9f275d222165eeea4eb524f93a6bbb0b2f6b5274712093f0b2b857dc167e0d1f4de885ff41a062f435ab082e6c3c1a0a8b662882f2c4392b96148e0831bbe29317950f2fa8e24107d914984f287de43e1a0b694650605268ede5ddd60308bd0bbc930a5d432485b743dba15cf0f6f87bfdcc9215ff4b24e8e24d0b1e649862987a351712093ec324c597413a60d8d59c4b092417d21717053b8593c3c6e92490f9a9ad5b2493094f0446a8927bb122a68e124e91242f2a08570b7b8293c196e1e8d0f2f82235bb1236e8fa24ebb847b32159b05cdb41243f35a449b23f9a5f42ffad8490f06a2123b093080104c0830bd5093a3896424c7a343c9d8849d8249aeec7d11b0498f46bfe23a093170b05458262c12960bcb0f45951bbff1309e5548882b65e7120ab70afb87cfc3ef22f435ab082e6d72c20a8b05e5887238f1309e50bbca4223f713080104c0bf3c43c9d9b898426bae263c9eab89d1c4bf3c397131f8d06af62e2615b2a988f9c4e8e255b11b3898b1e878f43f460a63545068e263e6ae4b0e1c4c7f2cc4de098b049d8f6a3bb1309e50fbc953bbdb1317c556c4c7ffd73120a8f0feb82ffc2bfe16ff72c4cb8cc13ca1f790446af043f3135bed29936e62753120c950b4aaefc577c1a989840087e2413cab3f177f88242d2d120911068882b5c2bae16170fbc822348ede37e90acd85c2c12960cb131c3b5a263b426eeecb44c2795f1121e0f0edb87de4111ac48920bb85ff43e12166d212e971fc2dc2d1716d38826ec5aba0ad30b6987b9c117615bb05dd832ec3b7617bb0f238591c174e1df929bf85abd9cc20ce54d08712262e5aba615d507e2272112e8890b96a622774c25c24f444c7c242cda425d23db85934137617fd67386422610021f896d8485ec43f620b017d8490e1ce0de17fd1bf4b69c5a2e21d9b056982ddc111617e30595829ac487238befd84c5cb574c24024ed84c279502121f79058a82f94182a0937630487b4c13a6166d212e9c1bc137617fd1bf48348c2e4616a70f73b69c42b361d9b05cd82b4c2da6170b044582a2c2fc61663069d87cec2c76b10904b985bcc146625b5062e6c4263da609d30f9993c7411661e1d127860427f41209d36304859b42c9a425d3837826ec2ffa16a70f73b69c415a616d35338ac5c38c13172d5d309e093f413088d2a77aa8242e5aba6163506a827c4122ae10f458262c3f3637e90b369c1bbc41309e5560485c5443920bcb05458322c173637e964f06b0262cda164d212e9c1bc137617fd1bf4877ec138e16a70f73b69c42b360ad30b6985c2c2cc6084b04a582c6c15361eb15004a99c41729a00984e982b9419ca1f330ee4822cc17922172f7f8c27943ffe08d70507856dc3ef2088d288f82afdf7e2657b5df887b9bf7e3ebf15df8c26ec3d762d5d38df7afc6138e5f2705ca87ffd97c20aaed9f8c7ffc1a62cf7104dd82dec3bf609c70f73995ec1b1a1f7f067f8235c141e09e50f698274c3ffe08112f9382e5410ca17650572833943bde1f330ee4822cc1792d6f10b9685eb490ae17bf1bf48766c1736088b05458592c18560b2b05358326c3e760bcb0b1db6bc44941d6f186009661574c2178905c4910842c524784dd78c7704c449daf185198f6a43fe20b13068e833cc3f9a0c35121c94e743c2a1784d178c29742d5e09af05ee7f3c6100209e5052e87ffc17d217e90ff482064162e1f17063b859dc3f1e0a4f046782b3c3d9e09cf05e785f3c185e090b615885ff4184adf7106bc82de43ef2098f0f47858dc3bd2081128be77dc679329371186a7bdc62cda1f8d7bb873dc63d7639fd38df7ddc6180209d3212e820441376) (ReplayFast.packedGroup 6 0xc0d9ccf48aafdfeb3b15947ac87b24161e1df70536bb9639eb30a114f8c63d6613a6935963ac82ccc13ae0d3f0636ab5638eb3fb597cac8795bf6b3eb5905bf858fd36b30c6d7ef47ad662cda809976f4b22642e7e1da12e27bc56326b383590b1f87cfd15329bd0c1acfe565dab2097f05bfa756614dafde8f6acc29b55ab380994aacaa2643b420c112e2782edb2ab3ede94f8c8768418225c4f0fdb7e566139209d70beb829b5f6321da106089713c3c2df159850887edb62b309e50405a05642d1e083739bda196302b3f6590f6482c3c3bee0c6d772ce7c643b425c4f0508828dbecb396590f2b859b50cb196598636a1964139209d75a2c619670132a09964f46e9663ffe08ff057f8335c141e160f0b6787a7c19be167f522cb51642dfda2598fff878fc2d5a7696fe2cc20443df259853f22ac5a4f2ce5f2705ca631663e6a1e6d5a2cc58453e31d4598fffab9a43cdaa858d22cc279418a6080b51c4bd9a4ca0e1fff582caa16789321da106089713c2b6db05984f287ffc2e5a0bad0bdf88be4940e1def0462878543bca0815434c85845adc21fff6950a34641376ac010b4382e1c108e09c7050b8b4242b6e0aaf6e08826943e320a9540cc85ae43cb215d90b8385aec128ee5990f5185a8c1a8616c33554825e42ca609310f188598d9cc20a84f2ccc29743da608db066d87b6c2e16088b04c58292c2b360c3b059d87d2c82de5d7f0519834741026641d1894606663da61fff0511825bc1872646f5a8c8236c19b60d0b0b858222c12e60c3b059d905bc146586998f699ea1d4a32616f066d828cc11160b3b20b762a6613ca1dc539b76ca67f9320b7f7ef4a8e25bb12c2998bbf8242ca045fc99e44c87cd5471241736ec4ad2650e32090b2191b86a36933085f052f8242dacc21f2d064f712663ffe08ff057f87a7c2cfeae690f9abc2635133b2e9644cff7a53e32173ef84cc7ffc11fe0aff0b3fbec643c7da09984bf82dfdfbd180998fff87a7c173e085f7ef467c662cba09d30fffbec643f460a63069985f5c191e0aff0af482095514187198547afba3f6331fff0f06bac643d1a160ef58cc27943ffe87e97e8c835e43ef2a319223264c661776cee17d9068c66109a1e170f9ba7463fa331fff768c87a342d3d9d198af4b8463da331fff648cba46488c98d198efda8b8417f5b51984e987c65b82217b30f9c694661876163b0b8582a2c11b60b9b17a19ea1bd233084d0f0bbf7a392331fff588c87a3419fdb1198fffa846522331e8d056778466104aba18d08cc20043f12c7e9630c82a0412220d11056b87f5c8ede814906818bd0c2b36170b06c58252d4ac1c6198fffaf065f4331e8d046f6e86719922201057385b9c3dce15e7065d85aec137617bb047d82c1c120e1ebb0ed385fecfe5dbc198fffbb0643d1a1f7ef60cc7ffd18321e8d05076306613ca1fff7ef487a7c2dfe080b69f4827943ffeaea948a482095adc2e0190b62877bdeec2a16904dd877ed580226a8f00cc7ffc155eafe9400ceb0043bf60bfb04dd876ec3b4ecae0d7f4c7ffd4fd2704f61c49fbf4439260ff6450825bb4fd317fd460071fa63ffebbe8c3f4c7ffdb7d2bbe98f468335bb7d31fff55f487a343d3dabe98f468309496fe159558b4ab003a7d30c8d055f64fa63d760d070f838769cd4fd83e9eb7887723fbd3dde90f46858fbbbd3550776f4677a63bd24786f6f4c7a342bd2b9e9110082b9c3dce15e7065d826ec2f7608fb0f5d85fec9f6db9e984128d2652cd199e98fff8a3a419bda9e98426826db93d309e50405bdba3e3d30cf90f376c7a612164786e8f4c7cfd23d32e3304468d0643ede1daf047cba7237dd31e8d72c487cfb3dd309e506bc82de42ef2ed890fb77dba617e63da90b1d82a2c17369ae90eff85ffc2bd2082538bbaaf2335d3d2e92fb7aaba7e5d2088d4574e5b841a7df2e9faa8acba63d1a0d3ee974c597413a68ce90b1e87e8c14c615e9051299e1c16ce0cbb045d8b57551418ce9e474ad3a3e9d30c2547b46d3a711d21f350af49c1bc104ab4695474833e51ed20cb70f06b5984cc49a8e994e89895b91d337e94474c3094e71eb0e98af4ad1a3a1d31fff044b879dc189e0ccf0b678773c105eb4c906298242c184a166d7bb463da63bd2f568fbb4c78342bd2d3a90f7cb7aa3ced34f6f41b469da63df21e16e3b4c300418e20a7137916eda6144a15e92a39a80a3d6d30d0f7f506ada746d20a2559b487b5d0ea1b369b837b59859d520cf9331268da61a2ef969383760da619f26d3efeb4c7b5dbb12fb50eeb4dc55d2cd19d698600b15a43df20c7105389211bead31ef95a346d5a63b620d170afb830dc3bd2c569861287be55151f9698512b59848049d969bef6822eb32d308fb057d832ec13760ae704e39c49b62d317fb2a8e85eec2bce657ad0b4c23ec2df60cbb0edd822ec134e0887322b909bb5cd31fff0f1fb7f85ecd31fff0f1fa8e242dfd9669852eaaf2418a6b46904ee857742baecc690bdb9975c3e6a088d0f84bb1a5dc52425d5d309b4fc13765c2505638271c3dce706f0bfea24a3d8d30b034c449c1bb98d3084d059f82b651a51b46984008279414baf3a969d485e543f2a0855062a829543f2e0af70b278287c15be1f01046eb81a43ef25bbaf034c3634116eafa905c68597cf93a4f6f0f84bbaa4f27dafa984f28257c3e1a7fbb27b7887243cd259850ee587a341712ba610445857c416be0c9b04cd960942dea4e2cf9d4c5e3c3d1afb88e9d4c2795d3520b790fbcb96a4e81afda9ced4836343d1a0ab6ced4c7cd5eb52b5a90b8ba2e242d2df5a98ae7b80a36b530d8d0f1bb1e241a6de5a9842b85bdc2c3e1edf065b9c1759712170d48d47a6a74052e1a9042b85bdc3dbe1e0d4ca88a3a32353dd891993786a79d521717053b8573c3c1a0d8d6f54c78dd44926b56f754c5ae5bc91aea98f86bd1239d53a8a90f06836343d1a16570afb824fc3e12425d04dd877ec158e09c7065385a9c3dce94a90ed08b574b6de08bb05dd85ff4197617bb05b382e9c15a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ff04f4a8964144afc58f782c7ffc1b1a08ff046b8283c159e0cdf0b3fb94e43c7da705840087ffd060a16810fbb85bdc101e0a0f048787c3d660a85f90afb6cc163e6aa38963b082a3c2e5a090b5ab460c163ffeed0506c68583bba0b09e50ee2b0813da0b1fff46828363411fd8d058fffb24141b1a167eea82c3174154e16a7065d826ec117609a70f8387d9c184ae6a0f482c7cd530f1a9058b08bc263920b1fff0f0691dbde40a08c56502a781415fe1e9f066fab9a42f1afdb9055f678163bd2084d0fc6aa8154712f0b90b96b23654c0a085f5a6c698177dd2090b6d02826c5c00ab468ed02fa8142b7e8f68f502c7be56531aa05e06c830fb940b1fff4dc482b3be40b1fff4102a8e25840a0acf04268793b840b0c537efc608170ff29c0505f485c5dd7719c0584e987ffdb00a0b250b9287e3c3c3e091f0f4f8217c14beb4b90ef48242c2e5a4786ec02c7ffd900a0aff046bb4fe3900b90050bca8293c2fbe8bf9041f640168646c004f002c3095ae7239fce002c20053ff20c810540a2fe43fad9ff9c7fc87f7c1216cff98b36bd3a31ff397f97dc4ba0e541b2bee8cbfcc7cd560f2c9390b96ad2e30ff308010fff85a043d021f77050787c3c151e8bf9da5c8242c2e5af4e8e9fcc2b3c11be0cdf5734ad2e43e6a8cb8fefcc7ffddbf208df06c6a1b83dbf3a3894cf4a2ba43ffe95f90f1f858fdf3f195f98fffa61e42c1e167f5cfc617e614dacf58fcfcc7c257ca1b9f98fff82b642c229f1940fcbf1e42e5a1e9f041282eb5e5f217bef0fcc2dfdadf2163ee0fcfbbe503f309d30fff878cc2f3efc79057f7bbe72dc2aef98fffb5be53e320a6d0f4fa5be3adf30a9f5edc65be613ca1fff4f8c85cb414da1e6d05d68235c141e169f0b7f85efc1016f2f98fff82abc15f28019513c834c417f28d19497087c64134a373504dd879ec180e168705c38211c138e8b790bfe8bd0c2fb2159b05cd82c1c2e0e170b0545832ec2d761ddb069d82f2c2c760c4704a38872536f2dc110646827943da609d30fff82afc3e1ac441040a905bc146609730f9982ecc2f660a85055c82bc411e20d50cdbcc27943ffe1def0b62b09e316f309d351dca69e526329d7905ca82b9419ca1f330ee48287412a23922cebcc2004180209e50fff82a5502f21def0b628784c45f27d870eed85f6d11c2170b054582eac18d6089b0f4d85dac13f2fe790ecc82565d5c21e415fb09ec7302f31e597f3cc5764160e1707065d85aec134e1fbb0bd39915c2cba09d3553c825e4184608230f99824f4176617b35ff0669e63ffee07904b76a9e6180209310f18877243c82ce6104a887b546fe1a2798fff9119384f31fff4500877bbf8f30a6d4cf4ba1e5e0f29f18f63cc2794138af8e117a18566c1736179b0b8582a2c2d161e2b0fd58776c2c7617ab4390661e733d2a878f43cc272520f1a8798b08a41e43eaef07985bfaf6e360f30c2f0f9aaa4e320f30a6d4f8c781e62cba09d30fff87c252f72163d0f1e878cc126617cf0eef82bfd397229d16bdcc29b568b197b9c3dc8273c2dbe29d1457461ee75b721f3576dcab2e55772ebb98b27b43a357731fff7d0ca67a42c22bdb97d8c829b4191aa3b98fff82afc3e1afdb9e1c4ae9637b731fff0607a75642cfdedb98fffa44635b7308017adc82605d711f5b9840087e2414ba1ed30fffab2e5797217950fca8215414aa1ef70b278787c2ebe08df0b2f9f2742bd29ab90ed0826d415d616eb0f758ff4c2e16088b054582f0c2b960c3b0b8d82d2c15b60a3310e48e4443d622521065987acdf97208c8cd5ce2ae46262166d05129b4fb157309e506298202d0dc208c50b6282bbd36a2719b56487f2e63f921f4cde5cf43a453a28938ce5cc777c53a2173ed65cc272418aeeed8c65cc5cb568b1f4b98f9aaae2369731fff5b9c87cd53e72f8b90ed8a3d442c1df8b98fffbc2e43eee080f05078243c3e1e4387511c7c2e63ffed0e97f9c823fc15fe1e9f066f859fd5cd1ff39c09c90c8dbe73088d3e9f67ce610021fff04408245c11ae1dd7531c6dce7e5c29738eb9cf65a4cf0d97398fffb1ce4557e0a0ee39cc597413a61fff6874a24e5da72163d0fd18218c3c660933064782bfc2ffe098306128242c18da1f534f8ca9b8416cd9d399684856dbda731fff7370a14e533d2e5390fff859fd36b2177ef29cc7ffd18b2bee90b7f614e618021fff0b2087b242c1e168f549cc31b568b1c939ccf4bf7a312731fff0f1f8797c1a7e163f0efb85cfdcc71c13984ebbbb63027309e5531c8797c1a7e0b1f0b1f8253c2caee6390fbc82adc3bd2e8393837798e7d072dde8d31ce8e241b1a72d704f287de4111a476f6ec48a745a1d28439611c8247c3ebe09df741ca88e62bd2706ee11cfd545587267ef14d9ab284184a0cf977146b0e613a615c9059285c9414be17af048583095d07215e95c1c610e62ec24d8f313f6e0e619f2b7a11cc890973d073172d581c8347d4712166d062f6c0e613cad5d906bc82de42ef21f79068a82c542c2a97d96beca3f64163e093f73ec63f6690aee1d90f9bb9f63afb3a7610f2f65f678ec215f6f3ecf6f6418a60d8d055b834dc3c6eed88edecfcf6490ae094f0b2b87cfda7b29bd0f9ecc2add47120876e9ecc77a490ae0c6f0f9787cfd1bb217c50f8c8269488ae96110ed0a9f442ddd8dd98f4a82654e32e2200eaecf27642bee1e5f058f8253c127e16570f84827942cdad1e90405a6f4393b3a38950ec82b5dc3b20d310446905dbc3b348570edb68766870e63876874a7b642cda0a5f68f467b662cdaf148f76cc30043ffe08410620878443e220891068b82e5c19ae1ed705eb85f5d95b2dad9d56ca8e242cda0836d56cc29b43cadcad984f2acb643ef2db50d96cc7835f9b20d57616cad1643cadc2d98fc6bf5a43c2dfcd9ffaca8e25bb1208370f0b8242c3bd20a2553b494c8b69b309d37c6c82c942e4a0a5f0f9b8242d3bd1f8d9c38c8242c2bd20a257a74aa367acc2536ee46cc295c13ee091f0faf85f7de2920cb7506cc242de9d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb790bbc87de4162a0be50b0a82dbc135e17b764b2877a4167e739706368794c17fdcae58fffab5943efe0aff046b87a7c11be1fff056cb33943c7e17c504f287ffd888a1f794e9c733963e6aa3897b3483095f1ca1fff06bc87be53c8a96a50adb7e39613ca1fff7714825bc16f29e454b5285ff4a1f615b70acd82e6c13d208110b8582a2c3fd60bcb0fff82abd0eca0a950f4a995ed77c209e704dd876ec3e0e1da7665085f630ecb1f890f06bb5941aaae2c50f8c82695258a373505ca822a413760869046485a1c170e5b1d0676830e43e720a915b307b5963ffe49b0d6b2c2795aaca1e1f0eef935ad1a49d56584f2bc5943b2e1dd74692835e416f217790fbc85a5c2c2e390964b2c7cd54712ed88f8b2c279542ca085f469287de4db45a16584f2859b414da15e94b32824fc2e7e9ac506bc82de43ef20c6f0f979524de7b19665d1c485ffd3dd28d24e332c59743ffe083d05c185b7c13fe08ff0536a04e42cda0a6d0eff8240c1a7d926584f2859743ffec0a56c32830f4147a0b8304eb82c3c2dbe09ff047f97dbc3ef2b8650412a1194111add897650611961a7e161160fc6e197fd4a8ae8ec32c27943ffe806506078333c2ebe167f5192835e43ef215e954f48209516498065efd2bfe962c9e1fcf719277e9618021fff45d285904159216c90f7b8583c111e0c8f0af4a1e9568b21df6c3d2c27954712168f04128242d3a4a0d790fbcb1da3174b1fff5d5287dfc19fe0aff066b87a7c11be0cdf5f52856dc13d2b3250f9abd9a4144a08110f7cac5a5334a0a950f4aa65a577c2178905c4826ecc09293e8ccd2c3004a28a7bc52cc2826ec2f120b8905bdb5ec507d20ba90504aebc4db85fea5d592827937d4b09e50fff87de53c8a8ea50581ada931d4b1fff4b52ada97e13216110f1f65a963e6aa389044689064febe0cf976c46ea9613ca0d8d7c52bca943bbe08b70fbca3493e54b09e50b2eab2942c7a09a30f7f87edc3ef29ca50446b7624ba7d9ca58b9f858459131aca584f2a34941af20b790fbc85edc196e1f370af4ac29568b20ab6fc52c279418ae0bd70beb8785c3ef2f0a54c3c8795be14b088d6e926c2963e6a17c551c4a7ba41216fda8e052c200413ca1fff054087844122e17170ecb8215c2eae08d70b6b8775d1a4a0d7905bc87de42d2e161775928595dcd92e9c8f592c7cd59eb1ab258bbc82c0d3c898b258b1fa8e258531b3258fffbc26414221e3ef192c573da1d1a3258fff87d5c181e167f05bfa3493ba4bfd697112674962bd2166d4eb4a1914146d8d2584e9bd8941ada0b6d0bab8203c119e175f0faf879fc1afe9e4570fca8e242efe090b0612878342bd2166d062e82a9c2d4e0cbb04dd822ec134e1f070fb390975cd42f1e9120c826dbec4b0801631282604149ef4b96bdc8793b8c4b0a5d7112827743f3e0bdf491282cfd47120bff0485857a42cda0a256eb4648963e6ad7b8f112c2005b04a0a810ecb8215c15ae9e455612b5ee42cadac25d1c48dfa43fae159b048585c2c184a094b31c387835e9d215e945948585bb04b0a5d601285b743b3e15e9342ca8e242bfe090b0b368289492eee9a8e012c274d378a0b250b9287ddc3c3e091f0af4adf14163e0a6d404c6df1747120a5f04128242c2cdab1e90f9b822346832b8390bd766f17f58a1f357b6287c25238a9e4551c48dfa42b360b9b0fcd820942e160a8b04c58252c17961e8b42e2820fc1216166d7a74857a4196ed3a904468d064a4ad85c5c8f48242c3c1acff90af4859b52cd20cf9057c9d7bc2cda3b994b34647162f2a9d450af48240c3fbe08250485859b5e9d296694d50822dcf93a8368fb62c5bddb5920a8f048583094870e15e93696a59a3f58b9ac50b7bb5ee42bed9ac5ccf4af5142ffa98790b2fb77a42e5a1f09666264b163e32fe10f162c5b1c138e15c7065d826ec3b7608bb04d387c1c73fa75a2e662c279589c2166d0af487cfcf6f6080b0681820942b360b9b0b8582a2c12961e6b05b582f2c1b1af3d910e4b3d143b2a2201057387b9c13ce0cbb04dd876ec160e1da72df6b8d239e8be7450b5c87835595234996628b9b03ce8b09e504e9831bc5932f9895ab0826ec3bf61ee7763ca684410ca17650572833942dde1f330ee485b1411660bc913816f5173c8a98790b2f6751613ca165f54a287f7c1016e9856e8285b14118a0aef0af4a6d44b7760d310446ab24419f287b90fd76a51618a6090b0b36b4515e9d208b6e8a2c34c4111afe450af482895ced29668ff22c2d84151aa2b104af679163ffe898564c2be9143b6209170b3b8583c161e0a377482877dd0c8b088d75b47e9163ffeea450567bd2e59091ea458fffb49142dae090f047faaba4176dd2458fffa111415fe08d7050787a7c19be167f5622ab9a43e6aa904d622eb9a43e6a1e6d04f287ffc2dfee985046285715888b1611577c61117208a1757040787d7c16fe09b7582285cb502721f3570fc6c117fbd2088d7828641163f12e78505a487ddc2dee1f0f061babe14151e1e8d6d646be1618a6090b21c38aafc3e6a088d0af4a8da3cf0ba58546c2a66143e6aa3895f748242d570adf390fdb6ae17a70a1f3704469f9bc151a1f1ee9c2e0e14196e15e905128783551b1838584468d0659b0a172f0437823e4144ab0e8e6c2c57a556d18d85a3b78585c3e1a088d04ab82e342cada5858b96ae6143bae0a6d409c6e617330a1f35785c6661730f28938f4c2c27941016c204e4c2c34c56309898584e487c5d8271b1858600827943ffea70505f98202c7b52163b054582e6d750a16410b3b8583c161e0c8f0b47877a50d0a172d06369215d127186858f7c830958ed1ba85f78287cd5f9e248570b96b42143bd2e2855e4282a3c3faebee8f142c274c166617330b6b8243dedd1bc85e6428765c10ae17570eebb15a3990b09d37242a121412660d330f87bdba3c90b16f7048f87d7d35d18485ec4287ddc101eb568ec42c274d110a9ae906b682db5aa09888584e982c942e4ab1e8e842c7ffc11fe0aff0f4f8337c2cfe) (ReplayFast.packedGroup 3 0x80104f287ffd282a098105f487c5c2cee178f05678273c2f9ef4b9469287de45a121636ca0ac20043f1209e50fffbbf943d021db10ba48345c14ee1f770b7b8203c141e090f0f87a34941af20b790bbc87de41aee0c3764b2821342bedefe58fffb2f942c4a0b97047b8213c143e161f054f85a7c2b3e179f49128347d47120c5f0485859b576d1cbe5c93285cb5a7ca17177fd274f963ffec3e5062bb6b6419adc3e58fffb37943dee160f0536877dd4712166d0b477379613ca1fff4cf285d7c2cfe097f519287de4136e084d0b1fa8e242cda177eccf2c7ffd13ca0cdf0536a7b6313cb09e5052e87b4c3ffec665657282774134615a30ed185e8c3f3e1f5d067fa34941af2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 153, 155, 169, 181, 193, 207, 209] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 209).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h85, h90, h113, h153, h155, h169, h181, h193, h207, h209]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b76 b77 b84 b90 b96 b103 b104

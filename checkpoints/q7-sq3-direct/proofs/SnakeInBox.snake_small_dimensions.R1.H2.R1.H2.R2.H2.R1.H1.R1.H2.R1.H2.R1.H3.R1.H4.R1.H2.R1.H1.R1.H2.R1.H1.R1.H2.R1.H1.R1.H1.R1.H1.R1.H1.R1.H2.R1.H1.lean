import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 31338833174537)) (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 57728185999369)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 47833655336967) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259986953)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59929625468997)))))) (.fork (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134704738771093)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116066455) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582734) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129722695761)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 141303956300009)) (.fork (leaf 141303956283625) (.fork (leaf 136905641238713) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4407695) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4522391) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 37716295688)))) (.fork (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061)))) (.fork (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669)))))) (.fork (.fork (.fork (.fork (leaf 5309055) (leaf 5374599)) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 44834103871)))) (.fork (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 45639508545))) (.fork (leaf 5571231) (.fork (leaf 5653161) (leaf 5735091))))) (.fork (.fork (.fork (leaf 5817021) (leaf 48458424905)) (.fork (leaf 5997267) (.fork (leaf 6079197) (leaf 6161127)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2aad1ffedb1b429c83aa80edc0791079301f241f3407d02e6da14240a140a16050b82aecb9e689062e8b143cd16fd503a091c8aab432ca3ffda75e5b1b453d03c980f9407d12e6da14240a140a16050b83d991eac87a145a3816901f2e8458044b822f91bbe86f04378a372c1b9c06e8039916d851c3c070a086bc9ac824722aad0aac865947ffb4ebcb6368a7a053f01d581dbe0f2603e501f44b9b68509028502858142e0f6647ab21e850f048a6ea1af0aab42ab36c6db964852c02b31734912ce05380f0505566d8db733814de1e860aac8fff6d8da14e00a6c281443c121ee9b9368b4702d203e5d170c53af2d8da1d581dbe0791079301f240f9407d003e88c13c936649b407ab311107b356d4c0b00045a2e4a16c6db936078245c516c6d0a720eaa03ab01db81dbe0791079301f240f940f9a03e801f447f6c8c17a8d15b1b429c83aa80edc079107cd01f42a0f43ffdb6368b4702d202d281f2edb6703d0a10051556855669d796c6d0eac0edf079301f280fa25c16460b971bd0a600a5b052f01e090f8287ba4830a25bc171429fe446f839a97b900dd7024623758fe857095120c0b8602df010051236848e42ab34ebcb6368539075501d580edc0edf03c883c980f9207ca07cd01f400fa209372dc0927ad19ee1061582781a181a4e06a10353036f80e648e6647352372c1b9c0dd70390037a80e0c071806eb015d092880b0f457d95ab510568480048f01124acea5c37428726d2824722aad0cb2db1b429c829ec0a7c0eaa03b701e441e4c07c907cd01f401eccc9c203e0b2b7a4eec1559b636878244b782e1c0ae853af2d8da1d581dbe0f2603e501f4420c2914a7aef05566d8db6ee9159e0568050f814381eac8f666de901e09b7e48aab45dfb4ebcb6368756076f83c980f9407d1052d829780f8287ba45c513d447b900caf4657219280c82048c649d817c511f4fd1e170e53af2d8da1d581dbe0f2603e501f449890c83f4390239191b9606ea06e501be4091884016d8da1d581dbe0791079301f240f9407d00238811c00f74882b6222023e83e0c2aada75e5b1b429c83aa80eac076e076f81e441e4c07c903e503e680fa007d10298016f8b7020b8627a8832bd0c8407ba67d1d54f8555b6dd90a6005be024721559177e865969d796c6d0a720a7b053f03aa80eac076e076f81e441e4c07c903e503e680fa007d10cd222e189ea2304f03902372c1b94071103991532d0ad20caf4657219080c804fa303dd217c593d6864a0304833dc0f82c33006838349c1a5c06a1035201ad01b7c0f6663c6cb7487ffb6c6d0a720eaa03b701e440f920f9a03e801840b1196b1a0aacdb1b43c1225bca75e5b1b43ab03b7c1e4c07ca03e882e28609e54cb591dcc48ad8da1d581e4c07ca03e801f46ace41005091c86596d8da29ec14fc0756076f83c980f940dca0388820ad13569e8615568fff69d796c6d0a720eaa03ab01db81dbe0791079301f281f3407d003e8812c409640967025a01564156e0aba0b5b34dd90f04869246932349d168e05a4033c019e819ee0f9745c5034e81a8c06d403428352c0d9830fe182783d5993680f666d9101e85185c9942177cdb1b475501e440f9207d00b43574d8200a2aad177edad94415012e00978097a04bd812f81d2c074c076501d980f240794079781e600f380f3a040d810400bd40bda2c57958c5096209670b5b23be90d248d274695219e019ee0cfb036a01b300dc01b4b29d796ba9168e0bb724d809750a22c078a4b4345c982ab36b800f1485102d722305ed7145ac892c3236e4ba805a982ff05564b431344092c21b8d078ba287e46841005091cda624413010e410f4087b021f021f8093c0e8f074b83aac0eb00eba03b081d88103c58afb58b1a4cac8105566d5d94dd8a83c0749429c16af1182e53af94d10b8a90af0aab42ab23ffda75e0b4702d203ad9b4e0074944b396aa920c2873246e58377c08bc8acf117d0aab6d5303a6d0a616a360aac8bbf69d78144014de08be46efa1bc10de2902046e5837380dd00e4f039901c980e1409d66d48017c515f40c0f0b410bbf4575017e42cb41559a75e0e9b6a7d22b2c0acc0abf0563014d80a6808bf43a923a9d1bbe86f04378a372c1b9c06e8038281c440e640704070f01c889394477203a83111074f41559177ed3af04b782e2808bc8ddf4378ac27d1b9606e8057d01cc80e44505a1ffeda56475783b981e4e07c807d503eac0fb258af294f2169ab9e42ef90cb0da2e45e502f2c0c680c6b031b01978197c0ebf03bc83bd80fc25a32022d02aadb4868967aee55a412c568fba87ffa169054688c1707ffa7974a8ee07a6430801559a75e506d6796216f015969fe215568fff450b951dc3d342aad1ffed9202d142285cb15162be15568fff6cb2a2d1c0b480b4a05a581698b4205a142cb41686db4301e1a1556da174763a259ed08c2aadb4228967b3110e8e03ae162ac3ad41932d0743b2c1e5d63ee0802848e6ccc211881196046604670233c12760ede03b903bdc1d8e87746cff226faa04c2aad1d9e85302ceca693108620cef433ca33d919f48678033d033dc19f606820695835181acc0685034c0349c0d420dbe06cd85a18170c05566a9d214d80a680ed7476d31e348e58c70844532c1f65ba42e1860fa091b69d7815d09f4649eb6cce903ec19ee0d27035081a900d6406b4036301b201b4c0dab06df15ab5123c5675027322739099c56682be7025f81db487696cd8241850e648e6646e5837380e58071805af2327c52b42efda75e48f413f322be8b34205f143992399d1b9606e8039e03a180e82407992c727a45243a1cb90dd439ba0aac8536029a03b5dacba3b6ab32059936c55a1f500fc566461f7607d22a3bd98e83e6162ac7cb5662d1dd659870f0d53af2836a16f8b1561e121556d4772cba23d291f6e853005c301559a75e553a5827815980a6c281664da126cc1ef68f6b622207ae82ab34ebcafa0506d6ab7216f00a580acb0563014d80a684fe89fe90b8b03bb162ac7db54ee40b0059312caca3adc1dd40fa7084d21e15a8ee06c869bc07a4848db65510928074842df53f3832616494b29e877007c7d9268555b65151db607816a3b81e8170c88530033c03598f0454fcdb282877a2a0f0788ac9fa16f876341559a75e541e03c314a81aadcca6a2be8014b015960536029a03bfda0221e0208008bbe69d782058097204ba03a501d901d96079003cb53b0aa0f0f06823103a381dbc07762a0f0ec78200a1239120c58f744658119812760e8e076583b780eec0ef72c5781559a75e096f2c80a2d1c0a700b8a0244a37b90df286fa46e581ba81bae0732073f839181cfcf91e0aacd3760326014e0171454a2ad130fff42d201698b15a3caa0aac865947ffa19300a7058cc433201d800ef40f3707cf81f600fc058af022d025bcb1c885a42c568fbba9bb1461d0b7858cf63e6a305c2d0ca7e5439e239f91b960dd706e5037d80df4265e144c83dfd1f1ca1fa27f8397487a7230b8a13a9f96091c8556432ca3ffda75e096f2ab722e2c171e05c802e501d701e5c07cc033083318b15e557044df162c5168e05a407dba2e28609e49b4187f54eaa9bb02e2ab44c2aad157756ce0b300b4f058d962350a59629ea8ee1e921556864c2c51214c0b0db55baaeb08aab452d82978b0b0855645dfa196512de556e45c5018e00c74164347c7223e8937cc9b942b00372c1c5e14aaaf1b622a19ec96b794070556432615f200b0057ec2c3e215a40acc177b6be8237d91b96073c05c3584785df361e117960634b0d1055645df34ebcb0e285e603ec129aac33561bd0f2d530ab0c2586842ab23d390a200c2e249219a482ab351dcaadc8acb29d793d510b7941b60aac89be2c21a2b2c143e050e2bfb96114b0ae0788aadd585543bd556e85c302efd0cb2d56e4637818e00f608f6f6ba3015d060ec0b16460b9553eab542efd613219661236d8400cb1091b432c360ed0b8c0b8e077501e150b7d2a86177e86596bfa95fdcaadc8c6f031c018e40c74077a03c422e18b0588c1728c186568200a15590ae8307624f5a33dc1a0e0d27069701a840d4806b4036301b201b7c580c03d8355b01efeb2290865b460c92480b0f4378232ad15f60dce0565020ad1c5608e7147704014555a2778645210cb649202c3d0de08afb2b56a373810568e5a020b0884516b4844602340239c172c1aab1eff078142df4ffdabf8a3e7c0f02d7d69ffb57ed43bd11e09182ef32a170d5d020800891b42ab34ebc08100409021d021d810ee0494049503afc0ec05477074d35f40afaa556e4563014d80a68501e42de574082ab2287c0a1c074e663b8e9f82ab2159aab742aadaad80a862ab50157913b55a1e0aac890604b7814e0af848634aadd577705dfa1965af1c0b8a2ab7231bc0c70077a079b83e7c0fb03d712ba315ec1182e0c2e2bd60f4e8200b5dbd0b148aeb3dd1055669d795e711bbe86f146e581ba01bec06f8073d8a2644cbc0cab47c723dfd0ad11f7a93664c2424da01ec119568f6f439e239f993620dcb06eb83e391bec06fa513307e0aadd0aab42ab212c812cc09672bc2a1f80aee01e16af048f9f2bb8878185c315dcc0c98577a03be01d20a540d767aec90556429c15dd90ec155ba0ae85764460bd76f831a03c3d0aac864caec1055645dfa19650a70556e458b231bc0c715d1a12368ec60783386582ab35d7d0ef40ec6429c556e848da12590d248678069d15d583c5852a06958556e820022ef9137c5750425c812e84e543ffda6ec8b4bae994c289477574045dfa196518de0638031cc13b82ab23919924886ea02b401cf8655c1559a75e4f174565cf548200a2aad0aac8bbf47ffa2b5815b6056e056f02b7c1d5e0771079381f201f5407d903ed01038082205e902f615bf112ce0559055b82ae8157616b64783b4a790d248d27434a22d1c0b480bb605db819e019ee067c07d3326c01a740d46035501b501b5e06e1067b01aa00d9806a205c502c3d61dcc9244288014381e8c87b44b43129b0973ac8229b8b055647ffb4ebcab66525b45a38169016940b4b07d335b501e0e896f0326014e017140b0f587723919924886ea0288014380df20f4643da21231adb256dd460b94ebe09ad26c41f0c88f72aa7b1478555a296c14bc0f86447bb1478555a1559120c56ce429815b2c7a3415590c9856c846170144092481622a75e0f466b61a305c170d04d6170c05be24f5a33dc1a4e06c806d595a3cad1c56ad449f95ad5ad34d68d1c9f56b046e58379c1c96072cad2707000727839feb54c246d092c85d2023b4043824723ffda75e093e445782cfd0b4084ae06239259d0c628c7e061b02d69ad162caa091c8b9605cf01771127c8b9f04578b3f8595a2d6916b68896a6ef177b46fb2372c0e408cf61cb686e81c9d0556429c553a848da2ef90cb08fff607d959c8153e867202e8818c50bb88c3a0250892c0179c84f444d30130106cc34e90cf00cef945f0bbe432c23ffdacba04d22498a2f390cb40c370314321f85df219611ffed65d2498a267809a4065a031402f390bec18c608008aab63550c11d1a748d3b434f234f90cf0067a067b819f019de0d3f06ab836ec1a8e06b4034811e348e58cb58047581579090a88d6028a0205d09a2148a08008b7f24f5b2830943049c9067b81221121e84e644e7236f8106c084f24fb88178200a2efd105404b8025e025e812f60e9603a603b280ecc079203ca01e601e7455ca03c5357d00c980fff69d791771182e168646cb21b311b348678067b819f01a8c06aa06b301a841b7c06a92b04a16901e568b8684a10aab42ab34ebca23ad41e02de03be912de55fe452f078983c742aad0aacd3af04b79213d0b5205740f1306b09a9621e3a0aac852c056581598157e0ac607ffb57ad0b4d57a20aac85382a0b0efa87ffa2d1c0b480b4a0795a1559ab9a0f176aec917710a6c05340b4321e399fe03c7e0aac8fff4308157441df48a67078fb26c6137c2dfc9308497124bd4a0d8247316ed125d17867782048e42ab23ffd0a2004e8438421c291b9606e806fb01bc42ef655b645a38169008c08f2b44578fcac49f416a4a83c51161df504014555a2efd1ffe8509028502858142e55a5425e025e812f6074c03b350fb8200a12390aacd59b420a012701dee0ecf453782e1aa5155665a8ee1e82a7e80401424721559ab068826021c821e810f60e8f03b103a6d0ea08e9e5de09226512de074969d795079185c0b4766bb055669d781930aaf68a6f140c03ced1e8cf072177ed57645ef83d39aadf4fee08028bbf6ab8a2b6c0add43aeaadcd4771e9505bca21553af02c052a4aaa78276a5ab4246d15568fff64f5a33dc1a4e06a4035a036ac1b7c0dc6257d931151536054e261a212591734061e066d2c87d9716c94746cb213040cf00daf18f50aab47ffa1500897cca4b02a7130d10c3c4b8b436a236a91b568678033d033dc19de0d3f06a70351c1aac069e94d90401424722aad1ffe85802a6295324a98c8b4702d202d280b4c54f942310232c08cc08cf049d83a381d960ede0767a285ca9f48aab69d78305c20c2873246e5837b80e581dc4448b814c012368aab432c215d016b68b5e53f0ac1f4172c0c7624f5b293d19ee05d102e90341c1a4e0d2e035901ad01b7c0dc60330212590a88484d02af32dd08e582a7ea75f303a091c8556432cb4ebc9eee8b8f02e4017280cc20cc607dbac13ca9c88a1f02870de05a75e0c2606151294d0b0b29660802d3af1bc0a3098185410614399239991cd48dcb06e70375c1c96072806eb1533d112e04492529a20ad0b0af5b6a75e08be4595a115a49ac100548fea122a75e0b8b03bb4ac8aa6154c0a9d781dc80fa93dde0e940790a0c954ac024722aad0cb28fff69d793ddd171e075c077581f3009340f4a6a0f0285ea57c150008d1510a0f0cbe41460bb781824734ebc08c4093b074703b2c1dbc07762a0f07c78ee241239137c549e449d5409aa3ba14e41d54076e03c881f241f3454952a0f547682ab23ffda75e0b4702d203e5d185c05101328128990f04a7bb247c92418923c05be138a01f0594c80f6643dd345051acc86b4433c033dc1a3e1ea842350235a7b754ebe53542aad0aac8fff43ab03b7c0f9407d103c1214e0a80a85bc2a342305ca8cefec61637518a0a12050a050b0285ca8081e864ca08aab47ffa285ca87e8aab42ab34ebc7f6285a904b78c3f87b901686448d23d591b2c86cc46cd211a09aac4d170543019e019ee067c06b301a841b7c06a92a21011c43dd42aad14bc478da83f091b4555a1559a75e3fb142d4825bc61fc3dc80b43224691eac8d9646cd211a09a2e4d10033c019f0092c8d6603549509908e20a5e0f750aab4238817480f749d2942a1124000a24fef615568fff448315049142e5416479301f26a05d37c115ac079402df53c7a9d781600a81c87c9a6cd540a4793016faa02c16fa8acc16faa03c1239a75ef236a7e6d10aa23b510aa2b3048e432cb4ebc14f40a7e079301f281eacd0d71ecd055645dfa19650c7007620537830b8ed841d2a83254fa108720e8e075781d700ec053af29f5129a874d426f8a75f41c60800891b4555a3ffda78489be050b94a78a78e53ce4463823281d8c8530245321a391a3e8678067b836181b2c06d106dd81b201b56168680fd53af2512019300e920788076381e1a836d4ebc0eb0077203ea01f62839d4428a53c53bd474daef068bed42b1185c50a829d7bbc28555a259c15760748078381df00f020785077d53768797537985dfa19650bdc0bde0665819981d7c0eef03bc01f580fbc0fc6024722aad0aac8fff69bd214240a140a16050b81ed91ebc8f4b4537830b83a80538a438421c250e148dcb06e701ba00e220e1e0378d37d8200a12392da209d644d5870e410568dca43732372c1b9c070e038914dec2141269a0894c37a1637015e1e6f414a19eee4220c8411d2155684b102590259812ce0559055b94d910eb0077203e481f500fac07d8078334d9494d41e8a137d4bae091c8556432cb4b9d137c53452993229ec14fc076e0b5b21a491a4e8d2a6688019e019ee0cfb07ab21b500d9806e0050f85a18371a1cae64b083e5d188e0f66422c310b8247215590cb28fff45c7817281dd616b643492349d1a54cd10033c033dc19f607ae436a01b300dc00a1f0b4306e3418cec96107dba30d81ed68b4f044b82cb944649b96a636876203bd03bdc0f1096b64693a33dc0d981686241852f08200a12390aac8fff697785ad90d248d274695334400cf00cf7067d81b500d9806e00b4306e3490601cae4633b2584188e0c361c1c94bcd10f4087b021f01d411d6c8e9e450d04dc51bbe86f046e5837380e220e1e375b48bf297802e19871c1711cb8411881d1e0eef0763215590c98053802c04f4fa97121db81dd60eef1de18ece82ab25ad90d248d264693a34a90cf0067a067b833ec0da806e4036601b80a5888756076f81f380fa207a143c1229b80a2052c9460ba6508dc685ac81f2e8f56590d49b3a960a3ef894d43d2a0b0052a04200a12390aac864c029c14ac0a55c88cb023301de01d9e84894617014401714a2c21e9c8c2e4c3f52ac475f5176a951b20c191da0c1705c514a911e96c9090fb93bc39eef383905c3129a9cb843c3877863bee08028aab42ab22efd15ac0adb02b702b7815be075903b883b980f940fab07d701f68081c041102f4817b0a4b684b104b382adc157416b64783a1a491a4e8d2a433c033dc19f606aa036a01b300dc0526207a3229b84bca0c2e243ca9a490e408e464723a372c0dd40dd7073f81be40e7c0e1708bb82469195e966b4234031d93bec3ffd9a201686063332584371a0c47916351da42de14839137c05be0783a2c6ca454ceef07d322d38a4828c170b432759c161c8d964cbf81c810cf00dcb0687036381c9e08b7444da6de824723ffd90ea8cef4d6882c3d0cf007ac439021c850da80dcb06e7031991bec0e4f06ff0311c3cde0b3e42d02affc12be24fa1556855642d4816f81e0e853804b78c3b9161ec908668b83919182e1686437506b09728c8d9a4f1301cf808d00568033e03ddd195e86a902a0025fe853415591e8cd1db4483029b8091c8556432cb21e5185c07204390a1c891c8c8e475349a372c1b9c06e803750375c144e0df6038281c441cfe0704071d81be40e7c0e170f37845dc0918c87b0657232bd127c8c7e047b8256c12b40ccf4b41a19d013368a1e04eb215a909bc89ef141f05be1e0f064c02ab345d5137c0a6f061701559a3a03d370288519d8200a1559177e8c1728c622b6c0adc0fab07d701f68081c041102f4817b00a200b860247216250e4087214391239191c8e8dcb06e701ba00dd40dd706fb01c141cfe0704037881cf81c2e177b08bb859ad13ac8caf531a216a450a0046044cda22b812b4095e051b031fc4ab2137a0aacd0ad52f2825bc0b1287204391239191b9606e80375037d80de206f90246224690b524142091c865968c422e3dbc0c2c6e4d1c2efd0cb28c6f031c50a5839e239ed1b9606e806e5037da48541005091c8826024f03af80ec4285894d10b8a91cb51726746016028b7c16007a6e5169074d83d381e8c0f4b076783d2a836c12395810d06f28b1212600e928b8a7e1d516068380f0782473456d125e0ec745c53e58a83801e1a3e6c12390eac0edf03e501f380fa2049928a281e859448078245c50f9912d0cb0fe036623d5919ee19612688414282ab229bc185c0b86a2710aab648309eec91f2491e07b321f051eacbfb90f750aab42ab29ef10e408e464723b24181b9606ea06eb83d991b940732039f0385ca24007ba428809eec500e07c147ab22a5c7f86fede0aac86420b6a491e83a601d981e4c079803cd14451170cf4ce185c0b8a82ff055643c5328901df4896f032611771182e0b8a274645c28200a2aad177e8fff428481428142c0a172879a12f012f4097b03a601d981e4c0798078d21e291e2ed0f402ab229bc274522802ab41005177ed0e5456d815b80eb20ee603e503eac1e8c87ac4617016a4509c1622091c8556432cb42f0a1988a7a053f03b7c0f9c07d103d0a3d591ecc8a6f0200a30b83aeab65f0f17222ac0e108dcb06e5020ad098c4652a15885564537830b8a17a50c543bc3bc2a53523d790f6c9d400bbd816a426f0c94278af0fbe94bd040142472155910f4087b075f01d881d368750474f322650acc0c2e0eda816a445f43c3a53543d381e960ecf07a5507287df09dee52f431da47f415590a70509207a722e28185c0656557601cf11cfc8dcb06eb837281bec06fa048d2123108029f44091d507447ffb41c117140c170b432271c18360c1f032b2abb01b2c86cc439e239f90cf00cf706e58375c1b1c0d2706e5037d80df44832250d0a26472ec8f7f67f80f8ea0a43303a535016000c9941b6170d21c29de21ad275d3055667bba14b0159605660563014d80a700534a03d04004555a2ef91ffe8816025c012e409740e9703b203b2c0f220f27079701e641e6e5052450bd044a822b41280f12864c161b215590a700b7a9e2f09be02df01df150340c2e51635043253507898555a3ffd137c0a17281b22d1c0b480b4b0795215590c984f4f4565d00c8555b40a00ef8d02d42960296c14bc0f1e5d9e8f1b87ffb38d10c201b4b0308cf778555a3ffd80f80530271a2305c0c20055667a7a2b2d43c42aad1ffed00b03c283bed1dfe9e2803c021e041d8c0f0603a40285c08b447824b4333fc0642c1dfa170d3d5212368aab432c23ffd9ffa4fe642e302e381d6e0eea07d383efc0f488a1795430aab47ffa1d501db60f8f07cf01e81142e4c4e3c110fff45a3816909ea83d1e1b2c86cc433c033dc1a8c0d660350836fa3c6d1d85182e9fe215568fff67e8a3ab80ee00faf03d123dd9142e0fff45c313f5d168e05a427aa07d28555b267860b40f5742a0025fe6dfc116815568fff67c22285c9f1a4fc127d3a2e181ffeb946460b816a49ea8075a42d23c5582002246d1ffe88c7046512299170c068e468f2347d0cf0067a067b836181b2c06d106dd835580d900dab0b43134e080fc876842d2121b4773c3ffd944885a423b0a3ffd1836168646cb2365d1b348d9b433c019e80cf80cfb034701ae01b0e06c2067d127a815ee05aa0d260ff18922e12221d7e0b8607ffae5190b524f54060b83ee90b48a8d21d340ece03d313de0170c4f7c1e89a305dca343ffd0b4827f85e5c8f479e0e482fa56413d3c0f440789074d03b380f4007a605c34f6482002246d15568cef0349034bc102e84964477011422c542aad9ec289679ebd4f5827aeac38a417d364877dd36481df685be1e89a305e533c3ffd168e05a4279e8f47a4920c8a450e6c1220e78bdc60e7d0aab45df219611ffe8a17278ba2f2817960c6b031b032f81d7e0779279622d1c0b480fba45c30c13c0802855642ba13039604e106152eaa5dec0e648e6a45638372c1bae06fe03900375a565c2e189e342a34460b8a2ec9b240f0f603983ee936988d8e4364219e019ee0cef068f816f85103288e1556896726c90f0f8555b32b09cc64e862780a259c9e1ecd930f030b862786336483a453c251eaeb0fe1e0d4f04678285ad9722b20c290c03b1a61c6b970587f0768a74693a5c9dfacef90ed14efb677c874ea77c23d5d170cc38a9be0048e6753a8834170c4d912776877ea518b28e8b43476487a5f20720802891b42ab219611ffe85b027542305c184c106158f121cc91cce8e6a4d1e2372c0dd00dd70677a19e519ec8cfa5e97815d00e400e4b074301d041bac0678033d033dc19f60784519eb258d0da806e10358836f81b360b4e057d8337818cc8c6764b0820ad0cc08c47061b03bf908980cd7066b073783f068aa70597a16591774a2fb45cf016781676095704bf08721147e2a7e91e93a2e0aacce9903bf31f35143e168646cb21b310cf00cf706c70349c1b7c483360b50b8a26c847cd83aa03b6c1f1e07aa4f04235990cf0386403c0a2e1d87f5331c555d0520b4353a1c63c49a3c5e97c8fa8ec948fa820022aad177c84b9025d01d280ec807900403810181e2cce6c273a214c014bc077c478da2e2a699d39bd9c6a8c1702ab2287de5c412390ef88b8a9b230aab44b3812d0157416b64349219e00d000d3a3c0104004555a2ef913bc4e33425c812e812ec097703a501d900f2005e22726a259809680ab70b5b21a490cf0068206a326118555b38e80ef88b8a269983c6d14bc054007ffaa30d182e09ca487fa34ed0c3c067a06ab01b600c787d8e1556853005c31299d182e05be160009ca8555b33249b2c89672714a1d501db60f8f0f0425a41c3242e180800ce0e4205065849a2e4d386533a41850e64873446e581ba81c0e0e2a039601cf00e280e5703210b67d9b9c0b5602df01779172c057416b50400448da2aad0aac8fff66f8a102408740876043b810f09aac4c77250e83a7d0a1c3946460b841850e648e6746e581ba01bbe06fc0bbd926d00eb4bfbb918d4def20d3bd37a6e203dd994ce906143992399d0e688dcb037401ba81c0e0e2a039601cf00e820714072b819650c842d9f66e702d580b7c057405ad22d79172c05ce02340333d3d568648047787c28200a15593c788c9605470289814748a3b441f908a863d484d8555a150012fe49a202df02aad0cb08fff5afb336b91b1c86c94365219e00cf80cfb06dd81b581ad60c6742af218798f242aad0cb08fff56000d7d90bbc8bbb44e5292b06bea8671033c019811a8c0d6606c501b501b7e855e4633a19f013fe24b003511687a6871363d1e0c8b8a02472a721461c305d461d34409a2e4d5626c423b194bc64d339a714d7f05c31360d0e90cd330ea316b6265b86b449a72c0ea1556854004bf935682d6c0b8607ffb34ed9aa80c17060f85a191b2c8d974366236690cf0067a067b819f01acc0daf0350836f80d52478d028907d8d18ec2f2302ab21961195e85681e9e278290cd418f20800891b421d021dc27a435199a2a351e0aaccd2a269da305c2d0c8d964366236690cf00cf7033e035181acc06a106df01aa48f1a05121fdea7d8d08d00c760f11824690ad299b635a22fc84d1e490882002246d155688c602324872936a2ae7420c287324733a372c0dd00dee037e26d682002246d155684b1055b85ad9118c04641fde83b594d4aab9d0830a1cc91cce8dcb0374037b80df932be0d548d56433c019e81b2c0dbb06d5195a8693ae450b594100112368aab432c23ffd0a740a76053b814f00ea80edb07c7812400f028b8a2670212c409682b9b0b0ca1ee517f4097f267625a191b2c86780341035180d5409ea427a2fef5187c44ca177c8fff487fa30e80b523dc805e7224691b2c8468033c01aa9fdec15591ffe9e0846b32359d1ad48678033d019f01b2c0d47036b05a186606c88206332412c947a118842d48c13c12de484b26ed0aab455d014c014b60a5e2659132d8997a4cb943e021e05767a1ee64bc8074847532ae9c3a8c11688f9a8c1794d10ec6476b21db14bc6ae9e1e0c8f765d9e87c2876323b594bc7286a0800891b4555a15591ffe8b4702d202d280b4c4c4f42040102408740876043b812500eb4cc0e460b841850e648e6747352a1cd1b9606e806eb82b3c143e050e06f701bf01bac074e474fb320d0a600a5e12f201d2194341d461556cc7744b382adc4bc80748650d0a2640ea28ea644bf826789c9c2aad0cb08fff6635236591b2e86cc433c019e819ee0d4606a5836fa53342aad0cb08fff4b4313169155c054e262e2187818740660506221b792549288209ec90fc97170bbe64f082f39943a8d4646a3a19e00cf40dbb06b3836aa5d4d3032607435990d688678067b836582d0d27ae162c858a4575493b8555a2ef90abc936f46b32359d0d688d6a4268019e00cf40cf7033e036581a8e069e036b4a3b832c219811b768dbe433c033dc1a740d46036a01b3090444c2197170fff4625813409080281e0aac856802b490cb8555a1961155e0a9b02a70198141888dbb436f213400cf0067a069d01a141a9609ca4273213c47ea32882170c48f4334904004555a1559177c8c170615041850e648e664733a1cd11cd48dcb06e701ba00dd40dd706ef837b80dfc0e07071501c800e780e8b037e01d040e280dd608bb92f41097204ba04bb01e401e54a8734bbd9297c0a1c0f1643c632f6c1394a86b052d81df11e3c8b8a5133065847ffa34e91a768678033d035281b760d4712f39267c3304246d15568556432c32ac895ac4bb0429d029d80a780edb024803e590f02a873652f8259c0a60050e03d52782126de87b246b321ad109a00678067b8462119de069e02601dc68200a155997448ee74e790a1cd158f2b3a15568bbe432c23ffd0abcc9e10543c80a82ab32e400f08a8734bbdcad2832c21a491a4c8d274695219e00cf40cf7067d81b500dc806cc0370481b8555a259c0a604b4b42df4b8987ffb2068318c2aad0cb08fff64f5a33dc1a0e0d27069701a900d680dab06df12d6596e8854004bf912f90a9c0660430f1251c318c100112368aab432c32d840abc8a9b02a7012590cc0846a05cd128a9094886904223219f010d4041a8d5b091b4555a19610a8405410330212590ba901162ef72c161556854c8e590aab432c2150012fe1e1d42af2979c09e886605258033982ee45dec94be05be24f5a33dc0d0c0d27035081a981abe06b40364036ac1b7c4b3603de21ea1936807b1657f92b783dc42aad0aac8658432cb2c1c1eb484ec24da0a1cd1e9e8560259122a5c0a9c07a9433022e180cd006420aa52d9f848da2aad0abccb18258621ea57fca854404cf0724080442aad0cb0865947ffa157996188668066b8ff95199e863145cfc7e0848da19610cc08a8a448f4960a57532bfc080285565fde22b1c0a1c4ace1ed50aab657d81579152d2bce12368aab432c22a1c150c0660424b21752032c246d15568658454d81538092c866045cd1270e3f341559144c4ae407c3afef1158f2b4695bc05565fde22b1c0a1c4ad11ed5091b4555a196180ec8a97054382a18347b011a0aac87d24bbd87369158f2b3e93d2cacd4fb9040145c34acc822484cc82ba127a5161e84493dd1091b4555a19611ffe85c605c7032fc1d6e0eea03cb03e9c1f7e07a4450b92ab5182e10614733a1ba00df84ab003c2a2e283cde7d6e1556853002df4a4f8555a3ffd951c4a8945a3816901f6cca9e03c2a259c954285bc94c14a4f42ee259d4b43410050aac8b8a04b79289d944cb04f1ee4120fd112c072042462236c08bc8dcb042b1e338555a14c014bc078558f30f7a8555b2a11096209671fe287858555a42691b1c8d8f4364219e00cf40cf70677834fc1a9c0d961c320351c1aac069e0b4301e15171426d407bd2297894d830fe1eb70aab42a04552861712979de1c2e1891e89ef239e03fbb0cc10aab47ffa1428142c3d3e91e8e1fe2ef6fcfe091c865945c7817240b94ddf2177ec93542f8a11581ccc8dce90ff0bbf47ffa31687c6017c61556896724f5a59c02ee436590d988d9a46cda19e019ee067c067d834e81a8c06aa035081aa419f5154a1ffe85a664114822179d0d9643662366d0cf00cf7067d834381a4e0cfa48df31e164399a3c869d234f90cf0067c03484a238200212918ee612227ac0058a4824493ba06cbd138d26127a8921e12221ffe8c4b0268050287ffa1304187427ae0aac8a6b4cbd0bbe46d5a33dc0d3c0db704e721399193c864e45f70301cfd1d28024ed41a391a3e8691433c033dc19f60d9606dd836ae4f6433bd0cf006d493ef040064f5a33dc1b560dbe24f8927dc93d41a4c4e230cef467d219e019f60db606cdc95a834721a450cf00cfb06cb036ea4ad433d9904c10c4bc341005091c845e445781158127c882b45cf1d1687ffa1340189616688fd70a9704cf013b22ccc246d1556849642e90177193a4c977454f499d8555a19610abcc0464336033dc91be8db76c6304588d290d3a469f219e00cf80d9606ddc96485cf85dc85dfa14a10a54860913751fdb4457811582b9639934007055646ef837b820588acb09193ec20aad0556450fc5bfa22248068555a2ae8157649842d6d0bbf42630113009d289f7426b23928247215593b72c25e4d8cef0e15ac07d603ec499e862736c9860bbfd2848da2aad177c865847ffa17480bb8866a033603358193c855e46db236dd153604a8033c033dc1afe0d860368836ac0b54063148b50b6f83492349d1a548678067b833ec0da80db6036601b824ad435990d68c96e1ad5091b4555a2478153c0957246f85dc86c721b210d928678067b819f01b2c0dbb06db81b5a4ad41965199ec5753ded06dc92b50556645406599cd08fff820023ffd189c1cf05b64a109822942ef90cb08fff598224290193cc94e03302321c19be0bce45f5063185df219611ffe8c77033482f390c0018c61556855e44ff09ea82ba0170119f41c210e148dcb0374037281bec06f191f70bbf457d02bec0be2c9350b2c07328200a2efd15d60aea229d0aab432c223bc121e868e433c035381aae0dbb02888198115340c8b148f055643912a11d0dd0096e0378bf2b83902391d1b960dd706e501cc81c2ec8ae0800891b43662366d19ee0cfb0693833ea485c100112368cef03491088840bc1bc5fde4f4e02ab415597e5d21520e408e4746e58375c1b94073291ff460015570e173d130aab428c2e72428cc5dedfde492983c241c811c8e8dcb06eb83729e94c1c811c8c8dcb0375039fc0e7c117780cd065847ffa7ae918b60c3b0e4e21981174c986a0aac8e9b43a4a25bc0a203ae82021065845cda19813ede362a0802855645dfa12f012f4097b03a601d980f300f1764508f1a8200a2efd0978097a04bd81e601e2e8f1a4795a116210842ef91ffe9ea34eea819e0179c86d457130aab42ab2259c2d6c8ec74693a34a90a700cf7067d81b300dc031090dc6bb018200a1559177e856e056f01eb10f688fa6450d48788667a1521e91c1001123688c6046382438763413a10e10870946e5837388b2e8e1e0547afbb8200a12390aac887a043d810f81d7c0e9e43a8222ed1bbe86f046e5837380e220732070f0435c3b6a8abf056301415139e13e208008418041704f487ffa31680e500e764ef508de05cf3ab286170589822c02d3c80ff16fe1e8c9a3c63c33d201fff0ed642a03fbd82ab32180909cfc3a0b5040734830a1cc91cce8e6a46e581ba01bae0ddf037e037582ef6f4da0aac8462076501db80ee20eeb077781de80a7080ae091c8e8f024c3f0e83a483b181d8e0efa0783bfb6879d2fc9825b3f1d8555ae3007ffc1559177c8fff450f814380f5487b24aa802f39187404c121ff3f5109cd0401448d26b091bdc86f945758372c0dd40dca0723020ad15f6162a0b79033e0bbcb2111777482b2d6d0aab47ffa2858142e3cee0d248d274695219e019ee0cfb036a01b300dc116fa1ffe84c1061d027290c6289fb13d51a3c63c548110cc10bbe47ffa312c13fe09fe05e72130413d4939113950bbe47ffa1744189c0ce74318a32298f2c1981179c8c4e061d0631848da2aad0cb08fff454b826788b5a47eb433c033bc1a940d4e06ab836ec8b12851122c3a1a7919ee06b402af22a18150e049643302253c189c281e15568d3a06b301b508b5e272a0cb28fff433401878199e863143240311c675c28fc1ffec7d845a50f4dc170cfeda8f7847d247ffb1f390b480fbb642d0fff63e623eed0b483d3705c33faea3e282e187f6c8b47182791db517147d6e1ffebd3745a3816901eb4c6366222024fc170d19de177e865945a791e3918de0638031c91cf88f4a89de23d781e21171504f68d54472c44a7012392196b08d0378224f91b9c0e5a8e5d07b044ed825fc8888478547b7a2a5808b0102c46efa372c0e2205054267027292d2e0d3a469da19e00cf40d3f06dd8351e3c6d1dd0865c2aad0cb0897f22220fedd13b40a9a1b1086608555a15008b02fede0aac8acb0563014d80a68053823b083c381dfe8780478381e208eda85a905c3304f841704468200a2efd09f484f84310c5e5858d816a48ed213780efd0fff44bf911102058078442d20fbb96854fbae1ffebd37603e02d1c0b480b4a202b91bd98e9c0fa607dd91d1026f009db4386238691b9606e805c33052a3a583e181f1d1d228e7a0f7f07bb91cf809dc89db5372a377d0de28dcb037401cc80e4519428cdc1c328d54473504eda1c311b960ddf081624dc6307c246d13bc472c448f023ac0b7c05d28087057405c34259848da2aad092c846a02a091c608e0484c204c30544c09cc936f469d234ed15340678033d06e081a0c06965b2b0aab432c2693110d40cef467b219e019ee06820695835981b7c04460252215791734fefa1556865842a6117a10abc85d47a610aab44e7234ed0d3c8d3e433d033dc0cf80d56035a01a404efe28ae8c9e469144ef11bc01f4c0fbb667b0bbf6375b1b381efe0f778dd10bbf47c303e38112e45bb62d3013e9186c05f9024722efd508e308d14398c1658b7e893e4830817c50b780ddf445782be8643e8dcb02c42311c1c9e0b270b41040145dfaa11c8d5446c5456d815b8161e8ca70b11091b42472c234127c894e045791a88092c846042350377d1b960dca038281cc88d5885bc235931788d26412218b76869044bf019f01a7c273a609088978cbf06924693a19e019ee0d3a067b077193498c11a12368aab44cf101d90a820542024b293211a4e8678067b834e819ec1a4c09cd27a14507a31584ddc1005177ec655634422b6c0adc0fa6542382e18587d1a08170c4657631b01ec08c8a3d6a8cfe07b023290f5a8555a2a1880ec0b86232ba25fc8ce00fbb07b52c13c08c284604224822b81156c24e508e466c46e58377c816437280e0a0732182423dbd8cbec5a1443f81338844289ca4d2627bc869d41005177e8bd707b7b16851376842e02ba3d6c87bf919143de43e181f1c0f8754238a1cc20c26692091c892e049f82e188c1845e1232203e181f1c0f875827902c844b011851bbe86f146e581ba01b9407320391118dd8c6c07ac03d8304887bbc61c820022aad0a80097f2222118988bbec221469d234ed8c368678033d01a101a0c1149114d1a4c4435033bd19ec8678067b81a081a8c06a10222968787bfb048848da34e91a7c8678033e01a481a5e0690024b317a111d605d9121f07ac47bbb11103da517fc7e568bbf437821bc51b9c06e8038201c88132e8c2a05fb8b1682a63fb7822501005177e846146efa1bc10de28dcb06e701ba00e640704070f039680e44167342fc82669081c083f021082c59442241861556854c047584ac84cd217c50842c882394a33be0894115c08c304e644e7225fd7ffc1005177e882a025e025e812f604be076501e480f280f2f03cd01e701e74081b0208017a817b40b8602ab23ffd8ade45c24258825bc8b523bea8b580efa62dd45a785a7937787ffa2d28826872ba8b4d106a1ffe85a422d825ad90d248d274695219e019ee0cfb73533f1d7e1d055e4543c59d84cf45958555a3ffd12ce3d3742d210940795c12390e1cad9b46e5822bcf3fc15590a1c459748b9137187ffa130413ce16bf0c6304e65fa885008247237d88bcc1a491a4c8d27433c019e819ee0d3a0356033d80d5005118b0f0a9b73290d4e06abb23a8200213993d9a0522511381091eb1c35991ace86b4433c019e819ee0cef069f835381a8e0d56034f45528247215590cb28df6073f88f0049f42aad0aacc52c42588259c156e0aba0b5b23be90d248d264693a1a510a700678033d033dc0cf80d3a06a301aa81b0e0cf6035401b040d4405aa22a3314910800897f04e527afc139c88174417820b87f7a84f44289226784ed415591ffe8f17450f891a1168e05a405db817681e5685742221a225c619ca33c455f011850af20ddf48ae2372c115e05d605b721c0011d412c215568556621c03be912de05382291229780f1c864289890aab42ab22ef91ffec4f6078ba287c48d08b4702d203cad26f0c443444b8377d22b88a7f055f02a2c151e0dcb045781e3948f40e2f21080666d7d280f1a461b03c7d152e099e02af235991ad49697433c019f0130c0d96036b02f39189618c613bc055642d4815d089868ac7056502af889c48642063f11144899086f04378a37380dd00e36037c077142a542aad8988078e625f31335152e0f1f58b9113610c910fa6091c8556432cb11991b960df60717839fc7d280ccf42a4893e878d313211bbeb11346e5c4c7a2440fff832ca3ffd18b511f208e2bece89468a96225f01e390c8511e208008aab432c23ffd12fe054002af235991ace86b4433c019e819ee0cef06a3835580db0069e04e727afc102e882f04170146513dc8669061d063ca250111d889223c7e0aac8652222883c690a1c056a438e238ed0e3c8dcb037401ba81bec06f80379105282ab23ffd88f0078e622203c690a1c4484188990b987e560f2b42d23edb82ab219651ffe8c5a0328815a90e388dcb038881ce8866014f60a0d0a3a42389e19a22aa32580c90447046e5815d2233412390cb28df60717839fc7d280ccf449f21738112c7452091c865946f701cb00918891a447b82378127c86fc46fda1ba01bae0e5603a102d58868c333e0aac85294717af5b9261c12390c840c9f03c7311101e3e85294717a1c611b960dce06f7037dc9b050730555c15591ffe8f17450f891a1112e0b4702d2013e11e56bf2248f50aab42ab23ffd120c3d37429802d1c0b480b4a0795a15d084f6441442b4815840ac80acf0bbda37d91bee8dcb06e701c381c540712038c10cc01e34c419078ba225c27c50b9480ec0f1f61f52327c294c2aad0aac865961d7215a00ac00ac702870287c1e348f1761d983c7d87d48642063f0327c0f1c852942a001c610e328dce0374037dc0e8007460667a3378091c8fff42df10fb10c3c321f4623833ad173e05d60b764065a104a11a93c950f9c0a529e411957048e432ca3218192c064802df10f34199e8e7f43a021d051b960dce03740379c1c54072c06f501c601cac27dc029422d5809008b5e449704748555a3ffd0cd005ce21db10825877827dc03c7211a84f2485d10627015380abc8ce74eeb0d668715238b91b960dd703948397937d42aad155c0a8686a90aab603b22a5c150c0a8786a90556616e83c5d865e8dcb037a037d80e220e2f071b81ca40e740e77073f845dc868a435f078fb0e500ad4c272071d21e391b9c064207158a3a8555a15590cb28a9621c390da10c840c7e03c72333d0a800aa7203b0f1a8555a19651ffe8cea0667a325d0b9c057c21b72116021f08a0e444b0311c647286f046e7038ac0e4c42e50597a1579186c0d6a49468631824723ffd18b40aaa4316024b93f64c44c19568e7a473da37380dd00e2b071d90b9617bc12390aac865961a922a580aa20552049f2333d127e066802df073a202cc15590cb2856a6170814a51c748b56064f819201b9c0ccf472d017385ad415590cb28a7f055f10cc01e34c076078fa14a180b60529424022d58193e064804578333d0b9c0b5a472d2c37c230411613d0c12390aac865946ef8379c1c54071a038e01cb00e7842e5217ba2b28157c430d078fb01d884e40f1a43c7211604f42864202a302a380e248cab46e7037dc0e80093e4667a1758191e86ca08c28556432ca225885f20cab432410bed0a3c8a8e0667a1d010e848dce06eb81c601bf610500a51054a423a286c8321031f82a542aad4fb8078e44bf90b9980ec0f1f6173a2a580abc8d66435a219e019ee0cef034f1dc6a17005569fdc0f1a8555a29fc0a8027dc0f1d24c380b7056a526181944294c12390aac8659444b90b091b960ddf0387022fd647204f8445783c6914fe0abe02a402a3c80ec093e478fa37dd1bf68dce06eb81c600e84154a0a53091b4247215590de80df6071781ca41cbe0e7f08bb90a5c16ac05be2152222bc08b0093e478d224fc173c0a8f2032a13e10ba40e1f424b21ba0644e8e5b02340b5b82ab2196584202d9b078d213e114fe0abe02a4101d8199e8f1f432405298247215f08516892e045787a3421f02d9b078fa3c6909f08a7f80ed048e42ab224f9151e04f8470f21c411b9c06ea071d01d100ad4bd2345d50323c0aa4bf1a0aac8acb02b302b180a6c0534065301e3984d63c7e15568540203b03c6908b027a1612907118247216c00b7c4258078ba225c09f0870e470fab66d1b9606e80457837d80e520e5b049f22d58173c2d6a15568540203b03c6908b0421b46e58377dfdc410010802891b4555a2efd1ffec14e4415012e00978097a04bd83a581d94079203ca03cbc0f380f3a20bf10729168e3d3303c52285c83d20efa42df014c08410968646cb21b311b368678067b833ec0d1c0d27067d069302f0c04884487a205d08ec0469092d0aab44bf81500139c8d3a4b458d3b87ffa1c4421f08a0e53d0a24fc188e0a96202cac87d0c3c73a2091c88971372a377d22b88dcb049710f88e7440658555a15590cb2a4a6439021c891c8c8dcb037401ba81bec0e7f037881cf82ef61177202d22b2c0a1c0a1f0657232bd1e348f174321031f80f1c8ccf42a00192080ec3c7e091c8aab42ab225bc0a701e26125321e390e4087224723229781b9606e80375037d80de206f9202d212311234850e050f823781e348f17449f223dc1e3e8a9704cf169ba0d402aad0aac8fff60d903be97a6e8509028502858142e0f1a478ba1e2908b00a6f0b35a1c210e148dcb0374037d821f086f164370aab42ab23ffd12de053802d4105fc0f148a171f8e3f0e82d441a682df40d9a0d083be90b7c40d91e99878a8555a155912de05380f1301e3982fe078a4b43229781b2c86780355092990e40872247232372c0dd006ea073f81bc40df2073e08bb9016912348caf450f811a018ec0f1744bf8150028cd05882ab42aad0aac84b104b382ae8157616b6477d21a491a4c8d274695214e00cf0067a067b833ec0da80d87036081b300dc005aa02d41058482ac968603c521441ea342edc0bb424a64390239191b9606ea073f81be40e7c1177812d0fff4e5725ac818ce8f17461b0c42448d0ec46177e8659609aa2f7c18de063882830d964366219e019ee0d8e0693836fa067c15594ff0a4a642b43fd382ab225be09b42aad0aac84b104b381e210a70f69e0b5104ce734c319e08028aab45dfa3ffd80e68ad6056d815b815bc0adf075781dc41e4e07c807d501f640bd240b82069a16f8161c87204390a39191b960dce0375039fc1cb4073e08bb9037c1e8c8a1702981041d2d0c8d9646cda19e019f6068e067d06932083503c1ca3415590cb284884487a11a011de0b5e47c3231f80a684079199f040046cb2366d0cf00cfb0347034e819f417860244282ec4e742aad0aac8659456581438143e0caf465721ed10f588642063f03ddd199e85400324101d87c3415590a20055645873023912dca11e1556968642980cc991b36950c349905564783a25bc0a710332123686585375a62582ab23ffd18b427e6586701c851c8cb8bf06e701ba8728c8726039c81be40e7c0568048d232bd18fc05ac70cd0aab42ab212c412ce0abb0b5b23c1d0d248d264693a34a90a700678033d033dc19f606d406c381b040d9806e002d51024881168bb702ed09f991c8cb8bf03750e5190df2073e02b401231195c88ea06430b6f82ab25a181e8c85100587a1c8555daf53e0aac8fff4e572319d2d480c47188481eb10f688a1f022c09b957c581682177685d173610fff45a5821b9966c15590cec0648195d0aab44cf02a5c9b7c15597a8e872047232372c0dd40df6073f81cf82ef611771ea4a2b2c7f8e32be12368aab602ca1538153604964693aa30919ee0cf634990c960a533f2b508f3fd85906404685dfa196517b605ee05ef030bc0c300619030d01d781d7c077803cc83e6c0bd00bd60cacb7999ff281b180d90c8b208008aab6014900d50cf00d6f06bf836180b543fc6457baff7d109c0a9e800d091b4555a36281b1c3fd842ee22a78153604aa05cdafff00c51000a08008aab45df219610bc805e01ff5a19e00d04068a034701a681a8c06aa06c5036387fb0890f448721771155c0a9b02a6020bc1736866a066b0111411b4c0025ff9218000c02067a06c3b9be8697835fc1b0c06d93d4d065847ffa36380da805dc466b06318369236991b4e867a067b819f00d8006c4036d01a64f53419e40d400d4f0d26027680a2404f664250bbe46bf836180b543fc646030b6f8555a19610d6806c802af219b02ee410017fb086780697835bc15ee884e39750aab432c235981b140d8e4df31d930ca90b8602ab29ef10e408e4646e581ba80e7c27f845658ac4118fce2ae0ba4ff12170e8f1e08ec2dba1acc8d6b433c033ec0d94980a1534198212fe28ae50b610060c3c0a8709ed0a977f6f0b4f26e11e541557048e5fd88feb909343e640f0d048e424c8f9903c14fcbc0f100f0e1fd0a5ded1bec86fc46e581ba00e400dcf0733816a58244fcf80802864c058d8e6ed0b52304f0cf305ac87a2a30271fc80118520f027f8422485870415c246d091c8aab42ab23ffd0a20050e077da3bf963c496c4436a236a94b648678033d01a101a940d77035f036581b760dc706a381b600dc40b171fa8024f9129c049645430fda5189e05d002cd22ee916ce25e837050aab432c23ffd0f0888af022f221fc7ea23f5702af215380cc09b82030f027b919b4897f02608c7a8555a2abc138c04e10503ac4244f74dd042004246d091c8aab4497024fc092cbf2a588e8297877fc10050e648e6a46e58375c0e400dd60bad0b0f9f96055682ab214b0159605340537814d80f008efb477fae6ed7a96899e02d48c13c4bc43bfa0aac896f1f8ebe58850fbd36844b1ce98555a5b11153606d442af219e0150e1a413a4f0556446f02e783a288ac740071b4b02ab2237812348def437c237380dd00dfe0378816a4112c0b9e0230a2b1c253410050aac8bbf5f32220a812f4097b025f01d300ecc0f2603cc01e681e74041002f502f6812de055642d48fb6c7dec0f17450fa7b482ab26d2c7de43d310f1527bc42ba0fb4c7ad6fa4e1ffe8c67461d3ee1836a236a90cf0067a069f835dc1a8e09da058b8d884f51c3ffd18ce8c66430f01898189483120aac8574029c030b80f1485b01f49af9b1155685564b590fae51b960ddf06f70246908d0047103c7229780a80097f1ea5afb041e34850e26e316c444cf01b511b548678033d035381aac73421236848e4555a37d81c5e093e44a7022bc092c8a861f500118121f006f1478d21ba00df0091a4246211c411ee078e50fd03c7d133cf52e1556855642b0014381e3496c4436b219f01ad43e94078fa296d1a1c23dc294419651ffe8c5a0795ae5fc0ba00bba45cb0f9b113bc3e7d057f82c3d0e40872146e5837380e4807290393039680e72f9c60cb28fff462d038f91c7e8dcb06e70392c0e580738072501ca816340b56059522d6919b6311a15568556478ba287c49a8a3b64238829783c741005091c85565f2c2209810f4087b075f01d8812de05a91833845e8200a12390aacbe41420a0232c08cc0778077b825bc09148dee437ca372c0dd407320723302185dfaa7f822ee058a482408f08657412390cb28fff462d0f8ad171e05ca07d583ef80fc4066102d48c3f86f0285740830a30a80e648dcb072581ce1c33445c8727c1005091c855645dfaf7d915b6056e056f01f280b52096f0587a1c810e448e4646e581ba00dd40df6072781bc40df2093e44a7014e01236848e4555a15590918891a4828223dc12b404ae02880287c0a1c0f86459f83d190f5887b447d32296c33cc16b20b6222a5c163605d0024b26e451984155912de05a9058d8e0e436963daf1ee087d6d61fc057407ab2bbb835a23dc802462246908e0047103dd2f76d1b948dd646e58375c0e400e6a471104004200a2aad0aac882b4d060211810ac08fa040bac2810f82898702880143814b407a147b3226784e5437b90df28dcb0375037280e640e4660910bbf432ca31bc0c700639066503eed72fe05d005dd215d0172c3d711cc082d69161e8e5a4cfa1a0c85dfa19650b303d9b4637818e00c720cca1eb8810050ae839810587a2bec3418882b46f7a11c01b9c0e5a16bd048e432caaac914f60a7e0200a2aad61fc0f5642ba0f5dd1b960dca038881cc820c21da253282391970e606ea037c81231123484700238820ad0f748846022b023e814bc3d5253d081f05133c3d9a1bdc0720130922c3d20c2914c3419055646e5241651b96b8be08ac2cfe72f01186091c872047232372c0dd40df6037c86e5849f41001102e913910df048e439021c891c8c9ae946e581ba00dd41ac506fb01bc40df2045e4cdc893e82002bbb835a24dfe091c907a5423a2528b3a4bbb812fe272a080285a8721f05a870ff166b438421c291c2c8dcb037401ba81bec06f1037c90528200a15591d8e38840f09051070ef05be7a27048e4230aa15ce48c1559185c0510715505420cc10cef467b233e90cf00cf7067dba6e83990385c08028bbf44eb2a00c4ebc1965199e8c7e5d290cef467b233e90cf00cf7067d81b501b7c0d9b0633ae6986334359933c835aa58003d0f5cd009691b04cf2dd33cc05de45cb06b44798238390da60f325137c3ce302ab21440185c38611e658f3f11e4c07ca79c5040142ab22efd79da3ce2456d815b81f4c8b4f02c421c89508e86e804b7022588a441005177e84bc04bd03cad09d28b4f070ba375c1c8e6696791c123a0aacbccb143ca1f441f2e8b4f0537830b8334a8aab43902391d4f760dcb06eb81f051b940732070b814b83d1224ac1bf78f6693bdb78185c338699e150f1c40f420f4e07a503a6c1d9e078a79811a32494b05565e5e214386e481e7a36980f475e5c2a1cc830c2e19ca34155970723cac1e570f0a81d360f3b476781e29e2f426f82d90f28a08028bbf456d815b815bc0759077301f281f563c790f593ca0074f3c8b8200a1559177ebc90425e025e812f60c2e05378225c09d49db84385215900dd006f126f1048e5e42a24e812762859778507ae07ab01ec00ed20f171436a8788200a2efd78e08adb02b702b780eb20f2703e503eac78f23b121e0f0556450f8225c0b523c714617016214f5eeaf278543d1a0802848e42ab2f17d10f4087b074b8f181143e3c651e150e9b82d4822f90de286e8039119a59d89074982ab2287c177cbb7a1de00f0150bc03c56780d10a738733c545cbf9b4c9e0d8e0e4788a87d107cba2d38170c08971e250f0a83d0c155914de0c2e0eb20e1493094f0b11ffea5b2063323ffd18ce8c371e1da36390cf096f20cb085de45dda2e586fc6867113a421b791b7c867a067b81b4819ec0628461738509e1503d29e0e42aad1ffeb86442980e4210cf00cf706b3036380da80dbe02ef2319970b28bf61e9cc85a0cb08fff52cf2a1f119de8679467b233e96c2c8678033d033dc19f60d8e036a01b481b7c0d9b05dda319d621288260f04effa77d03bf01df9219e019de3bf41dfd81e180f100f0e642d37f707a703d2c1e940f4745a782e19870c1e096fee1e861b1c06d477cd055644df0ef7d0f9c07d105378225c3dceef9672fe38751def05de87cba2d3c643408be422b030b8e82cef65db1c19611ffe8c67463323359db142ef91ffe8d8e4364ae5fc0cf0067c06cb01b58179c8c6646258e0e4778687e207dba3dad5030089705a781160643422fa185c0b86717f0a6f0aad040045df212e409740791079701e641e6e05e202f201df150d60789540d0ee8c0bbc8bbb5dd483ca950e632291449078f5403c19611ffeb87505d30319d19ac8ef20cb08fff46c72363d0d9086c94365289450cf0067a067b819f019f6065a034201a481a940d5706b7835dc0d7c0d7f06c301b441b76069606a3835581adc06d0034081ae81b3c0db7036b035ac6e448c6642e80d91c76ce18a20800855645df22418762484b9025d025d812ee0791079701e641e6e05e21d8b0ed1d12de1ee705c53b5d87ffa313c1e54b21a219722520bbd23bc432c219680ce2225117770fff5cd18246908d025b20633aed2c1e36bb51112888ef10ba22eee0cb08cd6066b819a40bbca7a20a31098b136a29979184e40d61556855643c4a2729155e0a5e052d83c6d1e3c8a8b76790b8a574f0556432ca3ffd12de08971d9101e3164068c4f07952432d1bbe86f043792372c1b9c06ea0386039fc1c3c071e0277045dc09f4856a4311289882ab215400b88266b08bb815a90e388e3b46e581ba01b940df661b505564296029b813941e260b88ebd60802855645dfa12f012f6074c079301e601e2e878a4795a3c69112e0a1e022c0b66cccdc1005091c85564465811980ed2877443b5225bc143e26e5500004898200a123975bc3ad1443d021f81d3c855642ba025bc143e05a975793ac512370ddf4378a37991b9606e806eb81cc81cfe0e7b0f1ea4258200a12390aac8827020a0232c08cc093a049d81de01dee05380f8f09179d650eaf50f300fab07df01f8861fc1eba1e4c07ca03e701f4461fc3d5a74b2ba80448f0251817343a611d358ea1845b4c3b9d5843ffd08c286f046e701c980b2c8b2b461b02e58399e319e1234aaee16b7040142ab22efd751284bc04bd025ec1e740f17429c012390aac896f050f8225c751e84e8438421c250e148e1646e5837380dd006ea06fb038780de206f90ea0a13e10918895a450f0aab43c5291a114bc20034238878e96ca0155912dee62e34788cfa5bfb033ec741a8d9b3aa9091b432c23ffd6fc6865a066b0319d1b5486d646d7274690cf4067c067d834180d920689144d39df836a036f81b366e361ffe8d0e434421a250cf0067c067d836ec0d920dae55010fff434221a150cf0067a06c701b500dbcaa02177c865847ffa1779399e0d8e46c7a1b210d9286ca5cbf8319d18cc8678033d033dc0cf80cfb067781a100d240d3706a70355c0d600d960368836ec1a0c0d16034b034d81aac0d5e034f0356c1b6e068806b58c42473903a2a52d8889390cc08bea066f8c9a82002246d15568bbe432c2e7e8449c866042f0017d817d40671066f819c84b943a09448f0e8350944044002af2205d739605325ce68144414968426042508b78200222d908b8884708a9091b4555a125973bea5d302270269c73fc055e45250c84c54542aad0ab439ce5ce4851882002246d15568bbe432c23ffd0cb40c3703348335c0c50860203000973c73bc04965cefa11380954094f040ba1579739c8a5a0289014610830972e737010020800891b4555a247809488440040ba1310739a39d102af21464362c2a7e15568aaf1ce581444f04c100108489c661556a6e8452d051282002246d73840817423621280d9c41001080404191cda88b6848da255c095016e60aac87881cdb077e845b2c85045bc287d82d41001102e88a644178106422e42ef91ffe8c67463326e34621225ea0c5106d4036601b80dc6c2ef90cb0a47d1fff0dee590c28b09cc30c6785df219611ffe8d8e4364a19e00cf80d9606dd81b5818cea47d18cd05d20959040142472118520b20ddf4415a372c11b679fe0aac85a91c1c814e061c2e6166212319a4414a3c75802a23d8ada43919357ee51e1b1c86c9433c019f01b2c0dbb036b1b8d8378a4188587ce0e4478e855643d8216a4143e67f2155684b1055d05ad90d248d274695219e019ee0cfb036a01b300dc03956460b86e342d4805a91c1c8e55d5b2823c502ab23d690a70aaca5b263cee72a60f4e07a5a3c787ffa5a1818cc8c674b520c4240ae8383902ab28d04728c850e1e9f260b12350401424722aad177e8fff5c458e1a4720c27f8456b02b6c0adc0eaf03b883c9c0f900faa03ec83d190b128a1702d489ed00e408722472321eb11b9606e80375037d80de206f90bbd8118508c088961423824f91f4c88ae04ad016900f68996106278e44d2d6c9cae4693a8308b434155936980f07429c048c9c3fa91fc0e4087225423a372c0dd0cc2219ec06cc70c50401424722aad0aac8bbf432ca3ffd082808cb02330233c1d960ede03b901dd81dec081f049b03b3d142e05a902ba09ef10e4087214391239191b960dce037401ba81bbc07050399039bc1cfe0e8a072d01bc40df227c645af22e580b9c0ccf5c55a1598159c0abf023024de0091407694763a259c0c800650029a017c571880774422ca16900c5419610e988ceb89b8818a415f404dc182d0a874c0904014247215590a20388b1c550e1a4714a8a6f020a0232c119e057413de21c851b9c0e5a13e322d790b9c06403b0f040145dfa12f012f4385309d3040142ab22efd70d20a6f13fc22b6c0adc040e02f48162550a007204390a39191c8e8dcb06e701ba81bae0e7f038201cf81c2e11770dc78caf8200a123910f4087b02d489ef120c622fa0b50387f439021c896618a11e08028bbf458b2162915dc0576057d02bec8a7429b812dea2760dac96713a6104014390239191b9606ea06e501be40918891a442d142185dfa2f7c1dee9fe2188c2caa34925a1a19de0d960b4337f78200a123910f4087e02d4815d033489a3716570aab42980cc9949589a4c4a8696868f06a7bc845f21158e7e416f8177c865847ffa2eed0ba2066046dda19e00d5406d406332319d189e16bf461b0187017d405f61c01a26f82d903837432ca332d839c246d177e865942d8073a16ef2093f04a3812846f02382845ef817c019940ef750f1048e42ab2196570368a7a053f03b7c1e4c07ca07ab229bc112e365f09f50401424721559702288cb046701da514de24d1028cb563999f010050aac8bbf45378e019700a8adb02b701eb1170ca1420a32ddca15568a5f6ed305565bfb81e841e9c0f4b079da1e281e8c0ecf074d83d28143ec85a3498c7860cb08cef467b219e019ee06d406df372382df0df486fbc1ce8032c23ffd17768d8e52d9019e00c648dbb37fb37d305cda2eed1b16867a1b1f091b45df23ffd128e094612d90982413dc86324b62217d0b5fc8820d20c100112368aab432c23ffd186c0c3a061f05afc6be8b762455702abc15360a9702a706e090cc0a0c44e8d019e01b7c86e04b6221a380d540d8e06d7833dc19f6060c060d833d80d500d2a028901259127e04a102d806d300c78090e451701090102e84161bbc8de046f3037991bcd0dded1dbe0f2603e53791877bb7959839865982ab214d014de3cfe6f208f2603e501f446b4e1e860aac8bbf432caddc917be05f00637818e01e9c8fbb4e5c81440170c24a642d41a598247219650b9205ca07df01985a5bc9de46ac6ddca0802848e443d021f81d6c85a805c335ac82ab2dda90f148f2b4288016a0170c2847494d274405c3015596eca85104ff10556479f21909ae6c2ef96e80375805dda98941b1c99e645e7219e04f9add4e1ffeb754063321744e8d4174408008bbe432c21981418886de46dfa2ff817fe067a033e01a141a960d7e0372035e8140eb4b204238452848da2ef90cb0891e1b97219e01b1c06d405dda5b1112ac05d40330283110dbc8bff033d0352c503c2ef90cb08d9606dd8371c34820bce433022eed4c34679a4b645b126d3019820800855645df22058097204ba04bb025dc1d2e0f370403810180bc405e406170daf16e2005106e0f0aab42ab214b014cc0a6a078f23c6d3d4a85413d4f37055b10b3f4832c2198119bc36c7032c23ffd08b436f30309210e068d28cdf033901898189c0a4607952d8d83c642aad1ffeb6ec4285028580f18b6931e2d0fff5b6803c596db835f443192db240b020c3e03c622c5c0b340f2a54398a24864527a261556865847ffa337c0ce40c4e0523015790f188f1e42a00daf478dc3ffd3dce177b1b65a3139b654db246d221e321556854e0a030aab47ffa1570155e0a5f029703c6d1e3cb6bd0dff078c9b4d05568555a15590cb0b62c1b27ada1c0cc08cde1b4c01e315034369e0555a15590cb08fff5b4a03c59142c104b06332d8780ce40a4602af23c790a80055004d50d48078dc297c0a5c0f1b478f215401354d48215568fff42850313863341e313dce177b0f17215590e10870a52e2a372c0dd00562073f838edb03c2aad0cb08fff432d0d8841e2ca81a1b35011686ce6850a055b0d9d9172e1cc84314216a9b2c4d8b41e548b4f4baf0556432c23ffd18ce8c3603348335c0a2c36621e370aab42ab23ffd0ab80a5f0633a3c6d186c0a8b04c589b850e1c8e1e46e5837381b9407320384a807848da15e816dc8b0742c1211d867c209071b180ae7832c2d9196c8206605b1083c5950341da34f73977b8555a3ffd6be88c6642860438832c23ffd19be0626062703ca915ee078c540d016e511de0f1e42d40116063f425de68e706440c9d0496459b21638252415e910dc15590cb08fff42848286c143c0c664633a1e311e2c861e37fb0aab47ffa28592f3c2aad0cb08fff432d0337c18cc8630450b0c3f832c23ffd19de8cf6433c033dc1b1c06d406df0177917768630466b280182ef291ec5ddc12390aac8658432ca1a481aae0dbb033023378199e854802b522a980aa0093e478f224fcf52ca9687ffc92b1264c2aad1ffeb4ae429601570155e055a0298014c414be052e1aab0177917768b961af1a305daabc19656bb48ccb033301e640fac270c02e886ec93bcc15596b9407a103c503d381e8c0ecf074d83d281e7c85b0032102e180ae827000b6a27f89adca1d300ecc0f2603cc015591ffea5b20da6018c91e56ab5145c3024fc169c24a6428828478200a12391ffeb5ab443d021f84b641b4c031923ad9186c0b8605a7015d0d1ccd6951dbe07ca03e881f05170c9f1e0aac85100200a2efd1ffe85801ab18d64915b6056e07d5896c83698063247d32ad450b50093f142385889ac6a3e391efea7a605c327e59ac5a1f51ac54d03412368bbe432c23ffd4b64260253860174418cc8632433c06ec819ac0be615a8a1a380d6c06ce0309212840ae405e405fd0121911dc259544bf02e182cd687084384a38591b960dce037501cc81cfe0e5a039f27518200a1239119608cf049d83bdc1dae8b861297a9f1922ee9d7a0e59259d18cd0bbe47ffa36391b1e86c84364a19e00cf40cf7033e01a481a7e0d4a06bb81af81afe0d8606cb036ec1b8e0696035d036780dac0c6643192305c17cc0c361a9b22f1c64c6184a0800855645df2d449097004ba04bb03a5c1d960791079383cb80f320f3703c4a3c791e36850103c62154013540a1b02ab2196563d8b1fa038421c292ef60dcb0374038bc1cfe0e3b08bb8a231901410050aac8bbe45dfa2f390bfc0bfe05ff8d2c869e634e4425e01d300ecc0f2603cc01e291e56966b4288016a00e10870a46e581ba01bec06f10bbd84dc408c097841e350bbf432ca3ffd0c30061a0665819981e9699fb07c5a9de5187c0c3b0dd4093203db4246d0cb08fff42d80d2cc0cc08668066b0187809d831f01a5a812590b5405b842420129110fe34d01368b4cc8247224e812760b865ba734ca45c31e1682ab2d3040f420f4e07a503d1d0f3c8f3b45c3310d8247215590cb2851019b48d2d866548b8f02e481728170c9f6e170c9d8e08ec05d20b7305d14c3505d002cd2986839402c5e646c32fc19d80d2a10970079467dd0aab47ffad1a9182e0c664318214240a140a1702860156069368c2e677134901a4c06d319d342b580eb0077203e481f500fac07d8143687a2820022ef91b1c86c8433c033dc0d080d77035f036581b8e0d1f0487acf8468e48ad602b602b680eb0077203e481f500fac07d803d123d9d166e10d759d287d28bbd846082002ce9967cc0b17059ba167108500ba76679064c6833040042ab22ef91b1c8d8f4364219e00cf40cf70349035dc0d7c0d9606b7035ec0db00d1f02442243d68468e97076581e441e4e0f2e03cc83cdc100e05e219dc2144068820f2a448da15594dc00476078f2125914ccc9fe123685565370011d80ba00f1e424b2299863f4046a0250812802ef60ae6078dac7b10e1486e803788d0a4162e059c42d48226c23043ffd164c8c3b198da31ec0c8879fa177c8fff48520ce9966088630464f2cc9117d40c87179d341643c881f259f74155967e289be02880d02d15ac075803b901f5143c4cff436981f4a177cb3ee474b83b2c1e4e0f2e03cc83cdc0bc405e4140d0cff036980f2a59d4a8838555a3ffd0d908cf706cf0184818cc8a16078b2757c2ef6768e677033df03d10ce99369886c8467b8347c121e84760477333c85df23ffd0c38331b4e5a0bce82002212d93a4100115568fff450b8cc990c648ad603ac01dc80fa804040407015591ffea87842870287c1ece8f57430f02aad0cb0a4c2423b0cef11b1c86ca433c033ec1b76100546b581981150c054e0abd260255a8a19e00d1c6e1a08008aab45df23ffd097204ba03c4a285c272434e90d3c8d3e433c033dc0cf80692647b0556453781441444ccc999cf41cc91cce8dcb03740377c0df8177b26e304004555a3ffd0b6026e01261211d811dc333c02ef22eed4c048b9602e8819e03764068e06c50122163c69b8602340349d1736ab51067b819a00c608632467b0305c0a12050a050b0205d11ac336919ae23aec1ddc079807d583ef80fc40fb747a52a0601ed687ae42d401160112e25de117d0f2603e501f380fa207a147cba3d991eaca81405a781160112e1db5117d040142ab2cd39104e041403bc03bdc1d9e8769476ba2e18131627bc4537a7138200a155966848412041303af80ec40e9b5735029bc170c0574561b333e199921eb1170c9ed2170ccbfa170cc1660800891b46c721b210cf00cf7067781a481a3e1913102f0fff5301219e00d1c1b8615a8818c1182ea1e266500b8665fb05564537a8839981acc5d312c19611b1c86c8433c033dc1b760db70330219a4e84c19611ffe9dd8461daa898555a3ffd142e33034cf8836590d988678067b81a381a4ec78e12dc0dcb0374091fc1b9406f10415a223c230c429032742aad1ffe89be050b85a198f0c9ed078bcc10c7ad4100165bc86924693a19e019ee068e035b01ae41b1c290d067b01221121eb26302ef22eed65ca26f602c222c1d106e0428102f040045df2201c0bc432c90583272a4573c1001177cb24119318c9b109700e97076581e441e4e0f2e03cc83cdc100e05e219562cb2990ac2aad1ffe8a17646f32c845b524c2848da19611ffe8b06595a0c78d09108d8e46c7a128009420678033d036ec1adc0ae742e8817400cc08c3b2cfd0d1e468fa19e819ee0d6e0364017790b982b9e1ffe8bbb505ea36391b1e86c8433c019e819ee0d7f06c3036ec1b8e0d6e068f8122164f68c17030881e255034328802ab214406514846a078da16a80c8426e002db23c79190c276b63d9091b423b0496848da15e81e548b6b02da0a2044dc00496478f211a81e368556428828978555a3ffd0b088b074633218c10ab0c9ca1236894f08a3065847ffa2dac19ce0660461d8ae785df23ffd64be26f605dda1611160e863045f5b24e820022ef915ae056c160d0aab45df219611ffea6f602c222c1d18cc8630450b02fac649c05de58f1a2c7c19ac22491a3d040046c72363d0d908678033d033dc19de0d6e068f8122150ee083715cf06ba46bb233dc0cf806c80348322d8b2b8dca8288852282ab214397de418458f141b511b5686d6433c033dc0cf80692068f81b2463c62eee1736177213aca89f13af0dca54388dcf83492349d0cf00cf70347033d83498122215f416221ffe8631436a2c8306d5c1160ed34377d3ac88dcb03991e3d85c330438b37891b8417088e82890a2f8f6c8400848da2e5c0b9820c442ea0496833c033dc19de1a4c522b0aab425a0782163c2a1f71acd10ed1fff0556432ca9dad18fe0ccf42a9015a90a3414a608028bbf46fb21bf11b9606e803840373c1cce27a913af0bbe46cb0464421f42f3a177e89d744eb26689099009af229b0b8a4da90c3a179d06720cc126e4123709be048da2aad0cb0ac0842de0c73112560539075583b780f20079203e401f301f360f9f032e032ec57e0ab9742962ba98555a155958b831ba45c583ae80eec0f2f07cd03ea80fbc07e0084d2add533e28538052f0a9fc7bd412390aac865957d68c631171e05c918ca01e19635c8a6b18d60f7b82ab2be6512368aab452f0bf2033e22fc5024b22c6c0800891b585c02ee912ae05d4181609e7d139c84e6516727e0d098409a6067b833d840bc246d155685300d53067c45f8a0496458db0cc8555abff061b2852c02980297814b60b1b048da12390aac865958832277833cc16b2024b225386248b170453d014f80f74896f0238819097b94ab453a564dea0802848e42ab2c579104c087a043d83af80ec4096f02d4811791bbe86f146f32372c0dd00dd76123040142472c529082808cb0233023380ef00ef7040d03b691dae9b37048b237bd3e688dce0382038ac2114944e0aac896f189ca1005091c8bbf456d815b81eee85a90587a1c811c8c8dcb0375037d80df27c860aac8bbf432cac49518de063807c723dfd2c8685a90f94023e809188dee437d2372c1bae0df6073f0b8b883c49de5802c3c381d8e0788078381e080e920eff4247216c00ba4064202ba0c09c1774893e45cb02399586c377d0de28dcb0374039fc1cf6779a14340b4f60b326e556c90a0f85df21961348c3ffe61f28756076f81f280f9c07d107ab21e090aac896f050f84de10b52c13e5db405565873ac3c51d3c8752450f811c526a4c3b85b28277961d3040145dfa2b6c0adc30ce0f592a7f171987b8878701e201e0e074903bf216a40aac8a1f60b30dce0de10bbf432ca30bc0c3459ce0df0a26633e2303a181da1005177eb0a3456d815b80eb20ee603e501559143ea1420800891b45df2c2e0177485d402548255c4f3eb02c17f407e0d139c84e64242a33dc106c0cf6068b81b31043c2aad177c8fff42ec0c2ac4f3e9d27054f0319918ceb02c114aa17d84e742aad0cb08fff432d033580cd829d508be0c6782ab2287c1636c1fe08c08ddf4378a372c0dd007320391220b8637818e0655c2efd0cb28618030d1b838200a409024741cc81cfe0e7b0830a42586fb2c2211b96044806ef84618200a37d90df88dcb03740377c1b9e0460422b082b983e2b5e40b7c3b1e0cb2b075466501d880ae8234102df0788832cac1c90ccc9f760802848e5830a21e810f605a902ab216f80e92896f045fa377d0de28dcb037401cc80e44c086608685a9182e816f83c14155912de304f26f105a9182784de12ef68df6437e2372c0dd0072006e78399d8244377d0de28dcb0374037280e64072208309da284e721399130c04c22a27089713da216a4604e10614bbd81cc922e411866040c0b60cb08fff5777065c1139c8678026081b5045a80c664633a412c0c3cc03a0b7c1dfa1a74869e433c033dc58448d0a1bec86fc46e581ba00e400e670830a7bc980d01ec01eac0556429c025bd806419611ffeaeee0cb8227390cf004c1036a08b5018cc904b1167083110ce47dc60f580f5e17e2840211d3c076904a701239478e906154ff2399d11bc78fe0f7084c1026015138200a1559177e882a025e012f80e980766079303ce85fa0852c17f503c5d354c2fc8077d229ac3c7427785fa2bee215568fff4347234791a3e8690433c019e819ee067c0677836581a6c0d5e035a036ac3f060d3e02af23199139c9e560ee51095848324688555abee40f1c8a5e17dc224185f9024681e2f097f177709ce847f8b7787ffa1a491a548678067d81b500dc00c66564d8c67822c08bf82ab2287d7dbcbed80b7c3bea089413e208e2064217d90786428f415590ac81e6f428e292a46fb4246d1556891e049f8b6450a580aaf02980297814b6048e42ab219655dc689de0cf30be51171e05c903c323ded0c84047104b78ab0c2d74be490eccb6ea0802848e42ab2be19082808cb049d01de01dee0ec744b78a7f930c4bdf85f02af2043e88bdfc3dd41e201dfe86425ef907ca17900f078247215590cb2af71453d014f80f0487ba4238825bc3c3228ee0802af20078701d241dfe878057a0a239c0b602b9d0415abd911b96bc9a0aac8e07071501c800e782d9f43240ba58091c8556432ca2ebc4f7890614845039991cce8dce037401bb80e020731037e01d04127c8ccf42a8811f811540a8e0258228e9175c8526057d885e82d801559177e865957932372c1c0e0e2a039001cb00e782d9f4325019205e5805f157958399d147c86e8054724848615104885dfa17c50998873445772e5783990ac4120c2073e4375039193de412390aac8bbf432cabc3118de0638031d01d881efe8f8e5576011c45bfe8dcb06fb038bc127c8551047b852a8200a1559177eaee71781a2b6c1eeeada74238aac482ab2bc011d7cab025dfc0f8b5b53065947ffabbbd0cc427cc4825a30f80b980444036a291cd1774867802e8035dc2c64ae9d719c34e90d3c8678067b836581b760dab2d492e6a0321087e91eeeb9ae5bf62eda16dd0bb280f0087c107c703e2c1d4eb6aa0802848e42ab2232c08cc08ce076ba3b1d0ed28a8b0321028ed1c568dce06f7825bc48b412390cb2adba1760229e814f6053e03e501f4455be1e0a0802848e45dfabacd15b6075907bba3c1d0c84047116d3a1cb154c2396a091c8556574001e201e1c074903bf23bfd0c840a8b1749a19200c942e5546e581c701cd6073c174b8ba710dd006fc03a0ae8485dfa399c0be2906102bb26d982ab215a43fe832be0c44b68a0aacae8e42b4832ad34661cf2091c855656cfa1cf11cf68dcb0374037d81cfe0e3b049f245dc0aa20a1f0ad5055645dfa19655cda8c6f031c018e80ec40f7f43d82abb015160471051dab7fd1c568dcb06e7037bd6ff4b9a55cd406425c6706420ea505565724a3af80ea48e9e423882a2c5cbe1dec0d9b891a8324019285caa8dcb06f7038a814768a4e122f06ea13018b5e85dfa19650e640e7f1588217c520c20ccf473d226580c4005763a5b2e3242ab232585c66847115d3a3d7915162e3a4f37a37d957fc8dcb0527038a851dc24695b688def46e5837380e520e5a55a707be5b612e2d03df0abb16d641cf00ad032ae0802848e42ab22efd0cb2aba7430c018681ebcaaec023882a2c5bfe8dcb06e5037d85bfc893e46f7a1be90aa208f706e70375c4ee28e2b073f01338147c8cab44bf013280ad009cb4415ab6e41a74869e442b81ed90cf00cf713baa70150d900b9f37230dee1235048e46fb066a049f41005091c855645dfa1965171e05c9075d83bb80f300fab07df01f880f0c8f7b47c521eb90c840a8b0238816b90e588e5a472f2372c1b9c0dd706e5038bc0e640e7a0717028f9132c04ca02f8a20ad0c9408fa04dbabbd8200a12390aac88cb046701de01dee0ed7476d21da50c840a8b051da38a91c56871646e5837380dd00e7f073d03a1c22ee2da243240cab95378efa8200a37280e22082b426c850686f7038a8122c8a4e14772dac4f37a1bf144069176478e96275b510f86153f87b88ed8a1a28200a2efd15be0f7742388b5e832ca45dc3a64333e1956865648bba9554830c1c391c3c8dcb06e7037d80de09fb6088c12920f608574468310e91bbf091b4555a19611ffe99f111030b3e5120c2d7b05dd2251c173405cc166c09e7d18cc86720312015793ee28d67511322e382ec017456b941005091c8556446581da50a700a1f49a904004200a123915568bbe432c23ffd4f3e8544116722fe845a886780677833f80d08069206a70355c0d600dbb0cb8016c40ba005b205b30b41c18cc8c6746238180818960c36061d819a409cc8d3b434f219e819ee069606ab01ad03f068a96054fa28fc0a4885115175014650948897e0261021fc102e884602152226c5a602d29420a024e812760ef7123407698200a12390aac8412021f01d4143dc3a7a0802ad22441503c980f300f3a11e28f178200a1559177ea1f416898b23915b60ade07d321ed10f588b4e050d086953468165a091c8556432ca2e3c1f6e8f6b43d7215d0169c0a1a10d2a68d0597c36a91b5686d6433d033dc0cf80696034f035a8139c84e64555a196159b419821556865847ffab2c119ee0cf6068d81a700d3c06c1036201b30139c84e656698319d0da88daa436b219e00cf4067c034901ac01b76069606b50b3601774acd9432d0151114b4a00432c4246d0bb0094705cd017313e141001177c8fff42fb02f39180e22d4430101340134c04d2033c03199102e8d7706dd865c01b54841a020e020d80cf4069606bd81b40597085d83fe70aab432c22ee9094885440330230fd174c9efe1ffe8686069701ac80d680dab06df0319918ce8c471607030d85936867802df03b1c1e0e0efa03c101e180e92b23a177c8658469d08b50139c85f61648219680ce406710fe0a295832c28abc33041001177c865847ffa33bc19fc0d4e06ab83658371a2c5f05dd22e7c0ce206605157a16c00b7c05b102d902d9819ae0c3b033487e0d17f40602062582a58153e84e6451f814911a768511433d08ba81aac04a4428ca21fc0834097e040ba21180854889b43d9091b4555a9c6c32c41001177c8fff425c012e409740977074b83b2c0f220f2703cb03cb80f320f3704038178813968d3a469da1a790cf0067a067b81a481b760d1606ab0362c0da006d8035a01b201b560c664633a2dec586a05be0ef9091b4555a1559120c0538160f8125908d82c1d032c2b08817748cd605cda19810c78104b0339028bcf6a4246d348289573f070aab560ca297814b60f1b55d38f1e832c2b03858260660461fa17453a4c2aad0cb0865a05cd015110c042aad0cb08fff430f02a183410198208008bbe55fda12e40974079003cb0272d5510aeee11348efe1bec8dcb06f7091782ab2ad3457e8852c029c0add457e0adf61556abd015f5217115c3c2aad0cb0865c065d81e050a60ae5e57d08fab57c1040155f2a20a95f04af88579a87ca57c10bbf45ef82aad57b88b8b03e62b708555aaf611f3e07e056e10aab55ea21e481e5eadc21556abca429c83e695b843b780eec255456fb2bca43e403ea95b8c2aad5710abbf475d01f78213499f1452f0296c1ef4aba70f890aab55d82b708655a158852bc19611ffe8d3a434f219e019ee06c806d5817791776a70718cf0aab432c23aac1f36065c065d8ae5d14bc2a7f0f732b9d136a241850e648e6746e581ba01bdc06fc0f37a89986eb2586d34ac155912de1619461326d485df23ffd3c108d66435a235a90cf00cf7033e036583ef8069e036b08b405e74312863342aad56ea2b7143c0a14c03c108d66435a219e019ee0cef522b19f102ef22eed0cb08fff525609e7d546c690615568785484d214c0cf8c2aad0cb08fff55b4214c033e205de45dda92b151c42aad177c8fff52d90319918ceab5146c721b2133e28678067b8296c1afe0d8606cb036ec0d3c2a9c1558a16a8179c85d24ae1065842ef22eed19ac73a20802891b4555a3ffd123c04900248824fc547c852c02980297814b6255405c30aa2056140eff477d03c380f040788078381e180e9205b012d90319918ceaab1061b019080bbca74845cb01b791b7c867a067b816a40ae80d1a036089c000b542b0d44738ac411b960e4b039602cbd16b4889705ab21df91caea5f94375011e90dd29c360e640e7f0830919685afaa5403bfe1cb2091c8659557da2e3c0b9205ca03cc03eac1f7c07e2033083ded0c84047114a827db85dfa196555d08c6f031c033280ec40f7f5576011c40ae8091a5108a37bd1b9c396a0aac85690f37a72d4655c12390cb2aa6f1567a29e814f6053e03e501f050f7486420238828ed1c548e2e46e58375c1c5e0729072f0ab4416ac057416bd0c96047d852a954b010050aac8bbf556122b6c15be0f774321011c416bc896f0cfa8e5a82ab2aaf90ea4847154eb055647ffaa9fc4b640c664633aaac412de0bbb42e801ef10b520574474b040045df236391b1e9961033c019e80d180d7f06c3036581b760d3602d50aa70179c90954300018040804047a0b710bbe432c23ffd0bc00c3715398660832ca3ffd0cc425b20633a9f310cb08fff42e6096900c3805de552e88a346c743ffd1a74869e433c033dc1b7606c806d589d20633411c44da8906143992399d1b9606e806f701bf03cde246a12de29fe3c4d065847ffa96c84f7ca9660802848e45dfa12f0097c074c079303c7d0f1c86420238814791c548e2b46e5837381bec0def52730fff5522218904b64319a08008bbe47ffa96c80ba20c664633a2eed189c05f606c721b210cf00cf7069b835fc0d3c05aa04e5a7d05109e1352177c8fff524702f3918cc937c1b2d065847ffa67c40bbc8bbb45cd093254f3e8678033890b385df2196117940bcb031a031a818d60636063701978197c076103bc83bd80f3807d003ec81f841f8c05e105e3032d8197428b2549faa738541685bc1509aa8500b8828f81e1f2a1115570aab5508214c15064a8340b8829fa1e1f293002e20f0f94f08a81d0a5829fc3c510aab54fea14c014bc0f0f47bf2155912de047108789061945ea16f851f00400448da2aad092c86924693aa3080cf00cf70faea1a381a7406ae06b301b5019ec104b04e7213990abc9e5605452205d1454084f090b091b448f0a7301556855654eb8a7610a6029b51e1f2930517b052c14981e288555a3ffd152c0aae105d0319942a6319e537a85bc1459a15590a70048e4830a1cc91cce8dcb0374037b80df81e6f0246224694782868a535aa9b942e20a204787ca2041e1e9e2802ab225bc20c2873246e5837b80ba4048c44751f41848daa538531e0f0f4d26233bd19ec8678067b81aa81b1c0d2702ef21259172c09470250828b820c28b8607bf215d00e64873442d8019081b9606ea03960395d37d424183c5005c4048da2aad0aaca97246c72363d0cf0067a034903558092c896f0830a1cc91cce8e6a46e581ba01bae0dee037e037581234a65e023409df07bf42aad0aac8bbb44b7841850e648e6747352372c0dd00dd706ef837b80df80dd602e8012311234a899132f03ee90f8c8f7e4f78016a01ebe90504fb1a14380d548f6e433c02a5c1aae7d0220c2857444630aab4296014c014bc0a5b0787a1f190b88055644b7841850e64962846e5823e89dbc2aad518e29354296014c0526c3c3e3cde093e447b891682e228bb949883c3d3c5005c4516d288152150400448da2aad1ffea87f1486a19e019de06d1148aa33dc1abe06b40364036ac0abc8bbb463322e9c095206284487a1a410cf80d3e04e727c10273410011a3e069e02442243d139c84e6441b1ec0848da1a381b1c669e1556a8cb14718a3e0211c86925461019e00d1c0d3a0357035980da81f5d4244227390abc904b3d8304005477233dc19ec0d1f034f01221121e84e642349ec0848da2aad1ffe86b40364036ac0bbc8c664633a251c42a6157a123685564d26233bd19ec8678067b81aa81b1c0d2702ef21259172c09470250828b8170c05b002ba03df94ff0864202b409c00657c15591596056605c3281282de0a3110b7c78a25166a8b43e7f0692433c034e8139ca0d109cd055650158f0f8555a14c014bc0f0f536a0f7e8787a7d6d48ba79be0b7c3c3e50f61e9a5136a2721bdc914a05dfa37b90df286fa4f11a372c0dd40dd7073f838581cfc117704eba2759495432ba08029293177f05a833cf05c4478f05c44d81095617771fd208030552199f0bbf54398a2482cd6a4a813ad070843852372c0dd00df603789ce682b521920151c333e0b8205a802be06f984f7aa7bb50690b860f28a84682e9011d8fa0c246d12ae04a8417b118b080105564288030b8170c9fe20800890f42c2210a0f5f41cc91cce8dcb03740377c0df8739a0b52a1a60b9c2d7e155685301395040142ab2144021ae87324733a39a91b9606e806eb8377c0df80dd60bbd8118520f04a22185c3b3e185c3a6e08028556450f8118508c084480455082b82d482c3d0e40872246e581ba01bec06f139d5128808c32800091d05a814210a0d14f76162a08028afa057d820ad15dc0b16439021c851b960dce06fb039682ef6107d439d040145dfa16290e40872247232391d1b9606e803750375c1bec07050399039fc0de2073e070b85dec3d121177023022759195c8857030484de82ab229bc3c4c155914de3d2a0aac85341f150556429a07c183b083bd80f3807d003ec81f844f78857402d486965089241ea08028bbf4b35a2759131c04c6252305d10cc1072043912372c0dd00df60378824f92ef691c24f7885a9039021c891b9606e806fb01bc42ef6046142249a598bbda2028247237d81c9e093e45d5822bc2d142d3938842efd0cb28c6f031c06568200a1239119608cf490506624f99064214750fff462d016a44f7885740390a37380e4c0e5a039c82cad16549dba044b8c4686e3a61a85dfa17b817bc0ebe03bc233593dda7bc8200a1239119608cf49632330454b082e9198416302c8c337c633416a136ac16a4d8bc1c811c8e8dcb06eb837280e640e174f5d05a902ba0225c162c907a4d1987208200a1559177e85100b35a2759135e09ae3783073c52fe873e8320015d85af445146c7c15590a1c14160cb08fff4330236ed1b7c8678067b81b500d981686116a0319d430e8312155686584330236ed1b7c8678067b834e80d540d6606d7833d80d50055e4d26014484e128a2e44c3063c8242a14842af425f828cc1504517430b87a5418b02d142efd0bdc0bde075f27648247237d80e0004b0127d048e42ab237d81c5e093e42a88a578384238591b9606ea073f81cf822ee32aa0ef09b1a0aac8bbf432ca2f7c18de0638066381d881dee0f4e43d823dfd0cac8a1e05458262c3b6084fc4e0d048e45dfa19650be2964b45c78172415d476ea0b982eea0cb085de45dda2e68d00c1005177e8adb02b701f281f560fae03ed010440bd80f46461702aad0aac865945c3029bc0b12872047232391d1b9606ea06eb81c141cfe073e070b845dc195e8cae463b0190818fc0f774667a11a80a8205194324025f8b41c251c34106e0a0800845c5385a11001096205e4e1e2aae0e429d793b0f1e8e09110574161d052e052f87b88423082b82e91dbb87ffa169845bc1391348428ae19ac69060e788e7a46e5837380e180e1e4911073c473d2372c1b9c0729072d02d585ad417710abc866c1737091b432c27ab51b2c86cc5312a19e019ee0d8e0693836f80bbc85d202e89b7e848da12800944146208b0880a121e9b8602548496844b89f782df023bd26141681167e8c4705cf876685dd41904132c06210bf91e6f4cbd057c0b15055653580bbf822c08be8200a12390aac887a021f03a6d0ea48e9e450f0262c151676e2177e86594617818600c3206623757055645dfa15a4159e1e6f46fb21bf11b9606e8038401cf01cce09d744eb232b9495432be4d4a85690f37a37d90df88dfb46e581ba01bae073c0733a6519335845dc4cb0266205dfa37b80e78265e4657a1bf11bf68641063f81ba01bae0e673e0b0dcf4a7aa65883ed01005091c8bbf456d815b80eb20ee603e503eac1f5c041102f603d191eeea5e502c4a1c811c8c8e4746e581ba81bae0df60382839fc0df2073e070b879bc22ee048c448d232bd08dc0a37049f223dcb41c32bd396a79be1cfe874143a12372c0dd00dd706f70373c1bf6997a1b960df60399098d80802848e42462246911be046e346b0bbf46e5237591b960dd7039e039a84a3632be0802855645dfa1d581dbe07ca03e701f440f428b8a0288025bc0b5210730844020ad1b948dd646e58375c0e100720073502759209024830b1506fa46eba51d8200a12390aac8bbf456d815b80eb20ee607a3216250a2005a9083d21c81112c51ba1b2c86cc433c033dc1b1c0d2739a3055643b103bdc1e9c85103b490bbe45fd9baa8200a12390828093b03bc03bdd225492987cbc1001177c8fff425c825d8100e44de08e008de35d30d4646a3a19e00cf40d8f4c05061e19b50e5716ad0bbb42e902eed0bbc85d137050dcb0375037281c2c668a177c8fff46dda1b791b7c8678033d033dc0da80d8703660319d18cc8c3a05e7218000c0216e20a9c339e1ffe861e3c5b0b8a1e0f0b8a0e910b8a1d8d04604230a22b81156572e1bbe86f146e581ba01b94073203851e898eaf875902ef640b217143bea1236894f025407b8c45bc10013478109544e5a106822e4100115569e1b4d1e0935d106c15590cb2870843852372c0dd00e7f071d845dcf90419611ade0d7f06c3036581b7605aa0dc6819810ba295ba4b3a733e177c865847ffa319d18cc8cd6061b819a40bbc8bce43642180019ee967e0cb08fff432d030ec39ae319e1b6e326a4b103ffe0da886d6433c019f00d920bbb42e881748dc1410011236865842e8873a10cc09b8244a3036f90cf00cf7033f033d8d9a495f80bbc9ccf06c721b2118cc8678067b836580d7495c61ffea56705dda36390d9086c9433c033dc0cf80d96035d01b5818cc96c921a90601030005b6832c23ffd19be062402db22dbd11dc2bde177c865847ffa17440ba422000e8d02c1d0b088c6746332180417d60cd6491d06594717839fc2a9414aa22bc1d060802848e4413810501196046604670233c1274093b03bc03bdc103424f302ef22e58170c0aab52972297c0a600ed74767a94dd3c7a873246e581cb00c8416ba4a6206421297a28ed22ee9d7a1c550556456501908efd415591d8ea51204b7824591bdc8def437d2372c1b9c0dd7039901c101c562519127a83b5d177e9e23463f81904f82c2aad3c7a0ecf4845029781dae86420a3d055644b7824591bdc8def437d2372c1b9c0dd70399038ac49fe8aab42ab278f41d9e8a5e076ba2a2d24041559177ea4f5076ba2a2c1476851c44cb017c518fe79b615568a5a4965055645df23ffd1b1c86c94cf3019e00cf8076946cb036ec0dac0c67463329385186e0bce4625a4dc82ab219611ffe8660462701da914340b86126889350763c272d14b6042609a90556444b825bd001c2aad0aac8a5f029803b5d1d9e8a8b061724bc86dda2258555a19611b761c0542a706608e9005568487a82f50d1c8d1f42e9017450ff42aad14be0530076ba3b3d1316051c4715a37380e1259ae3e683b6a0ae82d6e1236865844a301641247c19610cb4891e17ec76f61b9638aa099009af0be3057443eb0400448da65fc492e16a446dda36f90dc08678067b833ec1a1c0cf60695197482002246d0da88dae433c033ec19de069233010cd617370bbe432c22f3941888d9643389ca1827704f88310815e00c8017f20e82333e0c1417c61dae864216bd064214770afb022b1065830e030ecb4ec1730e74412390e1c8e1e46e5837381bec06f048e30fff4f178c67849f222bc2304100112369d670f0da11713cd008872cef055647ffa2c6c0b8823c5460b8307c1836245402ba025bd226437d90df88dfb46e581ba01bae073c073381d09212c2efd0cb28bde03bc03e6c0fac07de0331233592250225d22141005091c855644138232c08cc05380f8709169220016c121cc2ef9478e879203ca03cbc179c9a482d6d048e5204890511b960dee037f01c380e7823bf049f237dd0df88dfb46e701ba01bae0dea073381d084844055645dfa14e0f89410050aac8bbf432ca12f012f604100ccda14e022ee062206572333d0c9076f2091c8df60394824f916ac08de05cf08efd16b68dff43740e5b8200a246d1556855645df22efd0cb0894e11e3a12f012f6079203ca03cbc17b40bce429c036591b2e86cc433c019e819ee0d6606c701b500da40d2706df0125947c80bba4f05017440cc0854411f1055e8ecd22e6917ec2aad1ffe8f2b45a702c590e40872147232372c1b9c06ea073b839fc1c3c06f9039f045dc3336848c4657230d811ee0c97431923c7d19bc0a970c510556429c1f3f9146015d046328eda0c1017c611bc43820aa8333e0aac8a8f046f23b7832c21981187e8dbb433c0d9f85cf04a68200a1559177e8fff51cca12c42d6c8692433c01b5018ce8c3611d008d050978097b050fa37990d127cfd15f61061511d0b0f8200a12390aac88cb0da58287c112e800e0802848e51c3a209c1196046603bc2391831085f18da58245d1bdc86f946e581ba80e640e4602d48418458b43ffd46ea8678036a0319d186c23414200a1559177e84bc04bd8287c12de089709bc213e5375c1bc208028bbf4349036ec468284bc04bd025ec0f34091b424722aad0aac865847ffa287c12de089709bc28cf11bbe86f04378a457119bc0dcb06e701ba0129c0554033021c441c3c06f8024b2151009f284f8461b02b1818ce848c436b223dc12b4067c078fa14141ad40f1a454b855e8fc1a32882ab2287c12de88ae0af80b4e161f0556432ca287c26f0a32146efa188918d42efd0cb28c2f030c01864dd5c246d155686d64e93a19f01ad406c91175855e848da2aad0d6806c60364015793f2e2eea0aac8659450f84de144728ddf42e70372cf01c246d0aac8bbe432c214e814ee0ede03c903e3c0920065c1117078211acc8d674f64a19e00cf40d960f48a2fa8143e096f044b87d980f7284710535a003832c28bc833042ef919de8cfa433c033ec1a740d9b04e5218085e74246d155686584339019c40abc9d2944a38bba82002246d094008d7022e0205d114e10aa12368aab45df219611ffe8c674633217d8430e89ce4338819c80d3c8bba467b9f9985df23ffd1a7406d402732180863342aad0cb08fff432d01970455e0c67436a236a91b568678033d033dc19de0692069b81ac01aee06be06bf836181b2c06d906dd81a580d3c16b604e7213993f2c8aae40cb0aab45df219611ffe8c37066b83358179c8d9646cba1b311b368678033d033dc19f60d2b069d035980d620d27067d0273909cc96b61027855e832c23ffd3d922286461fa78200c480d9f4fb78660832c21dd81e5e07de065ba27f8547893e85df23ffd179c9fa306cb2319d0cf088120aac8bbf42ba089d02134a25142f90287c12de05a9112d937882ab22efd09620a1f044b816a426f08ddf437821bc51b960dce0374037281bec0732070f01be00e440b164587a7d090c0a0ac6111485f186efa1bc51b9606e8039901c880be28b1643028b0f910d0bbb87ffa363d3d8c1b261ffe85de4e678363d18ce867a03680c3f848da2aad0cb08fff466b019b018ce86d64e8d219f01ad406c90faf055e88a5072082ab2287c12de089702d484de1165e9d690de10b5f43992372c3964155909620a1f02d4880889bc418840bf027de3de210020cf4362e12368aab432c23ffd0cc09a41433883398128e117c18cd0ae70b05065847ffa17440ba41b824e8d019e018ce8d9f3ad10bbf432ca31bc0c722d7a1b1ca1f733e310610b150f5e434506710c510b9b433c0d8a868724518cc94367c61fc4578830c2d3c112e22fe0d7286ba433c033dc370406c80bbd0aab452f0296c3dc419e019de68f2169c2c5a091c8556432ca29f81ecc8f564ccda28690f4c15594390853843cf21a546e5870e85dfa196543be21a6430c819880fb88b4e36fb055647dda3dbd0f608a1a05a7015d0434aa1d046e5837381bdc07200373037dcd09c1c180e24868e177e872a073302d580be2864016bd048e42ab23bf90efc8a1a10d2a372c0e1c09f742b2086c80a1089bb4383238391c1e8dce037401ba81bee0702037b21a8824721c491c4c8e2746e701ba00dd40df706f583818127c848109612199434507050388826ec284410053e7e90614399239a91b960dd706f703758a11415590ac80acf0f37a37d91bee8dfa46e5837380dd4070e038301c481c3609f704dd8276c0a0a3d3e177c8fff42fb030dc139c9f7c433c0d3a820021559177c865847ffa12e009720977074b83b2c0f220f27079701e641e6c0f3702f2027391a748d3b434f219e00cf40cf70368836ec1aac06c803302177917748669030f016f00a2c0f16478da16f80ef88a6b10aa2313c1e54896f3de105d00c51040045df2196119ac2149425c83cd8139c86604fb78d3a85df21961423a04e6469d234ed0d3c8d3e433c019e819ee067c067781a481a7e06d106dd8351c0da006c80348019810c680761077b01e700fa007d903f083f180bc20bc61076a5e1808008aab440ba8480211c8a9b0da6062882e6083f5098030fe0800891b4555a2ef90cb0860204ff883e4139c8d3a469da19e00cf40692069b834fc1aee06be0368836ec1a8e06d00314219810bc220fd08472153012ae04aa026a210a5075c246d0b9809460fb70c3f85df217d84188863403b083bd80f3807d003ec81f841f8c20e80787a78a1074c2cd9163c2c5e171480f60800891b506088344092c85cc025088350187e84c0106ca213c3c6484854e5306b082002205d19de8678034718a88368219e81a3c82360800869246932349d0cf0067a067b81a380d620cf60f190205d106c62a2177c96ba0cb10cf70d99091b44ab812a00b7c090f4f548bbb841b0817820022aad177c86d446d5236ad0dac8678033d033dc0cf80cef034601a481a6e06b006bb81af81afe0d8606cb01b641b760d16034b0347c0d3c06c904e721399213404b904bf07ffc403220840ff70813d41148bc60787a82351536054c0bc304d4848da1259094262a212369b8244aba063846d2205d130c658a123685564483080f10b7820461032a1db81dd60eef03bd012483c041fa34260826180ed08ed6453582a2c08e2096f050f81908147c8e2a4715a372c1b9c0e7f071d11899027a17600800891b4555a2ef90cb086604dc122e5c1536054c0255012a0162e05aa10282178009a88429059b1fc88f5e8bbe82002246d17748957024b278c8102e8836020d04a4831a01d841dec079c03e801f640fc20fc60f14080ac2ab4246d0aac8bbb42ef2255c3c04202a431a01d841dec079c03e801f640fc20fc60f140171012de7d6e0aac9b824fd1a1304130c0768476b22a2d0034377d0de28dcb0374037281bec06f80391014e0d09c10011236855645df2203c1d7e0806048f824983c040bce4260826180e9c87514545823683150074844b7829ac17147b5a0b52091a4230a785c37c42aad0cb08cba033803398153c054e054d02eed3fca1fee3fe7161d2ef70bbe4ff402f390c0809a63fd30400448da2318118e04851d8d05be3f95040045df21780ff141001120c1fde026a210140852084f3f930bbe430202698fe7c100520b2046046efa1bc51b9606e806fb01be0091893c1047d082b82002246d3f9488c7046505ba823d016a82dd4246d153e89570fb0216a816f606460b750400448da2aad177c84b90cf882f3917748d9646cba1b311b3685cc033c019e819ee0cfb069d01ab81acc06980693833e809cc855e424b27958102e8426042784ac820022ef90da88dab433c033dc1b2c069e05e7212e44e741ad00abc89471737091b4555a2ef90cb08fff45e7267c4186e0c67436a21b590cf0067c0349035a80abc866c02a2059bc5dd42aad0cb08fff435a036ac0abc8cd718cf0bbe432c236581b7606604f0427a450d6885f6067b81a784e742ef9228e7d760cf036ee1ffe89ce427a21a7913b48cf704ff036ac633410011a2c0d563deb0aab44bf8150028b4246d3e06095717770aab4fad0fff8fa91f3f869d035981b3e06d404e72157918ce89e7187f04014247241850e648e6747352372c0dd00dd706f701bf01bac091a4246211c011bc68d60ae8684e3d022eee133c291a0802848e45dfa79a83e1c091a4246211c011bc082b447b1f1c85dfa37b90df48dcb06eb81cc81cfe0e7e08bb832b92a9e064a0be3048e46efa1bc51b9606e806fb01be0337824fa0ad48548199f0dee4b131f0e849f237d90df88dfb46e581ba01bae073c073381d0822ee0caf4320031f8f82c2efd1bdc86fa4f11a372c1bae0640063f01cc83cda17c6133e7b2a1ffe8d8e436421b250cf00cf7033e01b440d3c06d602732319913fe18a20bac12c20a2c8a2e441b046c833c0cef84331dcb82ab2287c0b5019ea4830a3098223c84562af70afb105706fc43740399c3c7a757e08008d8e4364a19e00cf80d2f0344012b1116c8424348f05164517220d8262411c40c84786a15568d3b434f219e819ee0d5e035a1e408200213990830272a3cac205e1ffe8d6746b5219e80cf806d0036b030fc633c28a85454213c40bc59b8200415c040bc2f39180e06040b75091b424b21a491a4e8d2a4ef2a19e019ee0cfb036a01b840d9806e038410bbe4eb58fff8487217792ce0347e11de243a08d428ae0b5474561556852e3d39065847ffa1af81b760660431302e982ce4100112368aab45df212e812ee079003cb012590a9808eb0a450fff4f0425a18947c11a440bc1559192c0551047f0a578200a1559177e8a1b04eba275909ac09ab37830d8e4f2b8b6f86fb093e848da2aad16fe0531064da36d91b6e8678067b81a480d900bbb42ef22e9c0b98125a091c9a0e0aad0659473f01d08ebec15593cce2efe088411721b948dd64efba48ad1b960dd7033b032380e780e6a3a7905d005bd015e83ca485b646c7219e06c34130009842a2a14b405400abd0b7a34b50bbf46e52373d1bac8dcb03740375c0e7807410735045dc3c7a0cae4efba32bd191c74ee3a2e1cf21514157a0dd006fc127d1046177f065943992399d1b9606e8039e01d0422ee1e30199f0dca105704d104cf8a9f86478cab8f05859288539bf18dd08aab82ab214e00aac8a6f1df70556429c0f0f8321011c412348dee437d2372c1bae0e7f073f11968555a25fcedf468f045bc28f9123499f41c5706e80de3040145dfa2b6c0adc0f4643da23e190b129dee4723a375c70bc59fc6d54363cdd4c292c2994246d15568658429d029d82af439fc667c134809a02a7e10de13921b960729073f82d5822ee05ae4657a6ef072d419651b948dcf46e581ba00e7807410667a45dcedb41559143676fe1bdc86fa46e58375c1cfe0e7e08bb8cab87ffa1a493bb4065847ffa1a491a548678067d81b500dc077360cf00c3b22dd0bbb45d31c9f833c0dc7832c23ffd1b2c86cc433c033dc0da80dbe063321898330410d840bc6930139c9aa604c30a8a8d2609ce846f091a8200a123911960466048b8ec784d509d682a009ea830485f18241048c82df0bbb83200b5a85531da784eba67cc27c431f8657c1bc53a7486e8026b19eb847d048c85dfa196518de1bcf47b7a19591356073e481b09d6849f25dec089422ee0b5267aa3ac84de208028bbf482402c590b1485f1457582bf8415c2ef90cb08fff46cf81b500c648be63ad11bd31c8d16864eb3836590d988d9b433c033dc19f60d0e0693833e8eb2c2efd0cb2872047232372c0dd40732073f81cf80be28ccf48bb832386574372c73fc18841b9c05780320124182472196514f60a7e03d0a7590396089ab04eb26e40282c307818342f3a1b9c1c9a19ac30fe2d0c950d34791d4b116f06f14e9d270e50dd004d833d70bbf46fb21bf139ca8dcb037401c201cce09d744eb2263886c42aad0968089f0ea521b510cf00cef0349068f0372a1172371a8dbb46df219e019ee0d8e067b06e8034781172112e6eee1bec9ce546e5826ac880c32bd0c8017c6177e8ddf4378a372c0dd007320385074a82f8c173833742e7c5dd42eed174c0ba73a3505fc46e707368e8b8dee84c709d786c503638e90c36a90dac867a033e0362c0d920b9b17750e2f438c2372c1b9c071c03a01189836a2733d0cf06e0a1b9638be08e4129a3a1a2aae0aac8538046f02469094c8def46e70dfe823b012b116de854c0c8d0aab4852032790ab86e3639d885a8044b873f0170c1bcf02c52412015f470ca080287204390a372c1b9c0dca038603878105684c63987076e0775977b8555a3ffd189c054e140d0fb707cb85dec9bc416a4230c246d358e19622ef6432e08028df6437e2372c0dd0070806e79bc285df23ffd186e1c1718cf07c903ea0432c3e9419610da89ccf433c02e5c1b7619822d6c2eee0a2428ae0da886d6433c019f00d2406c90b5b05de87ffa2e5c187605de4b3906308247215590cb2845802d4011850ac804f8453f04ee823c04ac82ab215a42ef68caa4dde8df685df22e9819ce8c0616751ca845c31bcf8555a3ffd157616b64e510c6682e89bb28e4782e18e0b419e0347423bc0cf0068e121d137c0d25130e17771bba05dda1779174e6eca15568bbe47ffa2aec2d6c863246332349d17cc0cf703660bce8225093e84ab05008200a12390aac865942e401728199c1c66438421c251c2c9c2d46e5837380dd40dca038601c440dd80e1e039f020ad089004c6045f222ed0ad2056102b2013e109dc8bbf43108165038648422426b01421181c0cae45ab8caa8200a2aad177e8fff44eba275937e2115242630303c0c14060907b5a20ad0a140dca43732373d1b960dce037401c380e780728070d02d1809dc0fb742d20313c112e055647ffa22ed0962056902b2032b909f485bc061b018c90dac85d0033e16698200a377d0de28dcb0374037280e146f0a177e915202f8a275d22001cca080287084384a1c291b960dce0374037281c3c06f10415a1120098c6f52177c865847ffa18c90c4c0c4a033026ec8179c8be719b5040142ab22efd37f8082b46e52372c1bbe0708039e0275d13ac91524304832b90ad208971177065847ffa34fc1a940dbb027601981189c1406189c1982091c865942240131813ae87094df72373814f40a7e070f04f884eba275909ac454a0802870843852372c0dd00dca06fb01bc4de9437291b9e8dd646e581ba01bae073c03a0839a8177e86594915a45dc0c920c8f0657a17c50c7c333e377e155a0dd41cfa1056977b022408bb8200a2efd0cb28c6f031c01ec10cac873c439f2372c0dd40dca070b05b28415c20ad099217c613ee856411770dcb0e790dce1cf5177b1177065847ffa36390d928678033e036ec0dac6e8e1236865845cb81730d284373870f413e9157c283e0b526df60bfc339e0ba02eea0aac89aa02a8027593720141a0c648c3b0cc10a8713d5091b47ffa3199371a8599037022ee919f6094606950496823e048c82002246d113c089f333b0b9a177511000e2309d74321099b85df219611ffe8c664633a31280c4c6912123685de42508488850787b6848da19610d240dbb0c0984968555a15591ffe9a4b443f86d2915960566055f86d2c1e1c89670dae011242ef21a590ae5a5d6408c087dc444d822b80f6c8c4f02ba06d641ffe8b0f458b215e4182e0c664b4786d48200a103036a685bc044b85de41ebc87dc4d021a5a844b0696435d48401421606b7d22e411820b7c696a0a70155a357c0f0e4d9b25ad90d248d2746952225c0cf00cf7067d83d790da806cc037005a9133f60c1733d51ac808b9096f0aad0b870d999aac841d08178200a12390aac896f02248225835d21b20082c820ad20bc8dcb06fb024f920f088f60378a12310dd01be20aac856002880143811740f4b43db26c55182e0574162d05110a490aab4b6221b511b548dab436b219e00cf40cf7033e035381aae0d47034f035a835d68dcb06f702469091888ea0d7ca25fc0a800a5e04e5213d113f4157a155685110d790591d152e099e052d85228555a211811f40f8b454b8267814b654ba35be0574161f0401424721c811c8c8dcb0375037281bec06f90870882b8200a1239175e0dca06fb01c000e60082b449f2216c0afc0afb05d704b08d1e233bd19ec8cfa433c033dc19f606d406df0366cb524211c45b417480ba2694208028aeb041d82c5912348e46437506f98555a259c355c9aac4d59a65841e96977b46fb2372c0e4066960ae8177b46fb2372c1c96661234d81aaa044b8f5e82a084a4822486a40354c1a5d1e970aab45df219611ffe85300cb8219e01a740d66036a0273909cc8c674633217d80c04061e04f382f390abc86cc43391a03848da123915568556460b8225834ba0f4b429805a191b2c86cc433c033dc33488b8603550349c0e408e464d2ca372c0dd4056806fb01cf8195e893e463b01908129c07be424b225fc0a82046a0a330897022483d7934ba0f4b4d26233bd19ec8cfa433c033dc19f606d406df0366ccad415590a201a59334b05d017770401439021c891b9606e806e5037d80de21078105704964330234a919f61b8226c8100233ec9a07345f0496480486cc84170817862583138179c8c370cc105200a25091b432c21a481b761981092d04004218010d040bc1659162c872646e707218870082b86e58e4b8873177b82002219c10be205e0ae805964725a1c991b960dce06e5037d80de00def03908684c1e1c977b0230a10010aac99a44cd28305c1e96886a02188205d143e050e0677a5b1c7af412390aac8b870587a683112d404b6127d040142462246910b650860ce4157a0aac8acb02b31a008cf68556867b836f8330419c4330411850de08dce03931796829c19ea82ab2287c0a200f5e4cad0f4b8cef9796848d237386f7c38791b9c1c261b1c867806cb05a18ccd4658414de3d2e0e14275a0aac8b8a04b7841ccb6bc36390d928678033e036581b7606d62d49048e42ab2392d0e4c8dcb06e7037d80de00def039085dec08c28acb02870287c0a2007b647af23d2d3376894e049f267110cf00d960b4306708cb841b5033745b1215568530052f03c390f7c8b8a0237091a8cdc2305ccd2425682464246d091c8aab4b6221b510cf006920cb8212590a600a5b049f83c391f16893e45c5023dc2464243d09522eee185c057405c30b168200a275d13ac898f04d7082b824b2110040bc5b4c2ab42ef91ffe86c84364a33dc0cf8069e036b198a85df23ffd1a1e8689467b833ec0d3c0dae02732273918ce8c664301017d85e742ca9172c05be0bbd05d40cc1068932e90400448da36590d988d9b433c033dc19f60d0e0693833e8116e845c422082218b3bc1001177c8cef06cb036ec2d488dab467b81a78139c84e6426001304102e89a6179d0d8e4364a19e00cf80d9606dd81b582d0c5a920aac8fff45a38169016940b4b02d301f71314c177b0ca603d79143e5de613bc04004555a1559177c8fff4bbca2b2c0a1c051003db23d2d32588ab7055d05ad90d248d27433c033dc1a740d46036605a18313084c004e52273909a0082e05e7230e84f7410051236848e4c6405d642fdc19110c3fa10580980082b46e521b991b960dce06f70392c0e5017a2022f216852b96894e025705e8cc59c125908d212220802891b424722aad1ffe8c5e062f85e552d0c87e943f42105809800d9646cba1b311ffc082b433c019e819ee07fe06e5235181acc0d4b069381af01ff60dcb02c603fe81c0e0fcf43fe013301fee0fcb47fb01fe80ff207f807f783fb80fec0fea07f301fc01fbc0fdb0c6781179113608af0bc2224f909c4093f07e3a12590fd48a9b07eb81579140c84f20fc9091b4555a21fc2b9689ee44a702a1824b4123908ac0afb02d02393d1b960ddf06f701c8008bc8896049f225382fdc18b7460b815d02c44246d302484c00c5383c3910d409ce469d234f90cf0067c034901a40092c846902df0488847b17a38200a37d91bee86fc46e5837380dd00e4b03940373c2ea2082b422b02bec2d04100115568bbe47ffa12c812cc0559055d05ad9202a869246932349d133e0678033d033dc1a740d4b03660139913948847026084330503c1001091c8aab432c23ffd2fdc17dc4c0905d643070889b045d022bc127c893f0c2e0205d202a8cef433ca33d915360678033d033dc1acc06d406a5836f80abc8a870330231380c6289e6140d091b4555a19611ffe899f021883c39308e09ca4b4b834e90cf0069206a5036ec092c9784454d831380abc8a870cc1040144bf025fc0f7c846e0c1d2372c1b94082b4575816590844915d1c9d0dee05c3891a8200a123908bc84490ae5a20ad129c0dca43732372c1b9c0dee039401685173e04ae0c13210c4bd24100115568658440ba405519de8cf64543019e019ee068006b3036381b7c086f42af216f80a9c05dc45cd066082002246d091c8aab432c23ffd108c0456057d8205d0b408cef467b2393d0cf00cf706e5835181acc06d40693836f81bbe045e443f82258127c894e024b22a180abc854e0330218780c6289fe09ed0aab42980297814b60f0e47c5a2e282fc08456057d823e80b40848c48778e4f8200a59991bdc97561bdf04004200a123915568bbe432c23ffd2f42081744230267c2eb204e6469d234ed1a7c8678033d019f00d240d4a06cb036ec1a0c0d47034805ec810568449022f222bc2f08893e431705aa4189c093f05e721981088a04c1054389ee8247237290dcc8dcb06e7037b81c9607280bd10168508bc95cb425705e181e1c8b87091908ba2f2d0bbe4677a33e90cf00cfb069d0366c139c84e64260813405e7415d02cb43ffd182e0c5e062f81fa50fd08ffe03ff03fec1ff407fc07fb83fd80ff4174f2ef308ee02df090f848da12391556889b04578281d127c8a9b049f8496824725db02ab412390aac976a422b02bec0b408e4f43942372c1b9c0ddf06fb840b112d6096e127d04014247215592eb2102c44b5825b82b96093e46fb21bf11b9606e807258373c0b2c8aeb1057040146efa1bc11b960dce06e501c9810568aeb022485968200210050aac8acf0565814380a2007b647a5a5a191b2c8d9743662366d0cf0067a067b833ec1a740d66067f8352c1a4e06bc067d05ad80b18081747e7a2118133e07f903fc03fbc1fdc07f60b8a820ad15d6044902cb2392d0e4c8dcb06e7037d80de00def039085bec08bc8b1642c42226c171405790787223b8215437290dcc8dcf46e5837380dd00dee038301bf0137407e643fa01fc80fe00fde07ed82aad2df616eb42980297814b60f0e45c5012312c8e246a0800891b424722aad108e04310503a3c39152e0a9b05c5012311f168496447b824fc49f42aad1f8e84e443f523f591fae07ec47ed01fb91fbe87f147f3a3fac1f9c89df0278015790fc884fe045d0fca8200a4164211020ae0ad032be13ec8ac709f30aab47ffa1424142c0a1707af23d2d098c275e15ec2c1e0a20155a0cf007b6436a03ffd18ce8c66461d01878177c865847ffa312c189c0bce433021b3119ee36fa12368aab42590259824b41a491a4e8d2a433c033dc19f606d4036601b80b5243ffd18960c4a03db211603ee42ef90cb08fff4633a31991874061e05e72189033042aad0a80097f02af235990d688678067b836580d3c1686139506781acd067806bb81af8162e2cde0cf0067a069f8351c13b413d2177c8fff460d945982ab2275d09d48a1b09bd067a1af70d8e46c7a19e00cf40d7706bd816302c941259089c205e261c365a12962d6e2cd8155a0dac867c0d930cf70d9105d2092d09ca442509ce854784fa82ab214404ebc1b245ddc19e01a94281e0802848c448d2591c2c5016560415a237c084007b84a8ea4f050b500df6458b2372c39042efd1b948dcf46eb2372c0dd00dd7039e01d041cd405f14aa7845dc195e86410f710401424721ef928fe3e2e0802848e45dfa196518de0638031d03dfd1f1c96370246251fc48d410050aac8dee46f7a1be91b960dce06eb837281c560e7e0415a32ad11be0aca1477162446f72372c0e6441860802891a4b0e020ad11be07b849e0a45cc830c37591bae0e6a20c30401448da2aad0cb08fff429d029d814ee053c03aa03aac1db60ede03c801e481f1e07c807cd83e781f3e049004938197028b01566460b855b40f408a170ae3857c114b607c04830a1cc91cce8e6a46e581ba01bae0dee28f9040145dfa57b02bb0123208028556447505768123484700415a373d0dd006fc09b081f012bb807b24287016a482cc267828da148a08028bbf46f7237bd1b960dce06e501cc80dd8082b42f8a11240bf00bef0ae484228200a4098247410051b9450860aac8fff4423056e02b728b4702d203e5908ac0afb0abda55fd0a1c15920f6510bc2b670aab452d81f0111f411de20c3040042ab22efd1ffe958e42870287c0f6487aa4ac9012312afe8dee437c22bec0b0c0dcb037403e590e6406f10627817c508bc8c6642f9021fc0da89144027a219e009800cef102f08ea047d01f01133c54ba091c957b42c3055fd11ec106143992399d1b9606e806ef837b80df808bb481b891a8246221791bdc8dcb1bb7040145dfa417908c08dcb0378a1cc80dd005f1437c01c8817de048c442d8b0f82ab2144021ae8732488f2372c0b52417a0aac95254423055800f40851022690aab45dfa3ffd142e154903e0223e809188dee437d2372c1bae0732073f839f82a9e17c609a043ea0cb291770657a32b90c7c0648199f0aab47ffa296c2a4c048c448d223a808d0153d460d8307c0c2054de0aac952e44cf01ec90a1c05a920e70bbe45e7236590cf006aa06d7818f008e20a2e0f73040042912355d0d588678033d034e80cf24dfe29362efe08028bbf4a79844780be2950b0415a16a484444f3c2782937a06fb237dd1b960dce0390038fc15fe162608008bbe426901344179c881746cda33ec67d437290dcc8dcf482ca372c1b9c06e802d4037b80e40073c071f81d0409188bbf4915a45dc195e85fa02c4a2dd857fc19d062bc1ba00e8245de0800840142ab214240a1c0a1f0288015a00f6487aa43d02527509a0099f04cf01f0129a014b544df8535410568416040ba33bd0cf0068206a301b5009e8904b088b0bbf46eb251e41bae0e6a0be304004200a2ef91ffe8c1f08c8a1380179c867806cba366d1a8c067a067d813d113d48d4b067d021fc18b608174503210580b52089b0415a429822f41005177e94aa420b020ad1b948dd646e58375c0e400e6a2893040045df2205d19de8cfa433c033ec0d000d3a06cd821bc179c84c1139d0bbf4a4aa37b90df28dcb037501cc81c8c51260802848e42462246911d414860a36814880f8088f7046f024f90df886e806e794218200a123915568a5b052f01f010f7288f702370237c81241bf01bac13c11057065946e52373d24568dcb0374019200e7807410667a18f8657c439849f41001177c8fff46aba1ab11ab48678033d033dc1a740d97034301a9821b805004280a1149108e0c4b02732307c5e741559177e84ce0a10050bc2890850e0288026e90e0a870646e5837380e400e66082405f18555a2efd1ffe935d088f01e810be28a170a04a296c14bc07c043dca50d11bdc86fa46e58375c1cfe0e7e28290401424622469149e08df2459142d088f10618200a15590a1c051004dd21c150e0c8dcb06e7037b80dcc091a4238082b8200a2efd10b4048c46f721be51b9606ea0399039180be2906120910aab47ffa4d740f408a170a04a29780f72906108bb81904657c100515568bbe45dfa3ffd27408c17060d8307c179c8d9646cba366d0cf0067a067d835981a9606ac067d0157912ce078145c504ed827bc885a0217012311bdc86f9437d2372c0dd40dd70399039fc1c8c0e7e02f8a45dc0b1285fa195f040145dfa44780be293bc49e9820ad1b94922b46e58293c9dbc422115de05a809bda37b90df286fa46e581ba81bae0e3e073f839181cfc117702c4a32b9192c2bfe091c848c448d223dc11b624fa0f8089bb429121c1511d447761bdc12320800840145dfa1824245613a50415a10582110881742d403e5921b807b2426d01f0108f2148a136c107343d9216a021b83e5a26de078149bea377d0de28dcb0374037281bec0e3e039901be00e444e42139484f448b68d3b883082e1c0802848e45dfa12311234885a0415a4221084008db02d401625127c860a023e0aff827324d884e5416a4958419e036a411c048d423ec0b8412320b52089708c30fff46250312c1f2c87b242d401160230410011556896702af235990d688678067b833bc0d3c04e64218821a840bc106040bc12390918891a447b909684df04a08185c04014555a2efd250e131e499504cbc0f72933308100275d216207084384a38591b960dce0375037280e640e7f071581cf80be2919202f901e05255c052e0415a1f0113541177032081ec9195491694293020ec28f44ca109900dcb06ef92b28555a297c14b4078148ee07c085dfa2f3c91e43728247884014555a13240990082b43dca26b814b41f02177e92fc095184bf912fc130d46efa1bc51b9606e80399039fc1cf605f148bb82fd88cac19e06c742aad216212ae08d3045480f0287aa44b3815791ace867a02d48351c08c2887f09e91020081a92b18555a2efd0be412e508100275d0e10919306e581e051b94073204b384a310be2855e42d4013581acc8f9643d9219e01a94437208028bbf47ffa25f8259e8ddf4378a372c0dd00dca039901c880be284d80305020ad098c042103d52162118740b4721ff04014555a2efd216212b2426b026bc09b0060903d921f0122d2841e0415a37291b9e8dcb037401cf00e821177065722e280f0289670477815790a4490f21acd1296177f05a92519128c45c3905985df226ac217807b24230243e80b500bce47cb245b06cbc19e86a5c1001177c8bfa026b026bc179c87b243e02365d0cf4068506a581ab08f6416a40be2914c251904c804c7817c509b020ae1ad48c67433e06d68200a118108c288570224882b8200a123915568556493d8fff8200a12391556855647ffa305c24cc850a050b01ec90f5489ab026b04548204009d7438421c251b960dce06e5037d81c3c082b4224022ed115c050422a911b303d92100515568bbe45dfa3ffd0c981212491e22f3c0be41191433c01b380da8061245fd849000f02852e052f81f010f7289ae026401904204009d7481a842c40e12882b43192373815de0c36039b05fc8555a464c23b810df13af04014555a2efd2448078148c982e2823b811e344eba1f0109b00609052d01ee5131e082b46e52373d1b9606e8039e01d0422ee32ba08028aab45dfa14b814be07c043dca26b8135e05f14399239a91b960dd703840375813ae898f10570aab45df2476917cc0be702fa047d80f02896702af235991ace8678033d035281a8e0d56086e0140113d4051607cb2226c0f5487b942d40262c204011820800919308ee0275d0f8091e8433c01a101a940d57086e014010a44884b08a50d460355027a80a2c10e50f55040145dfa46990be2885a0399243bc246426b8135e469a15569191433c035181acc06ce02af2259c0f0291bf48522365d0cf4068506a581ab021b8050047cb2226c0b50046046efa40811b96097e0399113185df2184917f40bfb02ff046990a0289ae035321f0119ee0d5a148d0aab44d5026ac09ac07c048d301e0512ce052e02af235990cf00d5722e3040145dfa464c171409d7488f017c509920bf60415a37291b9e8dcb037401cf00e821177195f0b86195f044809f10b8a22670b8722670bbe46a503658179c8bfb05ff85018219021ac40bc45dc2b542ef91ffe8d6646b3a19e00cf40d9606830351c179c8445061d04f6836b215790cf835aa127c88ae21f10556432ca33b80cec333e2042399e1b96377e213e89aa047787c0836a0c67833d0d47833d0352c8724180031443ffd11768461444d814011a948678036a03199169e0c4f1f2d06e81ccf06e81bb5048e42ab2377d0de08dcb06e7037d81c3c093e454784f88200a2efd098c098e0415a17c51bac8dd71cd50dcb0e650402088b06f108c30bce433c0d96833d0d5685df23ffd1a8c8d47433c019e81b2c0daa05e7231990c0443ea19de86780d0104f444f5230f8222c275921d0444a0832111608008aab45dfa3ffd0a1410dc02802140508a48c5b0425827a80f54898e04c5817c50f7289af088107c08200a12390e648e6747352372c0dd00dd706ef837b80df80dd6220d0401424721c210e148e1646e581ba00dd40dca06fb01bc40df2082b424622469107643e614b4148a0e10275a1b961c221ffe89ea4633a351d0cf436aa21dc3ffe11b64272091c855646fb01c44127c8aa60a0b06781aaf091a43992372c6f74312c18cc8501436a219e06a54372c388c1c2120888dcb1bed098b0f7304ce04d5843703d94123111ec24fa0f808a5a026407b98555a3ffd0a140c4f0a0304d80be30bbf430b018502f8c1001177c85844583a43280c02081742b88bce86258bce85a7902c85df23ffd19de8cfa433c033ec0d7206d406cd82c1d18cc8c67430082fac5e743ffd11560456085921ec91f2c8d4a4627819e00da8319a113642b61ffe8b4702d2040b07cb43ffd1156045603d923e59189e281a1356275a1bbe8dcb1b950bbe47ffa18300c1c2f3a115c24fa099c09aa029107c0849f2256845dc246d0cb085c605c70bba846f093e8555a2ef9179c860204e5a139914bc262a12368658432f032f824b42efd0bf013320802907d048d21be10df286e8037501bc41c8c0461441f0b168200a20ec0840046148318b1682472118508c088960455093e8200a41a0091886f8437ca1ba00dd406f10723011810858162a08028856042d811810b1486f14374072285dfa30a8184c17c608028ddf06f70118110ac12321b948dcf46e581ba01bbe0dee037e012311234848e4230a11811294095a127d0fff45a5030f8633c16a415d42c5a18560c270be30401424721c291c2c86e8037501bc40df2048c448d2215811ec08bb44a5093e83750e1685dfa37291bac8dcb06eb81c201cd409d7461585f18200a123908c08461422b022bc089208960415a24f91b9e86e80df90bbf46efa1bc51b9606e8039901c2813ae84e84303018582f8c100112368f9b03eb01f7880641005091c887a043d88bb840ba125919ec8cf71a4f091b43d503d6c24b4100112368cef03490205d1f4e125a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19757 23852 == pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19757 23852 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124)) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 87, 97, 106, 128, 136, 145, 201, 205, 213, 249] := by
    by_contra hno
    have : (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b42 b43 b48 b53 b64 b68 b72 b100 b102 b106 b124

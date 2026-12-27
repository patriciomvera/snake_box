import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112224777) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573461) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258023)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 57730333745221) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625469003)))) (.fork (.fork (leaf 59928551710733) (leaf 59929625468997)) (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 1695823)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364581849158054887438)) (.fork (leaf 131405666967751) (.fork (leaf 113813078204559) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 135804250415303) (leaf 135804116164807)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385)))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 141304358985975) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4276563))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4424133))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 136351656640566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16643981427) (leaf 37716295688)) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))) (.fork (.fork (leaf 38656098346) (leaf 39461732434)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42820592185) (leaf 43625996859)) (.fork (leaf 44431401533) (.fork (leaf 5505687) (leaf 45907976769)))) (.fork (.fork (leaf 5685933) (.fork (leaf 5767863) (leaf 5849793))) (.fork (leaf 5931723) (.fork (leaf 6013653) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b30ed9821cc3fd60ceb0ecd8c2a616ba1f9305318318c2d8627298bee8eca6104609529594c5f7418461d9c9194c298c3d720c1b0ed985e2a4a531ea11de04e4a616ba1dcb0fe5890a42d6617b30f8c87dac143617dd05118318a44531715058c890a417a934298ad4834a248531dcb0be585acc3b661f6b0bc58f324197137c993a48306a4f9316b30ee54ef2676a21dca95e4c31241216084b0f64859e42d220cf904988792c13660af290e4c5acc115609ab0bc6834b24d9316b304d98212c3c9622c98b3c833e279930b5d044188a2269930c790fdc82d141a7128c984d987aaa61931ec90fa8826027e933ff10fb54bd263cd62ff105b549d263b66089a9da4c76cc1ad52b49865c85c843d7123498f4a820127a930cc5063c4b526186a17929aa4c5acc12960c849ca4c2e345293179b05fd4c5265f62352090a4c30046d020a489724c2acc130136498fc48318417b6179b0fad4c9261802175d149082ac42f3616db0bc38296c127a1fdb0ffd85ef43f121fa10f464ee2610a630710bc982e4c11c60a130b694d62610020b5d056c833642fba09811f44c5bac5d1308730fd94da263c6608a29344c296c3f8e30709544c2dc42ee23a809144c5a0c2fb93c89852487e2410921df106b8834a251130bdb0fc44c22619720cf91f84caac417152f0985f8834a26e1316a518c882a4a761316b30ff54ac261012081d0fc448c2618da3d0986a885ac25a13086d1a84c20c4156125098fde824f272130801067482f543b9617cb0b59876cc1566178b0b5c8c82612c20ce104c04f0263d863ab11fe04d0262eba1ea3049e8250c2f0e179b04a34ffc62d661e6a97f8c5acc2f661f6b050d8984257e309b306a54cfc61ab6095a91f8c316410b22df1849e828e4168125f18fe58298c2f660a1a98f8c2e6c18b6179b052d85b1c3f8e3af1983882e4a55e334910fc44cbc61802175d1ab88287418f22551049e829643cfa0b4105cd8316c2f360a5b0b6387f1c66e330710bc948dc616820c5106944b5c614a20bf89ab8c28746aa12571867e85c1272e30d6105708260262e30b5d0ee582f2c2d6609b30fb585dcc3c9617dd042885b0c3df12c71850d8d1c617aa17b30fe54e1c61a5217d115484c1c610a608b30f9985b4a5f63228104234dec62eba093d13e88cec25763179b066d4cec61492175d049e8acc43f0e08470ee88216c14b6173104bd878ec3ca215f91e484eac673221ef89558c26cc3c9532b1842c831645a613cb19ec882d025963093d1a58c296c108d24b185248336c15b6179b042d828ec14f60d290f4a82fe276630be30bee4acc61802175d0bcc87e645a630b411a98c24f412b60d5b05234a4c618020a490f518297417721ebb04dd856ec2f36085b052d82e6c3eb60a3b0f3d85d6c2e7616db04438c74416821dd115e849f4619b63bd18bcd85e1a57a3173105588a3443ca20d510694829b42be20b2d06304c74618020a490f518297414a22e610b9885ac4144208310be8829b41a5215cd0f4a856a251a30a490b98821143ca22f518f2a834a26ea316db0b5849d462fba3b518b5987daa56a30ab30b59859ca46a30cf9057c87b0c10a135519788889424aa30c01052485e1c108e0a470bcd8296c1ab60cdb05ed878ec12b627909128c300414921ebb0add876ec2f360a5b0f2d82e6c147616db041d89e4616821f89042487f04752123918f5d821e27b230b9b16c8c5e6c3d753591857c8298c73231e4b14c8c26cc103531918b6585acc2e353e918694825e412761e5b043d4ea461ae222609548c292414761e7b1e48c34a43caa0b849a48c5e6c17b5249185118318c2e0a1feb0b598252a7e23179b0f3d4bc463d7636c11388c5e6c14753b11852485f643ba208790b988f7843ca21787042385e6c14b60bdb0f1d8b8463f1236118af8834a24c233d6105ae4e846184617dc9508c300419b616db1e4085e6c14b60b9b0bc387f6c2b763de10fc48212410f20c210bd082d0257c31ebb05dc4cf86138617a291f0c28e412793de18bae8590c1086093c92f0c200416ba170d05868d3842dfa0981043a85f724dc30b5d0bee82bf415261f1305b287d8a59c31fad1cc04d38616ba0ab30fd985acc10e60d2b0ff585bac161a0c63053185bf4157a17dc91b0c7fac18c53d6186318298c18460ac30bee4e5862fb2087894b0c5e6c1735316185ae85c0c190617dc9730c292414a21e210b98835c42fa20d289130c34a414d217309630c31243c3a1f929230c31243f2616530f2987b2240c30c490eef8587c3d9137a18b59834aa4f430c0118d0821243fb6083b052d8796c2db608070b5882084171931a1860087f0414422ea18b588f484171926a1852485ac4156209511150c57441a513ca1860089c843f121fdb041d8296c3cb616db040382ac417421d8c9390c30042b421fa11990c2ac43b1a3d218b6d8b48614b61ffa9a90c5d7418861783049e4a48618020cdb05ed82ac42b421f889b10c2e6c18b6179b052d8336c17b61e3b1610c7e2410920a490b5882ac413520a6906944ff062b5a1ec305314df0618da167505c64ef063b5a0d8306864cf061802175d1fa085e6c17360a3b0bc382d046d820c791f60c290c3f06093c9b60c3004149215bb0edd8296c3cb616db041d87e24109215a10af885cc413520d289fa0c300417b61ebb0fc4831e417721f830bd08850416812d418bf8820e43f120bb9041d8796c3b7521418bae82e6c12b6179b06ad87aec148e0c790521824f278830c0105cd85eec3cf60b410f3c858e43ba20b849fc0c59442ee208490bae82f6c2fb6179b042d85e1c2eb6093d06ba8788273030c01052482ac42d620bd10fe88da062ca209511d40c2d041a520c5b1140c296c3c753c818bae8336c2db6179b052d85e1c2b760c7905dc8200c2c86093c9380c5d7410a60b43046185fe4145d3d0186008292412220d110b984e4063b660b0a9480c5d741736165b04ad85e6c3cb60d5b0fbd85dec148e09c5049e82ef42e4934018400831241566090b04c08357c3d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15bb05a085e6c14b60a51051d85b6c4ac93ed593d482d025dab0c010bae883543cf217bb0fdd88b562f360a5b0f5d8316c108e0c79146ac2d0414b2093c906ac300456620c7910a08f20413760b41042d8294414f62d558502878d42e6125558bae8214c12fe35e50ba18793c614a3e65063f82dfc2efe1f7f122a8ba543bce2d949a2ac5e1c12792455860085d7410a61ea30ada876d42f6a1f9f0ac682fec2f361e870fa38da243ed92d958f518f05416ee0aa304678acc43e8e2d91063c4ba5618020a49042987a8c176217b1043887a5c2cfe0d7f0fff85ffc17fe1dff0aff827fc3dfe16ff1c8a8345c3bd2084905ed85e6c3d0e1f471b44833b2722b0c49063a823342e520c89053f8359411fe0b97067f82e6415fe1e7e9e0ac30042eba2015050c8586413ee170f1df24805618ea08cd0f888cf943f9d27e58bcd85b1a77cb0c7916c88aa4267cb2b311f2c48f96185e1ecf1b92834da6bcb272518b285e3c1a9e098f0fa787a9c152e084f0b3b87a3c118a38e51172c21942fca15e5049b8c9942b1d38e586008da943b1e0c55048987e1463e21e7b04bd82d042f36085b05288336c2c7625659b7485cc272cb0c750f888233262cb30a511328f99610ca1de505f287b943ede0c771932c59c41911226597d28e19416ee159705d38ee9270cb3c051b5287e5c19ee0c671dd24be963e5e3c051b5285bba774b0c0110d2856bc119e2b31063c8850413760b41042d82944514921a59e028da94454a0ace9b52c3124608a17290bf685994191122a59598831e4608a09bb0f888216c514b0a7b17d44c296168a1f4504674fc963bca0ce50f9b4dc963bd232f09392c5d742c7a1e3d060b87f5c624a0b4e9692c200411a22fc49292c7e4c724b1e6b1492c5acc56f131258400824b45b8a08d1066887a742c5a2bc5134285a6c13361d9b0b59876cc10e60cf30b55856cc3e162fc584c08dbe4119a0ac105984af1618921f93044e8ef627b8b08730f854b716198a39c51342497162fb20b409ce2c200418020c4905ae85a6c3d36099b0acd8766c2d6609b30ed985ecc10e6088b061585aac3fd608f306a5856cc19d60a4b0f858218c62c20b3d0f6187efc2fba0a2f053c82f9419fa2d8504ce858b43d922f8504908280415a209af182287c44590a0b410bcc8f5246cb22fa89822c31d411992045856a85d5413492f858400826042da21d910b82823342eaa1dc10f544b6161892089d0fd487b22730b0b5d0f8182a0c2fba3e858675876cc13362685977c87e4a750b080104688dbe4130208e105984b21617361f9b0bcd8216c18f6097b1042c20142faa1f849782c200416621ea90b84823043fc133058b598ede2460b0a2d0fa64f4162d361e9b04cd85acc13661db30ff5856ac19d6086304a68a7e24c0b0b090b8485994134a17550f544f01617b20c55043c88be42f093805840082d743e060a830bee87dac2dd616b30439833cc3f660931069887d046bf31e6104c0497e6189237d90fc94a7e679f20b5c98fcc24b418c521f98fc98fbe62d362ef98f4e8254a6df3080106248234419a23e98997cc83e43f2522f996c8879ea79f30d2d0431823f4167a17dc9c7cc33cc126128f98fc98c3e618c620f98b118254a7ef30c4906ae822a4131127798fc2826ba76f31f9315bcc5a6c12a533798f4682e342eea0b030631887243fd53979852482d0417360c5b0bcd8296c17b61e3b1d3ccbc243f112a7986008292417f608070bcd8796c17360a3b041d8b844168120798559856cc3f6616b30ed9821cc3fd6099b0b758c2a27b730801055985a6c130230a906908a76263730c010f3a87f045d730b8d042489ae6100e1e5b041d4aae65d5215b2995cc2d743f261765110c85acc3b161dcb0ff587ae42d720a63063185af43dfa08f90bee82f5419d60c3315ac4b4e62ce216249a9cc2fec4a73296105a04e4e616ba08e505f6884e62d260cbd04e14b8e63bea0b409b1cc79ac16d616b30bd987dac2d360a1b1dac4b0e618020bfb0ffd85e6c14b60b9b051d85b6c4d420b409becc26743d3a3bd98f648254c3e1608730ecd4f7666412080096ecc7b246bb339010675497663c4609529cecc7c942d8929d984988586c10e609f29f6cc31243f26090b0b4d8eb6666321ec8956cc20042cc21f6104c04f3663f9a0b8d04838216c2ff538d99b0882d0251b31e07186cc9c446dd120d9840085d8414c209809bacc5ba413d20d289daccc58461512b598ed98cd661336095291acc20cc12a53d59860082e6c190e1e8705a0879b43fe21df504764f9663ff20c791b2cc29ec10b609ba9d2cc79ac2d661f6b1e648da6278b31db305054b1662dea1f2d0ec68a524160d28598add821e260b30a1d0ef48fe667942246897ccc79ac16d627998b5985ecc3ed6169b050d8c2a27b330b7104244b66614d21f889accc5ea43d1125998600831e410f20859041c82d027d331ec90448826026d330b5d06b582dac3b6617b30bc58286c7e312c9985ae85bcc13e61db3043985e2c2c363f198b5c87ae414c60c630f7e8ac662d7a17dc998cc567412a5231984f9898627a330801062487dac19d616eb0b59876cc10e60cf3058587ecc4c330d310598832442d2230c8910cc200416ba0ab30fb585a6c61520c1b0ed985e2c3d7216b90b8c87c64130216d90bee4cfa6799230a891f4c7b2414e2098896f4c27d4195935e98624829242ea21fd10642834a42f2a0b290f644dba641d20a489374c29245ed20bd104fa832b4160e17070bcd8216c19b6163b1cc0883a63dd215e906944bda618020a4917348e6043dd215e910a4834a414761e3b0bcd8296c3c0e0c5b0fe68f9a63cea0b409734c300419b60adb0bcd8216c1736090705a08b1a63cea16510fe6491a61802362113d082d0260d30c010fe0830845f530c050b1a87fe24f531799063c4eea614c60c630b618d6a2475316b3067982cc25b5308310fc24d6a616ba1f9305118788c635317dd10d4c254c19d62ea98ed98266a6d530c490fb4823a43d912aa9848582c2c3e16) (ReplayFast.packedGroup 6 0x1de104864ce8e1586382291d1c7e4c148a2da384198348c12a617eb04d987a6a634716c50be24868e3fd60a1b0b5985ecc12160b6b1b5483572654716b31f6c48a8e69460d5d044e8dc8a69470b5d0f3582dac2d6617b30fb58286c624617dc9b91c312416ba1f931f6c85acc3fd631230bee833ac3b660b0b04cd8eb6262470a83056185e8a7c47089d1f6c4b88e149208530418821b42d621e3505fc82c5412f12c2384ef820c4115d242393f2828ea70470a8305314a08e3baa36a91d018318a7f870c010bae8acf45d9a372d05a0827b417361f9b062d8596c2f36085b052d8796c3d7609fb0f838231c2d8e1efb0b838261c3c7616070fe385a1c18f2087914668acc417321f990bac8580c18720b7d0f018240c7306214316a1c7ab42b5a08b10558835441a3e36e890a1c29246f062a4314418307c78860a5e9521c29242b3e1f3f1e21cc1c46dd2173106a8879443bf2084d0694832d41ad216ac9bc1c30b43d7e1ea3052e8a20c183e36e90b9882ac41aa238829cc1c29243d460a5d0b7b8c1c46dd217310558835443ca21df90426834a4196a0d690b568e20e3fda0a6c9441c214c76060d510b98822d46dd23a2d04c94ec0e1492085304268b18454060d530ba982654116636e9065a82d543cda0d690b3487bb24c0716b304054e80e7612090a9501cd7f4185a3dfd0ff28599c18ae0d1f17fe8a00e3d3a300392928800e1aba099d15e24bff63d460a5d0bb4833a415620cb7050e829b27bfb30710f718264a6bfb0a4904298e5f47dfa16671f3e87b9a7dfb08530f8f895f445fa0bd30b698e3f42e3d22fd85ae891f45efa17dd147e8e3f62d3a25ec947ec2abc187e0a4505618218a5efb21a90fc94ddf616ba1dd51b548218c18c60b0b059e876cc19d617dc92becd6f464f9397d85248214c18ae0ad71f3ec5b4c6dd225ed0b988217454fb1e5106944c9f63f2609531fde8766c7b8a36a8923ec7e4c70fb29250ff54a1f6187e1edf0436832b27f7b1f9304a987a6c136617eb179e85a74148a2f6d18de830fa6b7b085305e98788c165e16d298dec31243f2609530b4d87a6c2b3616b304d985ecc3cd60d4b0bf58292c1aba2f3d053c8af1410d21fa905824bcf610a60b2f069182f4c2da52b3d8600829242eba08530b0e83474163a171d056982f9c2bae0d0f064f82d7c3b7e082905a98c2743d7609bb0add876ec7b5a179b042d8296c3cb60cc305cd8576c2f761e7b067d82c1c3d0e175b053d8331c110e15c705a085d0414a21799045885cc43d5a1769045a820d43c6a1de905fc85edc12f2259d14b68b2741a7a21ed043e831f410da09ed04c98788417be0c71142e8a5743f86096d0b564a57610020b5d043185e8c13aa1f030bee87dac2dd616b304398202c3f66345d8b448262416420980942ec200416ba1feb060d85acc3b660ab30fb585cac130217dd06b087c0c11ea0b0c92cec5d743b861dcd1b36878843fb2084506018280c13261ee3049287bb43b4a1e08964ec7a8c14ba296d053687fb443d9309d860085d7418f2087914668acc42f321759061c8580c12061e030f5782d042fde0a450aca87e6c10b61ddb0b838261c2d5a0b3f04d68248c5fda0d510b1f8b1b410c61feb0b598212c1296282c97f6c5cc43bd21e090f764efb618020cdb0b6d85e6c14b60b9b0add8fb524bdb175d14b68bdb42c06087890f6c30042eba1fdd0fcc8850418f20b410add876ec7b5a0a51052d8796c10fa16db0ae385cc47edb08b50bc94bdb61802175d1b368a5b418f208790bcc8240c168216ad0fcd8216c2e0d296d8f51826ec7b5a085b0ba385f0a6cdb175d1598824f418f22d910bc3489b63fd60a2d04314b1b616ba0cc305618f6b418f2087914668acc42eb20c390f5782df42fde0a450aca8a8b27b5b0c010f5d826ec2b76179b042d8296c17360a7b0b6d82d0414a2179916aa4aab63f263cad0b598fbe2795b1eeb0ff5828b418c6398505c182f7c16fa20d49f96c7e4c5e5b20f904314dcb61802175d04298bb3416820b9b0bcd87aec118e16c7063c821e456620b990fcc8780c63e21d931d16c5d4c3dc52a2d8bee8d6a411d60ceb04d9876cc1a960c4b1416c29e42e09302d8fc98212c1296169b053c8254c3c46170495e6c7e4c3f1a1e4d045582aac2d6617b30ff58566c639b25d90431487363f1a16b304554bb3614920853052885e6418f209bb1fa68216c3c2a0b15053d82fe2719b15f905c24a33618f208790fec8acc27e9b0c010f5d856ec2f360a5b05cd828ec2db630349ea6c22d417252d4d85a08d53617360c5b04ad85e6c14b60d5b0b6387f1c148e224c9326cc58417da1f6b1ff883572449b175d04298c7c460e21613060985e4c609b093d1026c238c2da53f8d84008300418920a4905ae85d7410a6252506ae89a1413da169b0f4d8266c2b361d9b0b59826cc3b6617b30439833cc1016088b05458232c185616ab05d587fac3c3608f306a587b2c2b661dab06758292c3e1608630b368c58479921ec9066182cf43d860b290bee829e416fa0cfd0fbe8b4945f0a092105008348415a208a104cc895543c320b1505888230c5cea0d4f04c787d3c152e084f0f4788b94118a3965177a85e6c19b616c716ba88dd25deb0a49042987a8c14761f3b055d879ec3e8e0bc706948dba460e21e550b9882da42db61609052d824e4138e08451b4482e4a46eb0cdb063d8b5525aeb175d0afc85cc4116a36e90bc9878ec3cfa2cb0973ac3004149230a51f328a2d412820bb10bd8821c42c521e97051b8565c536a179b05ed87aec2f120879063c8345c17b20b990fcb82e5c2ec620450b328b4e2536b175d042987a1c2f0e0bc70676824f460e20c130fcc85b4c18f208e30edd85e4c716b1e5b0ae34a2d61802175d1b1a856d43b6a1f9f0faf8573c2b1a0bfb0ffd8301c2f360a5b06ad828ec2db60bbb1b74831e42bf217309b1ac30045faa17bf0b17820fc56623c81063c87aec2f360b9b051d8c0d6168236e9052885cc25fab0c01176a82f7c3b9e2b31063c885043d76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d147dc7f6410f130fb85ec821e241f7175d0f5d8b0ac2f3616131a2a4edee3c06093c95bdc5d7414761e3b069d85e6c14b60d5b0b638211c104e2ff290bdc2d742fba0b830fb585acc3dd53a7b8fce834a254f7292b06ae85a743d3a099d04f68db2c7d0a31610f27833146f7609be97ddc5ccc2da537bb85f285afc157e0c010bae8214c61760a190f0c825dc13ee212b063c8304c3d7609bb0edd85e6c10b61e5b05e3829ec2b8e16d31838826542f2609d30bfc4c2ee14920b5d04298c0ec3c2a0b1504b38595c143e1ecf0f0f8854c6aa63acb1f1d82df42fba0b3d13654f8ee1802343b0ed0877d42b4208790f5d85e6c190e1e871bf14d0ee18022b3111ad8850476e5303b8600829242eba0853118d8cd6c2b6a1db50bda87d9c16ae1f9f0620830f42b1a0bfb0ffd8301c2f360a5b06ad828ec15761e8705e385b6c2bf60bbb1b7487db460e2087904898304c1a7216d304ca832d41b0a1e5510154cd6e3bce2d5a91adc31e46cb20bf896adc275c3d460a5d10a98d54c68b627f31d65822bc6dd2372d055885f6414da08791e2dc221c14b615ba9a2dc300416ba08531f8d8ea6c1b021799063c87aec3b76179b0f2d82f1c2b8e30710bc9887e42d661feb043182cf42fba0b7d1b368da6e11c60c130b694ea6e18920a490fc98254c3b3608730f8587b2416520d290600857445a993f1b86008b0ac63e20c79043c85e643b420b40918dc300416ba175d0ae78569c3d2e1dcf1aa68adac2ea2201b1615831e410f21da105a08296476f216b30ff58218c167a17dd05be88caa403709e304898584c159e349306008312416ba1f93044587fac10c60b3d0bee8254c11fa0cfd0f4d8266c2b361d9b1e82826cc3b6617b30439829cc1a961ecb0ad98292c3e160a790f6487c146d5608cf0ee882d0256d70c01062482d743f2627f31a558233c13c609130b0982b3c43f216b3044587fac10c60b3d0bee8254c11fa0cfd0f4d8266c3b3609b30ed9821cc14e61ecb0ad5856cc3e162b730f64858b4129a0b291b5582d042fb208790f5d85e6c2f761e7915484daae10020c0106c085d0447ca09810b7889814134134ab96158c7c418f20879060085d747d0a27f3046787f642fb20b41052c88cae127a3d2b8bc38834c2f3608b30b6382e4a52571e9d0b2e8c00a42570c010bae828642c3209f70b878223c2d1e17b905f28b0ae3d7632930edd490ae2db63d93052d87f6450b1202b86948ff2e6dd21e510b984df2e18020a490f28834a41476163b0f1d85e6c10b60a5b0f5d825ec18b60b410bec8e3342f7136cb8f6189b2e512608629d65c7e4c600609ed14928312414920b5d0fc9831cc11161feb04318330c167a17dd04a982df419fa1f7d0f4d8266c3b3609b30ed9821cc2d3a099d0b2e87b2c2b5615b30f8589fcc56e61ec904a68593416522d8b0bdf82e7c2b5e0d2916d987e6418f21ebb1ed685e6c3bea17d9050487d6c18c12d8b8400829244e160b2f0f57834a46dd23fc305048248413022f0b0bcd82f6c3d761f89063c821e4166e0d19041c829c42f82260504974bc2e190e1e6d14da49c2e2eba08530f518b6cc3f320c790f5d876ec1776179b0f2d8356c3cf61f4705e38571c180e31b3180587d4c11462aad0efa85f642b1a08450b3e8b522601730710bc98238c5da52ff3849e8c1c4472527f38fc985a743d3a2bc5149282d743f2616ab0ff58fa4c167a17dd04a9833f43d36159b04d985ecc1a9615ab05258adcc14f2162d0f82493ce2eba0cdb0b6d85e6c14b6178705e38271c7712093c9db9c294416812b739fc68d78a66e70c6d182c48dce6aa623089eb9cc58479921f4e9ab9c30042eba37c105c687634127a1e7505fa82d026ce7179b0f43499ce3b861f99063c8d9642ff122738b09824f278e715f5049e4b1ce799238b30fb5833ac2dd616b30ed9821cc19e60b0b0fd98c2ca776716d318388204c172523b384688dbe45e092db38bae824f46cda2b930bc34a6ce750a380498d9c292410a60915058a85e3c173e35531fe185f6410f222f905c24b2ce15061f030bee492ce10b609069c59cf3247d122ad89859cbe4c1a6120b39e648793a7e6725d305ae4bcce16ba0cd51b548242c1a16170b0b59826cc2f661feb06a58292c6efa0a7912b8484ce1802175d049e8d9b42f0e08470bcd8296c3d760c7b05fd8231c2d8e1fbb0fe3831e410f20979183882e6410c217930ac6876343b9a0bcd0f7182654100925d38af587fac10c60b3d04e14874e2d6615eb04e14bb4e2eba085306ae827b441a6093d0fcc831e43d761dbb0bcd8796c178e15c711a94834e10a61787042385e6c14b616c70fe388d4a66a709c3043148d4e60e23d538b698304c172535538b6d8f64c77da0a5b051c8a16242a7175d051d878ec44c6179b052d87aec108e0c79043c87e6447c1345385748c7e43fd616b305598242c55b22f939b7c82cc26f270d5112b249e4e1476226315c9c5e6c2fb2239091c9c584c17253d938bae8336c2db6179b052d85e1c2b763de3049e4fa4e16ba226d043187d3418461f3d0bee4ca4e2f361e5b05e38571c75e134938b59887e24927080113f182d7251271e9d123e4c24e16ba08650bf282f942dca15e50f5b8313c3dde0c6f1eec85ae43d720ad9064c85f7252270b5d147c8298c18c6169b0f4d8588c184616b304d985f742e360b1b065e87c4c2d261e650ff14c04e3d420ab89009c5f441a520b29064e4df8e3cda08ec93f1c248c3e0a0d2d0efe87a8419e93de38fcc831e25bc71fe304494d78e53f20c6292f1cd58c3fa2266304368ad8c2d6215e91db18f38c7cc61d8d1be087bd46cd93ce3860082fec2ff6179b042d82e6c2f760a7b05a085e645c4537638f1187e5411093b639eb18292256c70a4906a8879447ac7163f068f834a26ac70b3f0b8f830fc13be31639b7488c2242c70c6d0b584f98e6cc61fed04ef4d98e3fda26638f6f82f7c3c3e32639b748b38244c70c01051d878ec2f360a5b0f5d8316c7da930638fb4823a419d234010b59859cc1a56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20cf0b5c4b33e3d2a0d289a67c2d742fba23370fb58874c14c520cf840082d74153215bd129482602769f0a490be8825541a521e95065a4b53e13661deb04e14953e6a4208471dcb8296c3c7622269f27cccdc18912e4f925982b6a6c9f170d058687a84178209809927cb79c1001224f862483574409e09491bc383274179609b304354813e6b1e16b317c7c5a6c6f1f0c490fc98254c7db20833051985aa458e20c629ac7c2d746e1e1f929cc7cc63c531f16b314474c63e721e3b7890c7c200416ba16b50f5a833743c1a0b2b0b95826cc3b661deb060d8f59a491f3a590b708b83a511f0b5d0af587fac2e36213905314dc3e3b1615eb0ff58298c18c609c3041985af412a62ab919034e43e3f2608330fe98318c6f920a929707c20043cd63a590b598afda541f0c010bae8336c15b6179b042d82e6c2f761787053d82d0412f2093d05a8859643b862fa895fbc2d845c9133f79a908763247ef083306914f7de19e63b51164c4d7de67e20b4092fbc7eb41aa20cb094fbccc141a5531f784b2829943b5d3ef78b598762c2d7136f78bcd831ea4def0abb0f3d824e4108932f785ae85af43d723ed71a7bc5acc3b1524f785ae8c6a43f2528f78ed9833aa61ef1feb0b598b1844aee33769bbbc200416620d310f608af9a66ef1ebf1dbc48dde18da3d77842485ac46aef36470fed495de14661f929cbbc2ac43b1a31491b74485de16ba16791a3b85f743bfa16d9155b831243d92373704548859a68ef0801062482d743eba15bd04de87764112617010f5082a843d923bc10454832242fd92db786008d88415620cdb0b6d85e6c14b60a3b0fed8dade3f123c890bf882d02556f08010624857b41a1a176305e08260414ea09b10ed882d34781208250ecc4dcde10020981044c87d8c670d3337843487672466f080105ae87fac183616b30ed987dac2f1617dd0bf487ae25c6f0c4905ae82b0c14c61feb040d8306c143616b304d9876cc2f6608ab04e587aac2f161fcb0fc687ae417aa15bd064c8333419520c9496ebc22ec18f60d5905024e75e2f36085b051d85cec68513ed785ae87e4c3ed6169b04a98de1c4e4e17cb0b5e876cc2f161eb8926bc2d744ea23856946bc5acc2d3530d785ae87e4c58c233570bee82b0c14c627271c3e4cd5e3f261f6b067585acc3b661dcb04cd8de1c12a53157858c8855e2e2a1fc49f2bc5d7417b63c971a4385e6c177a0c870f4385e1c127a17f5122bc79b415d938578ec58772c2bd61feb0f5c82f5414c608f904e14ee5e18020a490bc38211c148e179b052d8356c17b61e3b04ad8865e10921f8905f887fc44d2f3d1706944ea5e2be20c3105b44ca5e18022a8905244f25e2eba0bdb061d85e6c1ab6178705e38771c60e20b931dc48784c12793b17842487e243fe22a171e8bc35c416812d1791738342a6a2f0a49066d85b6c2f360a5b051d87f6c7b320d289b0bc2b8c12792617865a826542da52a1786008292417e21ff106948c05c168124178631878b4161928178f6282e92602f0a3b069d8adec2f360d5b04ba8e51a77cf3027049e4af9e1942098099f3c312447cf1fa906984f79e2d660ab296f3c2d84680d35e78462821b460b235210bc18954417a232489773ca59c2e1936e784368790c60b13ae7840082f043b3132e786358767245cf09b305358767259cf1e3b052d8211c5b8e21529473c2004198209989073c7f14104a15c104cc4dd9e100216b90660832e256cf2b2706944cd9e2d661fab064e4f59e13860a6296b3c79e42f0935678695879ac3c1a296786a68357262cf0aa104c04859e13e20c889f33c318416812e678f7887a926ccf2b4904004999e4b4e1f69047487afc78cd22678b598242a78cf1f1f10334b19e3f6a09809a33cd71c6a412467842487e242ee230678ff882d0240cf2c610af387b5c6f4f0c490f648242c3e1616b3043987fac3b363f2c9ad3cb2cc16b925a78f5f8aa9a734f0d5d1da48282a634f0a8904c48599413e12ea78432857942eee3aa78b3885f12554f2c611e134ca9e2cca2ca69153cf5cc3dca1f6e9653c200418920b5d0ff48306415ee090f0f648765415e20aa49393cde1c799225f09593c244c14aa16090fd24f49e1802175d05a2831e410f21fd90bec8a352424f367305fd4f89e18ea0a0104f84d89e14760d289313c35ec19f61ec50ed24c89e2bce38269113cdd6414913c278f8f8d09a584f0a1d0aef4d09e2bce2bc71c13c797c3dae29869813c214c3b8e08271dd94bf1e15220b309be3caf1c530d27c786ad8291c6a412bc79ee387e4a678f0c6511e3c5c5417a93dc79e23879aa5b8f3ec10bae4d71e10a61787042385e6c14b616c70fe38c1c4498e16d29363c2e6c16813ac7860085d7467820c7906c08290c4aa2093c9263c304c2b2538c7992382b32518f2f4914c34c31e6aa220c79cb08a3327e8f0b270ef285a9a6e8f08770bf2821fa768f0bdb061d85e6c1ab60bc70ee38cdc26a8f2a4704244951e55b20d309ca3c2fec2d8e08270ac68c1c42eda0b929b23c296c2db5264786038356c17752a47929c82f6a648f28c9040d4891e3e3e09529e23c5acc16d6169b0bd98286c5e59284784048ac2412260bdb0bcd8da1a6f0f0c490fc982054182a0bd499c3c224c2fd9238785e385b4a7b0f175d0bc38791c127a15f506814a61e590e160f1c034861e3d360aa504d987b2a6d0f0c870f43879b419d92a8784898b0aa650f3c8704dd48a1e168a30fa9e43c216c11f52c878b078b41a690f0bdb061d85e6c1ab60bc70ee38c1c42b252f0792a88f7826e0f1f93048587c2c2d6608730ff58766c61f12d078f4e87e4c420e095313088ec242d3521078fc987dac19d616b30ed987fac133630f89903c20043d720cb90b908d01e2dc209809203cf7643d71380785818e6147ff620079f428f3227ff70b5d153d8588c184609a31001887ec3f2621a918b04b7ee18020a4905d885ec42f120d1698fdcc5842fd921fb90bd87cf476f216b30b558597446092afb8bae82f6c1076179b0f2d85e1c3b76) (ReplayFast.packedGroup 6 0x97105008770415ea090caa50c2a0cf14164a185ea828cc3b3978a186248e0146b4e1f6b0475833ac2dd63d190b59826cc3b6608730679857ac3fd60a6b058587ecc166229b30fd4831243d921e911daf8cd4aba430c4f0fc78d69a9a43168304418360c3fbe08e705fb85d5c535d69218418897da92430a9505cc85c92a24315ed174f584863d123f790bd487b22bc431e45195c8e27a9c4322271bff5d8862f5a56218b7a87632cc430c01301087adc196e09b71aa6831b49842179b05fd9f086171a1d8d3610c79d45c714c218bae85e1c178e307128808571c3cb6080705c6876342cea3c72b010d38042d7e7dc10bdf82e7c127e083f0fb7831b43bd23b972c8082f6c1076179b0f2d82e6c100e3572bee0c5d7410a669c10637835bc2f5e354d0ef49d004772e5a00b4e0c292410a648c1068e82c742c7e0bdf0ef485d748582179b05ed82fec45fe37c10fcd8256c10b60d5b04c38291cf18142c18bae82e6c3d0e1787117f820ec3cb608071be09e306127a16130afa87db291830a490429909043f9208d3068f8787c3bd2175d36a085e6c17360c870f438761c2f0e22ff0f36820ec3cb608072d208df0412796d418bae82f6c17f616c70fc488bfc3f36165b04ad8216c3cb60d5b04c382e1c2d0e0a470f3696904127a16750571856342eda1d92ad20c29742c2615f50fb6876342f5a0c5ca120d52042eb97c419d3d85b4ab8830a490bae8584c14720903061c87db415da1e690f045a1061802175d042987a8c13720859062c82d04127a080d0b09876343eda3d870bd682ccc2d456b81860085d74eb0265011838822cc178e20d30bcd87aec79fd7581860085d742d8e26ff0ae35e606106208b0acc0c5f943bca1f4ea4c0c300414920911058887a9c3f4e15a70fa282e64152a235aab40c5d74116a17351113828ec3c76179b052d87aec2d8e0847063c821e417263e1f0bc95d2063cfa093caa40dfc04116a2227051d878ec1a76179b052d8356c2d8e084710ff5fc06a80230711eff980042eba0bdb0b638dffc2f261e3b069d82b8c19c60a5b06ad8211c77cd7d01862d89a247bfd6d019838984029a0324df116f5d4062f2624231113594062f26211f28805e40612b60b40ac80c7e2410920bf10ff88ca5aa2033eff0bae5840610a60b930bc98304c19c616d2a700c2924145216291bbf59806772e354d3a009680617b60c3b1da385e6c1ab60bc70ee38c1c4b8030b930609930062c26304cba00cec5c1801540185e387f1c104e179b052d8356c17b60c5b069d8dffac003179b051d85e1c69fe37ff8600829243f1208490bb882dc471b13dff8bae82e6c12b6179b06ad85b1c148e21ff94cf85e4a7dff0b930bc98584c6c2d26ff8bcd8796c2f0e1dbb1e7f48bfe48ce0c009e7fc31e447e208789a7fc30ec1ab6259e9c7fc7d3c3f7e093f045f8331454222ce09bbfc7f5c172e0a3716fd82f6c1876179b06ad85e1c4b3d257f85ae82cf4117a0af898bfc200416ba17e9040c8240446a1267f844a85a4419f12a7f84008312416ba16810f40826c42b6217dd0b448980c3ed5207f8bdd879ec5acd2fbf85ed820ec2f361e5b05cd876ec4b3123bf8593828742c2d2dbf85ae85f741386177d04314a6fe122e0a1d061b486fe19b616db0bcd8296c173617870add8f49a657f21531aa98dba473012cbf979f832dc2f6e09370adb834dc136e355316704bcfe143a1f4f045f856bc2c5e17bf05cf824fc48562ce09a9fca3ec5b65253f842987aec2b76179b052d82f1c2bf63071130b498fe447e1feb10d185acc7c45223f8fc98298c18c60ac311778208c12a6169b04cd85acc3b661e1b0b8d833ac4dc12bdf862487e4c3f561e6b0ff58357418c60833064e8254c2c921e9b04cd826cc3b660a6b06758a44c3b3922df841f8207418ed2cdf9b7485ac269bf2c270edb4937e183a1fed0f5b4a37e183a1db6986fc2004189208910b948260411420a889dafc31243f2608330fd4876727abf080106248f17c3fd60c1b0b59876cc17e63ed9050585cac2c9208a9058682a242d4209f09e2fc31243f260c6314f7820cc12a6169b0f4d85acc13660d2b0fd5829ac482e0c9d0b24876727b3f170d055e8298a6b3f2e1f063c4967e2eba3b4714cfc338c15c63be690cfc2d9418ca2b1e974fc2d74631e16b30ff585c6c14c60c630b4982a4c197a0afd11774e27e631e398f1c8785acc539e30d6978fc7e4c2d36302d1d8fc7e5412a52b1f851b8f25c3f2d231f862487a4467ce1ec89a8fc31241552174d064e4a47e2d820980988fc24f4423f0ce310694f87e3cfa3b7a970fc31641872093c930fc200418923d1917f78c2a42d36099b0ecd85acc3b6608730679856cc3e16261897f7c200418921feb0b0d85acc10e60ab3048588c625bdf37a105864d7be3f2625ef9d948318a73df08e11afc4a7be16ba1f9305318318c674622ef041185bf412a628d71ab348bbe3f260833127b4b3be10020c490ff58586c2d66087305598242c13e62a6e9bb7c27d417a233209db7c2b0c4e512b6f9b338260266df38c7053148dbe16ba1f93133782b0c2fba095304118318c103609b30f558de3c1199266f85318c91c19992a6f8598896bc1a61226f85078bd24575d2c6f852482e345d420bfb0ffd879442f360a5b051d85b6c1a523baf8fe882ac2575f298705074cebe10020c491c598951c166225af97e387a44619129af85ae85e7c40c235d90bee4babe3f26095304e185a6c2d6615ea9957c298c3fd60a1b0b5985ecc3f96247d05ca82f543e2a3ed89f97c5d746a5e179b063d82fec140a0b8d0f4687ef42bea34089a97c5d74140e1787062687f3479b2090706838216c1ab617fb0b3d87a34140a15f512844b0be10a60bc70b138beea705f0b5d14e787ae42d7a34ce9fe7c5bd45f9f17ad0f464df3e2f36238693e7c8d643f253bcf841987e4a579f34f704854cf3e3fd60c1b0b59876cc1566178b0b9588b3a539f0b5d0ec587fac7d9f16b90f7e8318a6d9f0b5d1b548a08c12161efd1f7b48b3e640e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d5f0f8082b7413ba7b60ab24d6924e491664985ef85efc3c860d4ead24c577c3c9e1e4304df5c926113e748904f687c2411127849055f826fc12be16bf0f07981242bbd78498f488227416621ea90579826cc191560499aa6877bc2eba091316159b6243fba2b7b05248793c13ae1de70f37830e41a526b810b0487cd4e9e227e532805b6262eba1e4f04eb8779c3cde0a3f0b0788a1cd70272090b5787d143b261e230fe785b1c3d8e15c717f785e6c10b61e5b04318321c3d0e17870fa38591c100e0cc30f36824f4d082167506be5d22610020b5d2bf891c243fd20819068787c3c15ba09dd0547829dc11ee0bf70ff68244c585622873458835da8e130c4905ae87e4cb8e220d906ae82acc3e3a0aa90b4e820cc2d660cf30f7587fac12620c63043185d44167a0b83066182df4157e16bf04df8577c3fda56092004859daac131def04eb8257c3cde091339048779cc41172098bae82b8c623d620985248214c3b2616c70f6385e6c10b60a3b05e38289c1a5230710b69829543ba61e350b049f3c280130c010bae828642c320cf7154387ee2afe30801062482d743f26577106ae82aa41152089d041982cc419e60af30b79827cc2d6609b30ed9821cc17e6094b0b45877ac141609eb0b0d82a2418c6086304f882cf417060cfd0f8082804114209c30acc83214579172f1aeb8877b413c27f70a178c5cac2e197cf18524828ec3e760b6906945d3c614920a3b067d834a414aa1fa4ac78c7aec3b76179b0f2d82f1c2b8e307104c95fdc61892577106ae9edc415520b30abb8c2004b8e21f0122b05edc616ba0cf30f7985acc2f660b6b1dbc823742dba4e60aeb8c2d743f2678710b6e827743eba66711c9287e4c1aba08891492833cc3fd60b310b4887a445d5e4e7185ae8218c2efa0a62b338c31243f260aa91dbc8254c2d66099b0679876cc166215b3106c571c63cd60b6b0b5985ecc15661ef3106c9f042f0e31ebf05ae87e4cad620add1c9282d749f62247d31589044418c54fb1862482224c3625bb1055488ea476f15bb1a4d88318c3fd6081b060d8586c2d6609b30ed9821cc1566090b06358322c12e609f30ece88eccbc2149b185ae82cf448fa0862b0d8ccc143f260cf32f088254c125a76b1917387a6aad63160f127b59ac62c1e5f30a358c7aec1376179b042d835ec11f609c5249058ac618920d5d13e782aa476f21e9b0b59826cc19e60a6b0498824b43b3968b18f1185c14129616b30f7587fac17060c62af98decc4e6621ebf31985dcc6100209810ecc82a8411717b318f35982442d660ab3106c5ccc63bda09e13e8858cc616ba47d1106c87b842ec20ab30ad982ecc3f6616b30ed985ecc10e60cf305458592c11961dcb061585aac3fd61e1b0625832ac13361f4b0b7595f44872227cf043182cf418ea5431281887a44113a08cd134287e32a86316710f8a82f543f2609530bb182e542d8a0824a818c56647e661691044a899fc12620bd50f02859e2afa30bed18b08ba7a8fa30c49218882fb488a25ed1055987acc2b6616b304d9876cc19e6080b0ee585fcc14d6099b0598978442d221e910b94832a4ec221d9d197c8fccabda30c490fc99b644af220cf3057985bcc3de609f30b59826cc3b6617b3043982fcc1096094b05a585b2c2b961e2b0455826ac18d61f6b0b4d8322c2d160ccb051587aac3bd6091b04f587f2c2c363cc9372892d4419121f293ec882f5296a30801062482d743f260d092f489fa44158a175506548225412a608330fe987a7410c61f8d059e82e0c5b7e0cfd046685a947c4d6e5184008312416ba1f93045485aa4113a3b79064497a4417aa761105ca87e54186609f1043182804167a159915e48b6fa88a35b9136c895e44d0a30cf304f985acc10e60c6b0b4d8586cbf2328f9063193e463f2608330ece55e4618920b312c4885ca419115b918559856cc972316b30ed987facc723099b21c8c9f3c18c57d91851989a143b396d91862487e4c10160a0b0b59876cc12160c6b0b7985f2c16625e1106548dbe4c9417e91b94882f52bd230b5d0fc987c5417aa3b7905ca830cc2d8a0863041282cf42ec57291840087e4c3d5208910b4887a4414660981053c85e343b3a08a10b7896842b1230801059897844112208a104c05824610020c490f35835ac16d616b30ed985ecc15660a0b0f7982cc4bc2208910b948260411420c88a188da844fa230c4906ae8fde415520a0b0598876cc2de54511862487e4c13123f790f94826b4c94151118b32835943b5d4111859e8218afc2333190fc957846175a0d30b708c22e473b217c4bb08c200419120bd5045082e5413e15a11924982152d4231e6b05b585acc2f660ab30f799f04618920d3105988c37c155239a6aa08c2ea43ea2291f05445e046b1c24de10f35825ac1ad60b6b0b59826cc3b6617b30559878ac3ed61df3050585cac3de60d31059898f84b5420af71ad358f8610020c4904a49ed843e0230dea6f0c200418920d5d34f082524f6c21f013c505a78618921f93317082bdc3e920a531ad387dac11d616b304d9833cc3f560a6b0598832743b3a351f052694b86185a2666b170c31243d921fa90698833cc15e616f30b59826cc3b660bf332b05638612160d0b0b59826cc19e61fab0f3587fac14d60d310598835746a3e086304968ed7af6c30c490b24915841aba0aa90598833cc15e616f30b59826cc3b660bf30485995863c565c60a2b0c31243cd60d6b05b585acc3b6617b305f98282c3de60b310b948c69a9cc30c4906ae9fe842d660bf30485878aca8c20aa9059882bcc2de609b30ed9971863be60a2b050585cace34154618624891843f520d31057985bcc13661db30ef98282c2e565aa0bfd0c312419e61fab0ff5834c416621fa905548d47c48c2086304968b45ae74335a70fb5823ac19d616b304d9876cc2be6080b0615834ac3cd617f3049582c2c1aba71a1840083124b5421649044e822a47ef20a890b32827c4140216a1053a82432b5430801062487b242f52099d0f4482a241aca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d790b5f9ede29ef350993cf48767461ae505906355ede6149235210bc38211c2f360a5b066d878ec72ee5d798fe8834a2daf308e5392c535e6c4b20a48babcc30042eba1d8d05fd87fec100e0c070bcd8296c3cb60d5b051d82aec2f0e0bc70b6d8571c177636e91e938c1c41562087905c9876843c060d38b13cd10e410ca0935069a87f54e0f266b904f687fb4c43268793e5c90ae2d0f30b392ad49bf62e0f30a490fef85fdc3f3e0bdf067387d5c3c3e0bf7392c820fc17ca15e50b728313c18de1eef2964859c43e2a3dd9234c92c6413be1edf16708336c2f360a3b069485e743fa27cf10478832241016160b0b5985ecc3ed61f8b1e648c24acd73080105ae97ce417da42b90bf487fa4191e4ba93e5c50ae63d7e7258be5cc200416ba17e9060c824043e020a770f7285ddc2ce21f150be28332c13661e730605825ac88d15f398f5f9ace4f6714f39854782f9414ed57398bdf82f941a9d473994c38293af6731e4f05f2826fad6735139040082d742fd20c190547857942dca1777047b87c545d4e08cb066585acc13660bcb05ea82e5476f15139a9648f764d4720abf0b5f8227c13ae1de704df85b943bde469936ac834fad4730c010bae876d4143e1f5f0b6f857942dca086f0b7787c548d324b19254c510e6923216650f5f9ff62d0730c010bae8f52410f260398fcc85e645be17fd9bbec98864dfb3160f392c53f6613060cb8bbecd91642c1e72590b5f8257c113e0abf28ec52f662eba1ea304369d9a42dea0bfb060385e6c1ab60b9b058385e1c3e8e0bbb0f968f49c10f216030651547663c1e43593f6c50766530e093ebf6cc30041a7e09d70ef38793c2bbe09bf06628d534d7021e6f0f8a99d64d9b25cd906369f082f9b36c2105c657366530e0a3eb66cc5d7417f60807060385e6c3cb60d5b0aed8321c3d0e178705e38571c17761e6d18388f52410f25c413a4085e4aceb31f930f3585dac2d6608730b4d820aca6b30bd531acc2e5412a5435984eb8779c2bbe6d598b7a935661492175d042987a8c10da766905fd87fec2f360a5b051d8321c3d0e1f47302c85b6c1a5236e90f3685e743fa21f6d05588300c3c665698b92cc2fb48ed26da8b12cc2fec3ff6179b052d828ec2db60d291b748eebac8b3160f29648f764cd3246993bcc8577ae0b336e912fb541662d6629ceb02cc292414760b07069485e743fa20aacbbccc29243d460abf04af8275c2d7e1de704df834fc113e086d0b7a9d9a417f61ffb0bcd8296c14760b07064387a1c3e8e16db06948dba43cda179d0fe887db4155a0ab106098584cad331745065159a6617da5168a34cc801cbe320c630b119d8a295330c01052485d742b6a0bb50fb382d5c18be165f0ac6831b417f6179b3c4cc28ec160e0d29244cc7f44e133179d0456542663f265f190631820ccec515f1984008306c3b66178b0b5c8901c15b20cd9119b82a6413014b1985ae914642d661f6b308c8f324172a1e9d195c8e4245c6e0ad90bee514663f261dcb05ea828ccec514919a30c82afc113e7c18b08cc31ac3ed6169b0ece8f32451f20a1b187b8d1c2cc331e1f220c5186613da6219047287afca432160f28b454866ced27268b10cc577c84331fed04df5f0663f26416906299dda42c1e7fe90bb29efa28833083f0f778313c2fee1f9f067387d5c2fbe7de8a00cc244cdbd17fe9baf49efa2bfd356693b345bfa62eba08530ba187d0c2e7e086d162c5efa6137e1e4f04eb8779c3bde1e0f04af85afcfbd309131aa69b7a67a562c2b3c545d7a6a5923dd93cf4597a6984229490ec65e7a610020c490fc9828cc10665ce90b598202c15161d8b0ee587fac17aa0c630f9487c54112a3cc90b418322411d6773104d9828042fe609f0ae74c200418920bf30fb58f32418c60c1b050d876cc2f660a0b0bc587f2c2d720bd50f9483224154209f0a7b4c7e341199776985f682394ced3160f23b4c31243f267d6906ae8ba7c146616a918b08ef2417a97d698fc9879ac1ad60b6b0b59876cc2f661f6b044d8286c62c20a930be98318aa2d3098339649788282d35aa92fd482ce43d7e726904df5d9a610da5620ab34c2fec180e179b06ad82e6c2f0e0bbb3c545c9a617da08e536d48200412021f013c348ede42d6616730405911a62fc23f78bc34c79ac1ad616b30ed982fcc12e60a0b04f885f843d115fa9840082d74ab5243a904df82fb4db5217e90ff4829dc97530983065c8762cc75316b318c750ea611ca17650fa7576a661b20bfab6d4c7e4c11ca21a92be8556a616ba1f930eee8598c3cc6087f0ba782fb411ca0c930b8d8226c153616b30ed9821cc15660d6b0f058f7647ef15aa98b8987afc2d7e1e0f20549f2a43bce6ca8be54c3004fa52175cb654cd5343bde091316158f4ac13ae78a9860085d74198a3d493854c21e418720839146a502a6c2526b290aef8779cf65217652f1487c5c885208f6bd94c763c152e4428b594dcca42c1e5e28b994c5d941aca158eb194c28ec19f62b66be94c56d43b6a1f9f0b778563412260bfb19498201af253169b04cd85acc3b6608cb0ba58c68ac25315f7042785d94bc5356c90f079f0a29c53174505c25d8a63f2609530b4d8266c2d661db30ff5833ac799229cf05318cbdc49ed7c298aef879bc12be1de704eb85afc3bde4429848982924f7921d9336809c82415c617c70fe3857d456f6085b052d834a4130e0a870b048915af7930a49042985b1c138e179b052d828ec15760cfb064387a1c178e7ac90afd834a43cda3071063487e741ad21609159382bb42da615f50efa85a543c721745065a55b262ce21f1522648793af5930a49051d8da1c2c120d28b964cf764a5930ab30ad987ecc2d661db3043987fac133616eb1e6490e4289931f9304a985a6c133616b30ed98762c11961dcb0f0d856cc2e960bd51eec85b14dc220825064c85d8ab6930c89045282f5296931f933358821943eaa0ad5047285d942cca0d6539788314c17a656490ef682784a2921f0305419e042a293080105ae95dc41aba) (ReplayFast.packedGroup 6 0x9530fc955d5610020b5d29aa85fa43fd20af7048796994157153558fc99795458c2415505298767c3eca69e4baaac28ec2f360bdb0bc4515563cd61feb25f25655612160b0b0b59876cc3fd60ceb35f250556cd4a1f6504df57956f1ca4655043285f9458c262552a725195613ae4c55060e8b184c4aa54e50bb28a37ac4ab1f930529822dc2eca69e4b62ac570c3ba54c55bcca961542c3a0b0f054f85d7cdc2958558f8f9539412ca0a65055f830042eba1ea322ca835042c32091904fb8223c107a0a3d0fbb833dc9d2a0913040485e9419f60afb0bcd8216c128e16c70be38350cda014595844f97852f32b2c613f4a98654bc2a1ef7374a878dac32b1fe5374a832dafd2b0c9f0bdb9ba562eca54e4a74ac292410a674950b0e83474163a170f064f856fca9ca0a650bf78244c10120ced0f439a454130d7495860085d74d62a1619048c82a9c3dee09f705879539414ca0cf70489820242f4a0cfb057d85e6c10b60bdb0b1d8889c3f116b1585248214cdc2a1fe5048a83454153e1e9f2a728299419de091304049159419f60afb348ac5e6c10b60bdb0b6387e1c6a423d4d0fc45785612be6e15a3728b1843e3e54e504b282994e42a16bf0ef3995943cdd7215a7f28306c3b66172b144985a74c0ca0b0d0bba85afc3bce601518fb8244c10121de90b768abc43d0d60158ef7834fc3bd25fe5848982024b9494fe58fc98318cb7ca0ceb0ed9820cc66b15be58aef9af96e7ca4be59e2f83572e7cb1e6b146b93392c7cb79e521208d4842f0e08470bcd8296c17b61e3b22f2c889cf44979e584ad89f1cfa0169e585ae8de1c3b9617cb0fe585acc3b6617b30fb58fb5c2f160a1b1f6785f728dcb2c612e72822dc2eca37870ee585f2c2d661db3055991292b9cb54e50bb2876da99cb0b5d25d29b992a9cb1f933b1492a947db178e58624825241a9266a5043285d9412ca0a6504eb8a37cb6ca1db6a7b2c5e1c178e352119b859d962b261d9304598d19ab6cb0abf29b25ad96116a222712118564aa6cb0b5d0f078227c12be16bf0f378779ccaca59650aef595964a9e4240a2b2c244c10120ba4acb2d39943cd60b6b25d2945962d6617b30fb585a6c14366e659af785f729ccb0b5d06ae8f17c48fa42650fae96e92b4cb1d8b0bc585acc3b66169b060d90e4284cb5ea504118318c10360c1b10d1826cc3b66089d051585e2c2e56169d37d28257cc0cb0abf0ef78577c3bd22846b7d2c200416ba170d0586829d43bfa0bc1055c56e96974a6da506ae52e9616ba0d6b05b5876cc2f66172b050d8f67adb4b080105ae87a7478be1feb060d85acc3b661e2b0bc585cac2e1a0b0d0ade8c04c15e95ea585ae88bbc2fba0c631d8487daacd4b1f931d2c835745f1e76292552c5acc10662360a952c28ec178e7c411b435f296444e3b96ae52cf95cb2016ca58bc585cac3d7216b91b2782002894b0801050585e2c13121e890f5c85ae42b823166a052c312410163598af92c2ca496920b29313c5dc962f260b9306098813456f57b25859492d22b64b3b971ef05ac96772e2dc6a592c2f6c77a27d24a992cee5c6a9a74013e92c5d7417b6083b061d8ed1c2f361e5b06ad82f1c3b761dc718389c49618f208791f0f82e4a824b0c0111f885d72bc4b1e2d0f065b89610da3f98a712c5c8413017625840087c8415e96625840082b0414e97a259b5b83002b44b39ef04005a8963fda7d0135c05c8963d7615bb0bcd8296c147616db19315b096196a0a130b4a85b4aa84b1fed043685bd46a9a76692b349d5e2904b086906245c09672e20800a812c20043d12170d0b508b19abf8b1787042393f162f360a5b066d878ec64c547c5b13c82c0c3d7e4bc4b5e2c31b4c7894bc58aef8583ca38953c58bb2832e2c78b0c0106628f7842f0e0847052385e6c14b60d5b066d878ec12b636e924e2c5ac44d4276f8a8e2db5e4c4324c450bb299924818a50c52462831b4f58a1e430f275eb162d1e16df0fdf82e7c87520cc504218590c7bc255f90bc38211c3cea179b052d9781419b61e3b1b7489a82918b6245043697d12a18b0a970f21828da818b1e170f2187a9abe8b0a492aa285a3c2dbe1fbf05cf90ea4198a3de10bc38211c148e179b052d8356c19b61e3b04ad834a46dd26444aaa2c29242eba1e430bc18310c2f1e0b4f0b3b8213c127a17870fc38211c148e179b042d8296c1ab60cdb0b83878ec2c0e095b06948dba487096245b6228790c149e28c70b275b116e88a093ea622d2e14137d7445845f8bd2483b1644585589da143fa2162f045f8be6483b170458bae9a814abf21ffd0b7a877d4cc0a1dbd1f97878d446124785866d8b9a42f360a07062652e163c86178306219aa143c9d438584268293c113a458517a48593c10da16f5244c51616e30a1e8f3b42821b48e72164eb8c2cff042f221ec30ff58cdbc2d6608ab168387e32ed0b0c01046285ac415620a510ae882d02d50b52c91eec8e96465725a0526428275c157e1de72382532161492175d042987854162a09f7050f87a7c3d9e0d1f049e823141aa217870bcd831ec17f20805068c8330c46514705860085d74f40a0c6d3602856d43b6a0c010bae82ed42b9e0d513f028597c820a179b0f0387f3419860a630ff597c642d6679e9197350416f1320a48bf02c7a74ec515e05860082d0412b60d5b0523998162eba16bf049e5e81618be6c04ad02cb41c9ef16a05863687a3417f61ffb0bcd8296c147616db18b15b016e1f246f92b7c831b4bff2174504628233c2f9e0923234c8318c3fd616b3187b973a2bff30c01052485d742d7e093d0bc38211c148e55f90bcd8296c1ab61f0d0f3a8336c17f61e3b04ad8e5dc45420b40aafcc30042f0e0847052385e6c14b60d5b066d82fec3c76095b0f468dba43bea16b13b7cc5944168156f9851f8a61c9ef146f9860085d74143216190f0c8283c12ee46990462833dc2dca48f90bcd8336c18f678f911378203af1f30d511184878d417f148f9b19482922e1f3086d0b7a8783cbef27f79846287f3abef3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x776d8b9c8338410a216f8a3b6daf143dca5b6d843c9049418f14b6d85cd93f1418b5536d860085d746dd215e9051d878ec12764d790bcd8296c3cb60cdb063d8316c10f608b105e88b88c168216590f3a824f43dea098cbb36d2dd459c236e90af4878ec9af20a5b062d8d5cae4db1ec90bca82f52c4db1ffb1b238b382f8db1fa30ff59d2b418354c6dab4094c92e8db08311fe5551b619b635532236c5e6c2f0e2dc6ac36dc0947ef1686d84608309290db0b5d0fc985f7419d61db304cd91da412a56fad8624833cc47cd77ad856f87a0c2f3d67ad847387a0c2c2d7bad86008292410a61ea3052e8d54c9c5a22871b7487aec137615bb0bcd8216c14b60b9b06bd833ec4c4e0a7b0afd8789c3d8a15a5329685cc42b4217d105a0834a42f321e950502832d42c661ed306595cab641ce0800a956c3124113a6caca156c31242f8a08a93656c93dc2b3a1ec8ba56c5acc3b660ab32256cf764894978ad9bc39cb343b963de719275c2b62c863de1042185e1cfe5b37b10bcd8af82de5b0c010bae82f1c45aa1fc6b396c5d7410a61ea3049e9d4b41802175d052887944ca5a0b413a7887744180628d0ba96c28143da617c2b296c300414920a510f2882d0418120d28b896c214cb1e20ce30b6985954196a1e250ed2538b61802175d051d878ec2f360a5b0f5d8316c108e70a9063c548b62eba0c79043c8966418b20c391a98530b63d7658f10bcd941d2c85b43cd065f960b2f05b34df063b560b6e05a2e9f0472876dae05b42190aef91554b2aa16b30fb59af9418360a1b10d1876cc2f660a0b05b5876dc979b6acd0b328f57aa79b08e5054958f3611ca1692a1e6c2424197e4dcd36e6c20742bbd4dcd85ae87e4c8aaa28df0b5987dac2d366be5040d8306c13661db3048d85cac1136170d04df9448416ca09530fe987c4c3d7a1f62b566d848418914acd859c9cb36aeaa09ed0f8f8583c197e7475055f8783ca9ca08650fb285d9412ca0a6538c682934eb1a1db7044f826fc3bde1de727a65bd3619860804a7a6d393413ae095f0f3792534116a08351113828ec2c76179b042d8251c2d8e0afb0bae87a8c101209130fd29ad941726080305718350a929b08090489834fc2d7e3e5705c482dc4f96a50b4a726c275c1802175d36c696e34df1a1db50bda8337c149208090489956343d0e09870ac385e6c10b60d5b05ed85b1c2c7617c70b7d82e2460e20b710ac9834a4124a0a5522b25be3612266f0d2446879b4190e179b05ed8ac22b71b08b5041a8889c1476163b0bcd8216c2d8e0afb22c65b63610de0b6f3b865d6365e925a0caac6c202412260aeca2c6c2024122645653aaa824942b25718d86249ca3455521ec90edb8227c3bce09d70ef4826fc12be1e6f0ef7826741a7e16bf2ff25ca361892408d0f648242c1a161f0b0b59826cc10e61feb05358766cbf21788db490974d43f09688d92ec87e4a911b08090b7a82bb4916a1e86a046c76a4fa197f0d9184831b496e96f0d845f85cfcee1b65650b37876bc122616f5040490ed4d4194b0d867d82bec2f36085b0b639ced2fa1b099d2686876dada1b085b056d5343613ae1de7044f8257c3f9e08c50ef4834fcfc1a09ef0537878fcbfca093ebf06c7eb487ea2ce11b1085b6c6a2e0a5b0ed787f6cf4495a0d86168a61ad41b175d1dcb8d4846a9a740105ed820ec18763b470bcd8796c1ab60bc704038771c60e2158d05c9859f444e5500d8ef485f946bcd400d8ace9d8a2ffeb0ab12ffac336c2db6179b052d85e1c3ff633f6a3fad35e4f6f21d8cadfac5d7410a61743046189de2a7eb0c011d408292287eb0a3b3afa85e6c14a20cdb0b585d7d618020a3b0f1d85e6c14b60cdb062d82ac417a20b40a8fac785c17da1726a0fac34a43ca216b0af7ac300417361e8705a087fc415d966f586b88c19a8deb4f65069287dc2b5eb0c6d2fba5abd6147e0d51063688c2419b616db0bcd8296c17361787327a87fec6ae564f5860085d74e08a16750f3a824f4168217fd0ff8916d281eb1db705f6826fabeeb4b7511848dba414761e3b0bcd8296cf6eb0bfb062d8211cdae94b75866d85b6c2f360a5b05cd85e1c3ff66d759a908d5ca9aeb16b9064c822646b1165758fc996ad444321eb90b5987c643fd629cf06318ff04b4e97e75841882ac419b616db0bcd8296c2f0e1ffb1a909d9a2b4eb24f706198935a94eb4c0105c95c9d63b5e1f190b8c8d62284eb0b192d5a87ae2b8eb083106585b1d6118a1e5105fc5d1d61892164905949b4d410ca1f650bb28259414ca51b4a83ac5d7410a6178705e3824f42dc616d2a7dac28ec3c760d3b0bcd8296c1ab616c704238209cc76973b58fc385f1cc76b3521368050ed6106a22270b1d878ec10b60a5b057d82dec502d45b58bae8321c3d0e17870f368f1cc15d951b5855f8783c13ae1db7044f826fcf96a16bf0ef39ead43bdd46b5845587e32f56b0913285a56ad63b16178b0b59876cc3ed6169b060d8c2a2f96b1de704df8257c2d7e1e6f0ef78338c122608090ef4982d4916b179b05ed96402a16b08093f9a582d6149252a504295fcd6690e6b650fc45bcd618f60a7b0bcd8216c14760adb382c5ecd616ba09c30bee8ed442bd573358aef8257c2d7e09bf31f2879baba6b3f11066d5b4d67bee5435048487e4cec5208330fe9828cc18c61feb040d8306c143616b304d9876cc2f660ab30fb5888642d16091b0bc585cac2f56089b0fe587ae42d720bd50f8a82d74f3aa51d519e785fb2a86b4f550ed9856cc3fe60a0b0f458562c2f160acb0b1585cac2f560ceb068d8226c3d7216b91bbb9db5414c61feb050d85acc2f66169b110c87f2c16ba1f9304a987f4c14660bd50f8a9a754f3ab089304de87d8ad3ab51d519e791f142fd951d585ae85f7475ce1dfd056c83434f3d217ecbb6ac200418920b5d0b5e85f742bfa29cf0f7e823642db20ad90b598318c1302090b0425822ac2d362219040d87b04178209b30f55877ac81aa16a910bb503563f26095304e187a749ed14f55860d98e42eeab) (ReplayFast.packedGroup 6 0x522d271687aec2b7636e90bcd8296c19f60bc70afd8c1c4d84a712cbce1c300416ba175d360e85f7416fa0cfd25c19210c2d7e44c3050c82a9c112e09f70b87859dc141e3d490662821b43d7615bb0bcd8296c147616db1b748b424156235e905bb5130e18020a49332195d0c2f620871051b85b5c3f2e1fed048985bd4ecd22127057655d0e9a86178f04278353c3e9e158f0ec78593c3fda09133b349c824100e38b533b25350e198a6943050f82e7c19de171f0ff697fa2d2877e430b6f87fbc117e5669210c9d9a2fc874e430faf9b90e3fda7ca8a721dfb74897a6a250b375990e18020a490b20824441a221e29049487a9c3c2e09e706338331410da1fed1279822c2a887080106249f044bc220b312a0887b2290871f9f0bef85fdc3c3e1f5705ef8339cba42083f063787bbc198a09132916930b417a62524a5c1c3124133a5383af9287b22c70778ed2ece95574f97a15df354182fa413ee1df70b878223cfcba58bd0b3b9d6f43cd60d6b0b59876cc3ed60a0b31fe87a242d1e6fbd0ff682f943c864008b541dc00c16060c630622829143c8a094523818329c3e2e16f70afb8343c3e1e6abd06bb8f7843c861787042382a3c2f360a5b066d878ec6dd22d09060791574eb794703a4819ac0ceb7a58bcb581c2ad42ece0d57060f82d7c11be1f8f0b979af147bc2085f0bc38211c5006179b052d92f7414bd4903840082d743cd60d6b0b59876cc3ee608ab04d58282c3d1271bd2a0182ad43d6a09b50bb38355c183e0b5f046f87e3c2e5e0d2d1ef091f7414bd54038400962f45006178d069685a84133a62dcb801d97f43cbe7ffcb001c791413060c62bffedaff4eb7a160f2c5e53ff63f260d0b168b826cc3fa60a330f6585a92d7fb1e6b0b5987dac2c1e63fd85ae8c584a4ba17a30b4989494197a15e30bee597f614920853227e824541a2a09670b2b85bdc183e0a1f0f4f82e7cfcba58bd0bc79d6f417ca0d6b0ed98282c3d1208f137de833bc12260ba5067d82bec2f36085b0f5d87e6c3f0e78a8a27edb6f416720cc50f2f9c3f291fb086d20de5c3f610020b5d213e87fa410320ca70f8b857dc1a1e1f0f056e82774151e4f3929be9d6f4897a0c0ea9bec29243cd60d6b0b59876cc1216094b0b658282c13d61e8905c1823c418c60a450b22835dc3cee242b10a98831c6dd21ebb11b98b4242f361ff70607833ec6006771d05e982ca45ea2253ea13ed62f4eb7a1e6b06b585acc3b660ab304858282c13121e89310c82afc12be09bf05f285afc3bce09d73bde5bef615e216f1316e5def66a9a6b81200c82004a77a0cf10578826043ce21daea9dec3124c5ba1ec90b78859c43b5d6dbdb55e986f43c9d75bd8f4e8ede42d66080b356687c2c10e61d9b13425c6f6100208a1218e586f63cbe7e5ca0dec30042dea1fed3b3497fd48fea0bfb0af485e6c6ede5c5d0b585aaf610020b5d0bf487fa414ee1e45045c5f2f63b16178b0fc585acc3b6617b304859bfb2897b0be5066295092b17b0c010bae9f974a87a5b3d050c858642cee168f050782f943c861fed06629d9a44c8e0bb8ad9ec2d742eba443d04b38595c143e1e9f0bc782e7c2e3e0be50f2187fb4198a086d3b3482fec100e0c072b3485e6c3cb60d5b05cd82aec2f0e15c705dd9a0e418f208791e9387b3c165e16451dd48218c167a217b05be834e4127a376f0f3e8fdb2a87b0b5d3c6e87e4a887b583d06628793ab07b095f3f6e8275c3c9e63dd0581903143c860c630fdf822fc148a3de10ad791f762f0e08470bcd8296c97bb0cdb0f1d8dba45a1163dd860082924d3ba091106888305c3c2e09e7043687fb42dea5ff504585a776c3ba1fbf0ff685a74dfd161dd84df82f94c7397edd85248214c1a3a171d0ff382f5c2b7e1f53059f8353cae7266490bdf87fb497b162dd8400831243cd60d6b0b59876cc1566090b050588fa4130178ddbbae879ac2d661f6b0b4d8c584a4ba17a30b49832f4debb17dd0af18254aeebb0c4923ae85924d8b9475d8fc990d74d59a080b0b5987dac76f21fd3292e50d763f260b0b168b876cc3fa60ceb292e555762e3622673bf6515763f261e6b06b585acc3b66169b044d8254c3fa60a92bf2ec7914c4ba3a590fb5833ac2d661db3040582c2cd5995a5d85cd85b6c16820c510b585497662c20a92b12ec2ce43c8a3cc939665717618a226c6b62ecca8c81494c5da82e827dc143e178f05cf87b3c165e171f05f2820c46365505d860085d743c1e679d0ada876d43f3e0c5f35028573acf3b7b3923cec26fc3c9e639d04ef87b7c3b9e1fad195f58e76a84a0d3ea1cec5f7c84326fe8aecec2004fe3a090b068582c2c3e1616b304d9876cc10e6080b0615834ac3cd640a50bf987b2c125615b30ecd826243d125d1d06ae90a74d83a170d0586877042d420980a14ec200416ba1f930ff48306412021f01056e827744d0a0af50486829d4578a0a330fe985a9413e17f1db00e974742c1e551ca78ec791489d9771d862487b24654e482505d4823dc150a0d7704898315417b21fa4a18ec3124175216d0ae8ec200416ba16b50f5a82432aa3b0b5d360e85c34161a0c630bd185914157a6e1d06ae9ab341a9a2d4f06055b87610021e6b04b5835ac2d6609b30ed982acc14560a0b04c4940943b820a74a10edb074161a1e2d3a0e5b07615061f0339d05d07616ba1f93058685bf410660d2305f585acc10161e6b3566580762e561f2b0ed985eccdfdb0d6b0b059ab32efdb089b054d876cc10e60d6b0f059ab32d7db3d213b3452fb6180221bf10a98831c3d7609bb0add85e6c10b60a5b05cd85d6c2e7608872f7682d043ba217d90b988ff2c526215f9154857bb62f3231d0b776c76a43d914eed840087d0415820cccb376c78ec42a60a5b04238f782d5db324f327652bb65f7e522d271687aec52c237febe76c7aec18b608471ef08f49ae9db0ac50552553b62e8a5c74b276c76b489db0d8325665e3b63fd60c1b050d85acc3b6617b304858282c16d66accafb6dc094d5996f6d86c18c93cd949)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b05318edbc18c5580b96739a02ed64a4b250fc48212418020a4905f887fc46a9a2696a7f9c5d7410a608c30f1f85cfc135e0d511670820c419b66f350bcd820143cf617d52dfa5b7ce18020a490b588d88419b60b410bcd835c46c4d69f39aa69d00293e7688d06315c7ce118a5f74a8f9c79ac16d616b30bd985a6c143628f8a779c5b6c5a421e8cab79c7d945d3d66f38bb4857546d52090b058587c2c2d661db304398762c3fd615b306758766c92e60b0306318298c51f230a90fe19a234a6e60a4f0f1f830fc195e42730ba2820c4649e1edf16848336c2f360a070583821342dea287ca9b9df5cc3c9e6c730aef5f5ce18da16bf32b987f3c118a5f7504df595ce2e2669730fe75e5ce2dea626d0f465a5ce118a6af4a4b9d31cc3c9e3cc906318298c6152688d21398c93cece70a3f060085abc2bbe0d3f0fe785d1418da2c6f1bb792db47cd1427385ae87ae46d9e2b18b639cc93c705d4c7390598a3e2e8e70b0b2a39ca3dc799164738bcd8796c2b8e4f64ac39c762c119615eb0ff585c6cc00627cf1de78266c3b6615b32dd98270c49ee0b19056c832e2b767080105ae82d8c2d7a08931b33832e413020ca534365b6ce17e253f4a6d9c2fec3ff64d790bcd8296cb4b979b38ad9833acc96569b38ef2877a4dc4971b385b18ecc2a3671703064187a7449ed7eb3848582c2c3e1616b30ed9821cc3fd60ceb0ecd8c58451f16ab38f27833143c1e09d704af828fc1a7e5fc506369d9b299672dd91e645d2ce15661f6b3259cf324ca6544b398b085c0c19060ceb127b876cc161667e2b059c257c113e7b9314019dccc137d4f338ef69104aee6744bd069f55cce3f2667e304a985a6c2d661feb06318298c6b520ac330919ee4afa670bed2e99c23945d3d6d33afe28b71a9a67653306275d4cec26655338f27994ce7bb272cca299c7e4c156615b30b59876cc3fd6099b3b09584ce1492175d059c833143c861643042199924a18a40c50b1785a3c173e1fbf0b6f824f4d78a178704238291cc48a179b052d8356c10da0cdb0f1d8256c6dd2644520fa5c0ce3f267bd33ae982c0c77521feb0b5985a6c12a61e230b2e9438ce8c57bd38ef69104ca2262aa91dd487fac183616b30ed982acc14164dd3b81292f32eba7165d2dc99cc4cc2467b933769823944c7e098306419344c6b5217553cc99d18adda70801062482d743f26169d1f6c85accc43216ab0ff58a00c10c63ba927388af343c4635a915e28254c3e7a16830bca85ea43d36099b066690e74df2609b30ed982e443bce1ecb058d856cc19d609810bf19114ce6a6086511e39564ae6a766190f278275c10020c4905ae87e4c7db216b3310c826fc2be6080b046585aac3fd608631dd4939c43c4635a915e28254c3e7a173d045e85e542f521e9b04cd8333413661db305c887b2c163615b30ba5826042fc6445304af83314b0a544538b3287b64134958538b629014ca0a60d6510ab5414e12e27f930b445014e13ee4008bfc9c227cfbd24122b7c9c5c3c3ebe0d4f05ef83314fdb947938ff69d9a2f72733671f6c56e4e18921f930b618d6a4e8c679930bca87e5412a61d9b043987c2ca7055593915385b9417ca1d8ebcc9dc24ca3262aa9063199f8c48f95193840082d74e52667e30f4e8342c161609b30ed9823cc1a960ceb0bee833f491260c84b949c200416ba1f9304a9893dc3d361d9b067e826cc10e608f306a587c2c190a4b832449c34843da17093862482d743f2616491f6c85acc3fd63ba90fd48567412a624f70f4d833f413660d4b06425cc4e3f261dcb0fe585acc2f66169b050d8c7329a270c4939369e04c555165138fc98242c3e1616b3043987fac3b367612a889c7e4c3cd60b6b0b5985ecc2d360a1b3b09db78c12a5561385358f93acc270c0105cd87d6c7ccd5a1385138774c2da54a138f35835ac16d616b30ed985ecc15660a0b0f7988364a8855413851f9d8841a7d4413bdf19b072f027090b058585acc3b66164b0ee587fac19d60bd52be88218c9ce2090512bf885eacfc70c490ace94e0af7c735a71f449c092d7c70865067287b9411ee1777195387c54754d5de38fca85c12dbc70a450f118318aebc70c7b053d85e6c10b60b9b0bc3826ecd07149e396738dba2e3c737b105dc5478e3fa61d9cb0f1c57ac3fd6171b1c9c85e8addc70c4905ae87e4c15661eb30ad985acc13661db30695879ac2bd61feb049582c2c13360d5d0bd18254c2b3a1e9d0f648227413861f5d055e9d8943c1950e38bae8318c3fd60c1b10d185acc3b660ab30b958a24c7c462f8f0bb282394b8c65e6320b187e0c14864963381282fa4194e1f170b7b857dc1a1e1f0f06079098c3fed4963840082d742d6a1eb50f065058e151e0adf38125798ecc9253a30bae8790c3f060a430bef87d5c3f3e17f70f0f8339c13be1edf2131c24f4198a5fc4ae31c29dc3f1e3dd90f275d18ec706086504ea87d542eca08e506b285994dc460d5d28d182c0c18c61feb060d8a24c2d661db30f1585caccb4666491f118793cab4653a3841f85a3c173e0a370f0b87efc2dbe6bc5049f5568e3c8615deb2d1c200416ba0b0d2e8e9788c3e0209dd057a5468e2d7e5ea30f275068e2dea17ad32f457a8ed5460be904fb877dc2e1e168f2f1185fdc3fda4008b551c779c113e0cc52b919bc8c13ae4ca305ef9a28c107d4ca3a2519a28c151e0adf2f115128e1a1e0b5f2f1182f7ad14715df20518797c2c1e6c1d32165028e6a9a7de935c094442de470ab50afb9788c3f3d5723860698c8cd6461f5f372185b7ad64709bf055f9048c3fda7de8b191c3004149209410bd887ec42c520a370fcb82e5c2eba1fed048992c3458563d2b1acf85e92c2477e2306245048ed44a5110bf11c5924be495e23b60e8f57adc470b5d0f35835ac16d616b30ed985ecc1216094b0fb585cac13d60a1b06318218c16060b3d321187b74ba3a0b82b211c200416ba79c305f487fa410320ca70f8b85bdc2bee0d0f0f87829dc151e08f70bbb85c141aee0c5505ec82d1410a6) (ReplayFast.packedGroup 6 0x1e0f055f8577c113e40f505f28790c12be5cd90ef38d53480770c0106628275c18da6cd93ef49f364eaf167db85269d6328fb76f9325ed5ef6e149216b13b428a9f297b716bf0f079f76c3c2e0b9f24ed5f76e17ca75db352d8790ccbb575db8ef39176ccbb71e1f38ed5176e12be089f04eb83314c73949db84df9c76eab46095f04eb9dccc2bbd7edb8559856cc2d661db33d855db6e2f0e0bbb336dc30042eba0879301c831e2d5b70ab30ad987ecc2d661db3043987fac133616eb266dc298cd4160c62aa6dc772c4f321fcaa26dc7e4ceab60a4d31059d6341aba7d33044e85a74f4160c631fe08a7bc1066095304cd876cc2b665533059c9be4c86b609d70ef39756a86b7439d309985f7abab715df3a998783cc165755bae999226c5f322aa906ae881e4a936749b0b5f9e26cdad60b3904eb8331494b66649352d9716c3c860b9f0b4785b7c9b356a5ba0628339a94b71de737c99716c98b609f7050f9be6ab8b71f9f0bfb9be6a98b70c010bae8783cdf3615b50eda8317c2cbe1fad04c687fec9af20a5b0af4825446ea16f9bb7c99366c2e3e0b9f0f0f82f943c86479305fd8301c2f360d5b05cd85e1c17763d273ae982cba9b37619b041f87b7c13be0be52fe28b71c96da72251e939c0cc115d619b8fc99b26c127e08bf35e292db4bf8a722533f191db43ede0d650b8a8be3c12a616b30f4d8772c1366561305ea5b26e3c86621935595d26e41b2261eaa4ddc09478be7e6b20d55e26e1892099d327587b2291377feb3b8d93c6c9ad61ea70f4782a5c2cee55eaa78dc33148635771b860085d742b6a1db505da87d9c16ae0a1f0faf8317cd83615cea18dc7f3c1802175d370d828642c321e19040785fdc2d1e613305f2835443f72235b0add878d414b616db11845b86e13ae561aa70dc90acf301761ba5e5834daac370c010bae9006c2b6a1db505da87d9c2bee0a1f0faf8317cd8364bcb0b5b5b06e12125d333ff585b7c3f3e08c506a8831b4c0361e4304c6976a4a295601ba6b58213a80371de72af55ffaedfd6538b38125bfaefcd653ab20d585acc3ed66be4a3f5c5d7411620cdb0b6d85e6c14b60b070bc3856ec5b8e08791ec98580c12060cacaaf5c2314d3d565ebb33592f2c126e434b2baa5a7ae16ba4fcb0b079a9ac3eba1db72e999bbaabdd72d0906575bbae16ba1f933e75947cc51260d5d05318318c10661e2d055e8a7dc3c1a64eb3dc95f3aeaad616bf044f9b5ac16720abf3475593ae18921649059492f14c24568ebb8759bdac18c570eb8ff58868c2d665e6323ce821945f1d6f6bb3b59444cbcc66219262e59dae3f260d5d041989f3c3d361d9b04d9821cc2fd61f0b06919798cae656d6b8f27935aee9664b913cd9555ae3f267e6b381287acc2b666ee304d9876cc2fd6099b344688fdafcd74ba52caa8357478be4bcd1e2c8306accd77fcb06ae879ac44ce4a12b535c2d74a05663ab29d585acc15661f6b0b4d85f749756406b0bdb87edc136e09372baa95bcce7160c770f5b9e0b4b5e9406bae99994cc149e0b4f06a787d3c2c9e1fad2dd5906ac6bdd5baba6999aeae3fda71f2a5d5c32dcca66178ea9d5c7facd25563ab859c9caac3d3e0cb7068f974cc173e0be506a88b39c2e3e1fad2a36822c417a26aab3495906ae10021feb060d8a1742d661db3050082b843ed6172b12f09d18ad5571e1f0f218978ae5570b5d3915835743e3a502b38959a4ac3fd60c1b0b59876cc1566090b042587dac5f1e0a0b053c85f7410ca1f552b9585edcba664dd337c955cae9a565d333f8587994136e15b70b9b87cdce44a0b9905dc85d6417b22491059b534ae84564dd304db831dc2b6e792baa369278c59c1692b853199f2c18c5712b8bae8214c16861f430669878fc2e7e0d510fd6820b43c0e09070bcd8216c14760adb166f5c8ae16ba1e6b28b282daa8457542b051f951b493c62ce716708d58aa857093f045f820fc1aa25fc50fd69b72c7bc2536ca815ca24c3d3a2eaf05315ff2e18927b930b249ec929f9709090b0792f2aaf972ce72de559f2e779e2eaea3e5cb39c444e5bcb860e9a02ad7970a1d31f252f2ea69643cd396582194be162e9f39c593402db97613311b95372e3bd24ff2bae5c300417361e7b05a085f64108959cb863d829ec2f36085b0bc3826ec5b8e0c78bf65c300414920bb10bd88335c3d2e16d70acb877a4118a69211abb85622e5971de70fe78783c12be09d72a658d37c137e56f332655532ee71664cb855f8793c113e1f450b5f9432ce19728df04df5432e5d3e7f0b0f3297e2c147e1e6f0ef7834fc3bd20b9916709c89417720c3905ec820e4541d534b84eb8779cba95434ba6a583122fa971de91e805752e113e0abf38a55352ea2167b930b2482aa48a166b0b2b85824c2d2971de904629fc32e297095f33255452e2d620adb042d8241c3f9a17cd066187c7443460a62b325c783cbb160c010bae93e2c3bca0cc50fe7879bc2d7e0a3f05cc877a46aa23d4905dc8200c758e3f8104df8ba7c3cca5f8b0ef7834fc5a824b6d05a057e2e51262107148953e2e3c9e57552b799ce2c2d7e498b0aef828fcb41609beb9c5dabb4a71715b33771876cc133627ceaec5dfc2cf516558b0bf2826faab17418b059c82594c31615df28c5828fa93171dcf05e79462e3bd27d72b0c5c923c449d418b8f2785afc198a1fcf051f826fc1a7e1de92a368b382f5170c4905ae87e4ca3e6289306ae8298c18c67b9310fc820cc115216a913e78babc2d66099b0b5e832f411961db30512858942e96460abf85c2d945d3d5f0b843285f943bca2e9f0fa755c2e55b245331a299382af6171feb04cd8a3e2d6170cf304f985acc10e6169b0b0d90e42fa171ebb0edd85e6c3cb60b9b051d820ec8bc9450b8fb9823cc2d6609b30ff587a6c8721510b86ae8868c3cd60c630b5985a6c4f9d4e0b8400824c416620d2104e85182e18ca16c4bd05cca8c3fd55a0b846296bd2d4170b5d1db787e4ae4170bdb223692c92c4170b5d0fc9879ac16d616b30bd987dac2d36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79170edb58c5e6a4241bca18bd224c10017d17860085e1c148e179b06ad82fec12b63e690f465e45e14921de9243382724165268173d0b85afcec2e09350ef285f94a82d7617b30b9085c3f9d66178636828fa8c2f08c53ded5e85e149a67db2e0b9605c2e7e0a2f04369085e118a1e512ff35705e126a1de50bf285afca82f4417357a9262a882f0a4d33ed9605ea70e6a7ab40bc3124555220790f649536c3c1e5c673ef357f9e2d6216db052d87f6c10921f890ff89b7caf7cf0c0106629c82c5b8e08490fc48d534cde943e784a88858afbcf15df2db382934cfb61ec31fe087fac103616b304d98252c1156169b0f5587e34e5ce16bf04af834fcd4f6086d27b3833143c9e1f6504b282994e66a1deeb973c5afcd4f608010fc98257c1a7e086d27b3833142e8a1e4f0b5792b342f2a4eed05ea82604d60e0b790b9087c646b525de304a953d9e18027b671ef099e9c1b022550bdb3d081c3c9d5b678b5f9a59c147e095106368257cb2ce16af0ba285ac446ee2a111a8b9b7cc3ba22db72cc35659ef4163ba8b4b3c28fc12a20c6d3d338257c137e0b650fb2879943cde1e4f0ef783314d78a4aecbd33c257c96ea63a70b5882124198a0b710f27825943cdd5c6784328779413ca0ae52cc35519e3c1e6866b233c5e6c3bf544678ba28b422f0cf16f5292387a32d0cf1de72433c275ce0cf0abf2cd35419e118a230906a882b6c496617ccb7d3caec4160d4fa786008ddbc6a721d8cb3d3c300454223de105588291c17a235f6b9d3c5fc43be253f4b1d3c2f6c1076179b0f2d82e6c2f0e080736ba5569e3db60bdb0fb882122f34f299106315669e113e0c01052485d743bd264a70ada876d42f6a1f9f365387a3417f61ffb292385e6c14b60935051d87a1c2db60ab10694825a417e208ecb653c31b410da0c5f33ed8597ac94f63872b938577af14f0b5d14498298c18c621070b618e842c14f0a49066d85b6c2f360a5b051d87f6c74f157278b5f9511cb64e467b0f2756c9e10020b5d0bae82ce4959a53c70afa832342dea1df50f869d09c10ca09350bf28279415ca3409069e876f4f84e1741382383484c44e093f061f829bc13de7c071957961cc931616b326a387dac74223378b113c59448f0a16b0be13c3004e0f60b4121a382e6ae84f0c010bae8ee5ca48e093d0fde876f472f208010ba09c11c1a421721051f9f5cc2ca23f8123c285ac42e8a6bc704b29d6ead78f1e2f0b378248c66f153c78600829242eba66c7043287d94772e52472023831b43d1a17bd0f3a9c1ec3f120bdb0bcd82e6c3eb60a3b05a0834a42ba20c610401824f2cd8f0c01052485d74e88e6e47383d93d1c3f120bdb0bcd82e6c3eb60a3b05a0834a42ba2444706308762c2f165ab5040185acc3b667d73384385a6c183628f9061f53d1e2eba093504f282b94d28e0a3f161c87a342f7a34090bfe916d4868f179b0f6d82f6c3ee21d88a6a3c2fec3ff6179b052d82e6c147616db3ded5a51e18da086d049f829bc13de0c3f19578d24cb0e56e47ad23824d4147e56478636879d42ca24ef30b585691ea48e0a3f0636879d43d195247852482fec100e179b0f2d828ec10763a78ba23c5f94d4195447852699f6ca70d44478490857446c9270470bac8dd9ae08f080104c08ad4417c1404786008ee5c6a426c450b7a821b4f4f6179b05ed82fec3f1208490f4682884e0f55387ae83834fac70f16bf3f43821943bca09e505728577c8b0e4887051f5161e149a7d732cc3c77bc3cde1e4f19579d6ec2d860ad92f525fa1e772e76870aef5ba1e3f120a59383d5da1e910e0a3f0bae831b4950e37c11e3987632950f0a4905fd87fec100e2a790bcd8296c3cb631b9051d85b6c10761f3116cc834a2b10f772504295a21e6d361792a443d9f6c84f5708786008292417360a3b0f9d87a1c158e0b41069485e74752e16ed06aa8295416256b07840087fac183616b30ed982acc2f162b6eae83c257c3c1e0c01052485d743d46520705d885ec410e21f570ec4821b42dea0bdb041d85e6c3cb61e870bc38201c168e0aed1ef08d4843d1a17fd0bde8250aa40f567b059c9081e980e4accbe03c200440f24e253add5301e100215df043685bd4b1f6174120fd9a834137e1f653cfd823142e8a1fcf0b5796ad440f23fc135dd826043fd6081b0bca85c846cce16b304d98e4a43e3208ab0fb585a6c14560bd5063a87e343ef2236ebcfddd3ec2f360a0704269041418a20d711ebb507ee2eba1ea3049a85f94e9f6179b050382c1c109a4105062885ac42db60a5b0ffd8351c3d1a17bd04a185a7417fa1f2cba7dc300419b60bfb0b58820843d1958fb8bae955ec2fca0ae527bd85e6c3bf60bfb0f4685ef416e94f7b860085d7417360a0705838321c3d0e0ac71eac82d04109a1e6d05ce87fc417a22de9057682ff41625557b8624945ec118a1fcf1fe09aeec3fd616491951545ee1802175d1b1082d043fe20bd119248200c6c91567b8f278577c8cf71de52d925e9ee140e084d20825a9ee84f615dea53dc5b4c173a0d13059185cca84f750bb0f07830041492487b0488834442e4e09e70ef4821b4d7da1f30a43dc227cff75707b8ff89b6caa0f70a631337887343fd57fbb8edb877a4cb76095f06009c6ec1a7e086d1bb7936ccecd16bbb86248aaa47f821ec30f6487fac113a17910b5991ad466dd75bbad5a82c64197165bb860082924176217b10b6b918ec3b1171bb849a82314ac7608010f27834fc3f9e4acd103c8ff043d861feb040d85acc136608ab0f5587e349dda0981049083004ecd216f505fd8201c9ab2179b0f2d82e6c10760b41385dc35c4109150bb844f830042eba753b050c82a9c112e1e37050787794198a1de904369acee7a921ebb0add876ec2f360a5b0f2d828ec2db6083b16105d4ee18020a49309d834442e4e09e70662877a410da6bed0558584ee198a095f0edb877943bd2563b3712834faac7716d716fd918ee4d727668bd1dc3314d3655a3b84849136c13da1ded05f69b5ac167247db0616947cc2d7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33c6b957c24d4166a1fd5051a857942dca17e50edb968ec99ae1ead04d6856b42d7e544f3d978597c187e09df239788c243cf217bb0fdd85e6c14b61fed3dba51cbe3fda4b74bd97de73ce65e16ef2197827bae65f4d2f0437829bc865f6c4f04bc879e4a05e6920a697d383cc25e1e790bdd85e6c19b6512f1cc08b424836e0bcea897cb424d8ed612f860085d749f9e1da92417856d4176a0c41061e8317c1aa216b105248214c19b60adb0bcd8216c147617bb05e38241c1a5209790be6820c4153a26f70f9185b4a905f5fcf0b58940be19b6179b0bc38d48491f95fcf95b182944ebe94fcf862487b242ce21f153ee79b93c11320c991ac485ae472121d8b05ca8cc12fb9f1f931eec82acc2b6616b30ed98772c13365358bce7c31243f261edf063787bbc3f3e4e0f2e2783544e59e3dd90559856cc2d661db30ee58266cfc221ec90f8a94d62e59f674f05949b33c19622c233d3b964dad99f0cdb056d85e6c10b6178705e3829ec919e7a770f5c5233e2eba0853068c83264140a1dc305e1824f42da60b7d05e9893dace9f0c49052485d7410a67e3729278336c2f360a3b0bdd85e1c178e0d2904bc876a43d9216710f8a9b93c1a320a050ee182f0c127a16d30b918217410262c2eb727c7ae41716178b0fc5826cc3b6617b3066585f2c2c165b490be25493e14920cb1349087f447d215c4f8f3c9b13e2f76179b066d8e602a89f7cf7334787b7c13be0c6f0f7787e7cdb1e1dcf058c91b5cd6ee08af0b3894e3c7bb2398105598336c2d66179b0ec5928dc2eb253c4a9c7c20043d7249d70ec59103c3f156d8f86bc83544fc6e080505e18292410a6398121fa8336c1a52179b0ed487f443cf60bc7250785b4c115e1f230fc259a3ec01e0d7939478597c187e1fed2fba5ca3e2eba5c8f3187821bce91e0a6eae47c5d742dde09ef3a47c3544a26e7e3704028330c14fa0a490bae935e487ea5fc52fba9a4dc1a523521049e827b419b61fd10f7a9f1b42f36098d0fe182c1c3d9a0cacb187c30042eba4d793287856d43b6a1e8d0f4982632ca1f0a4921fa834a43b521fd1250782ac419b6179b05cd82aec2f0e1fed3d7b5383e12160b0b0b59876cc3b1615b312038f7649ae94a0f862487d64a9ae1f150f648bc7c161616b30ed98762c2b663dd90b5c5103e2d6617b30ac882acc2c1609810b7883222c01f0c010bae877bc8fee15b50eda8597c9af21fed0f4651fdea7ee1fed317b9addc179e48f70be754fdeebee0bcf0be7935e4bf8a4b6d0ff69b5d2ebef08952a6b87fb4fdee0c3f055792dd42d620ab10b2885f443ba253f4bf7bd35e4adee179b066d8e604bdd556f785cd82aec2f0e7af7a3fa9b5d43dea09f50657824e4ac6d62f78537923dc2cdd7cf78524827241652621936db951dcea6e70f70b77857bc13de48f7a5ba8e602e1ef69770b588336c2db6179b052d82e6c2f0e1ffb2dbb9addc2b9e6d7505e756dde10de5976b5bbc5c54163246d721bb9e9dcca6d43779eec83384156615b30b59876cc16e6164b06258214445915977b6ba829bad2ef0c0104a883144179e0a6f061f8317c8dae0caf04188b424ffea0cdb04fa894e2f4ef0c490ec587e2c2d6617b304858582c3d920af10f2e87a22d8ef15cf043791b5c3e5d54778f6f8277c18de1eef0fcf82544c0ee46d73a9b8773ac0ef175d0429822bc584654ed066d82b6c2f36085b0f3d85e1c178e0a270fc285c8c3e46093d0b698238c153a6c54b6dbc3004956e45b70f6f9fcdc3b9d45b7bf5b90f9c15620bcf04f7829bc187e083120dbd1b5c195d7eb78bae82b6c2db6085b052d832ec3ff609590621825f417196ab78eca8cf1a956f1e510aef830042eba16b1066d82b6c2db6179b042d8296c2f0e0cbb053d87fec46920a7d06ac87e042c42352105c65fcde13be0c6f0f77825448dae08af1611953b419b60adb0bcd8216c15761e7b065d9a75c3f0a1e590b9183604127175378f28892c42d6165378b5c87ae416327274ac9bc7d642d7169378fd68f422926f15ad396b8a08aa26f7e372ceb584def46e0bd4a09bc7d64a46d7e378524831ecde6a179b0fe88d89aac6f1745251b8aec45a117a378f8c823e46b521fa2a51bc292414763870a91bc242c1a160b0b0b59826cc3b661d8b0f65856cc2e960ac5341b5e0de169616cb3a765a0de100216b91bb382a94649e0b2138235ff5e10020b190b8a82f543b960bcb0be585acc13661db305598792c1996091b0bc587ae46cce0981046087d042c4a09f90b6185d8a8baf1dad103c9abb2b3af0d5105fc5a75e10624e28a4ebc2c642e2a1eb90ec589b2417157ed7852483544d2420cdb125885e6c13922a90a36bc56543eb22228ad6bc77a43f5a0cc5359d5cb5ed4160a62a96bcf3242eca7e5d0b758ba247bb16cd7b7d3832b299af1dad0af093c72a9af1f590aca8e42289af564727d35e35e149217870fc38211cfa2e5fc50bcd8216c14b60bd10b9a82fec2e0e1e3b0f9887a3412a209cd384c834a296af08010af98202c3b96171b0f4485a2417aa08c104b882f1449ee0c830b495e55e14924fb52610834a46dd2179b21f385b1c3e6a6500af2bc5d7410a669f3350682f6c18763b470afa85e6c1ab6093d05e38771c11c63d52a12bde15c116a2227051d834ec2f360d5b0b638209cb10d78578bae9980410a5685784298b0acd10e20faa82bc30042eba7d253405821243f120a3b0b1d8adec3fe2179b042d87f7416821ebb0b5d830846991639785748c18a872f089f1dcb8d544ad2e6e97058197a5c2d7e15df06c187a0c3c9e09bf3df39a02ce4160c7937438adeabd2f0c6d1fcc5ba5e2c1e7696a74bc2c642f897697bc53834faad2f0a490fd68b384c14e09c904a897f9a952f16c304de827e2a52f49c5060058a5e2b2a33c6a14bd2f2c2bda09bf051f9c25c3f5a0a490fe78227c1aa239812ff382724c14d70978fe7834fc113e7edb35769602c3c9d6f17bf6d834fa9e2f1fad1a845dc5e14920c0d358b94c5c2f9268670bdb5ac5e14920bc93433832daa62f) (ReplayFast.packedGroup 6 0x16bd0ade87e443b3a17a3051683333f6031f93315f8254bb6030a4905ae8214c1526169304f18358d92020915068a827dc143e1e9f0bc782cbc3d9e8d010f72833942f5e71b306776340616baba010bd782d8c2fba0be3067782f643b4a0cfb057d85e6c10b61ebb0fc39337b92030c010baebe804143216190f0c82a9c112e170f04bb859dc16ee96014f00c2ee5dc031ebb04dd85e6c10b64a37053d87a54d8e9960185ae87b9419ca1f7738d9833dbf40309d769006e80692420b990fbd823ec2f36085b0bc3826ec7bc23d48e900c793c157e095f249f95cfc957e16bf30ef9e7fc3e3ecc010b576b00612b64616e600c2d743f26800104d385a5c199e0b630bee8578c15fa0be304a982b3c2d360c5505ec9db7c2d662627069b85e6cc3c60cdb14018b4242f9d8001b96f9b7fcb17e5cbf35ff9dffe5a1257ff90df8f2042c8608430edc8dec2d7ff0b5d3eff82d8c2fba0be3323f827bafbff166f1401829badbff0c5505ec9eeb44c4e164304219fcb2f3ff15c50f8f8200418920b5d3e7f830443c221da704d382e64e5be3c8105738b4243dce62ff065e87af443f20ccd0b5985aaac5ff0b5d335f85f72f9ff0b5d3b5f85f741a7a0cbd37df905fc9afe0c5505ec90dfccefe08591e2085e6c19b61ebb1684948b42f9e6bc5140182f3aceff3c8105dc8b4243d7617cf0bcd8a24c40fe1fc30bd150dfe17320a95396f8f204eb7d4d7f85248233c173272df1e40832bc50060aaf043685ac415621e512ebc505fe2eba427f046782e64152a72df23588f204195e0bb91ea48a00c10060aaf1480821b4f7b5427fa23f82b3c173272df1e40827bc5a12647f9401857ba88ff1f930ef18254c2d3616b30ff585e8c474628030fe797efee5be0a3eb7dfc200418921f930ad8876c42d2e099705cc82a54e5be3c813adf91ac42f2e0bb90ef185d64430e0952badfc315417b20bb90f5d826ec2b76179b042d8296c17361e7b0bc3829ec2e8e15fb3396832d2ed7f0b5d0fae99afe2bc646bf8fc987d8c12a628d70f0d52afe3dca0ce53a5f98afe16ba0baf38d9823bab97f0b5d0bd39c6cc10cd74bfb85f82d7415fa17dd05b1879bab17f0b5d0ecb9c6cc2f2d70bf85ae9dcfc2fba0b63065e876bc2f461de3123e5dcfe17c61deeab9fc300414920911068882c44182e15a705d385cc419b60adb0bcd8216c3cf61787053d8f78448561fd5051a82e142b720bf8a49fc300414920b5d0fc9820d43c6a0d3525ef824441a220b110f338305c2b4e0ba72fef920fc2b8a0b630bee8578c17c60953063385a6c17b216b3131387fac2f3617a3063d9bd32907f49810fd38f784173217871b7b82fe2bfbf0b5d0fe182bf43f0a17dd04bd82d8c10b649810fc38f78297bf53df28ef5cf7ecdda36e8a9efc5d7410a617430461828bc135e36e9051d858ec4f26179b042d831ec12f627010edc85e12a3bf36e930efc28ec3c7666ed0bcd8296cf9da08cebb6fc207485be7d0b114351b7e10020cc10fa0833e2d5bf081d233d8c31ae5bf6bc511b954b7e10a617c72d0950b7e8cf63de117d88889ad9bf0af50f065337e7bc22286ba6fc2d74197a1ebd2f1285e8af1bf1e450f275637e3cd60b0b2db75237e4c3e20792d125437e10621fad366b9a4dafebf0b5d0fc98254c66ae169b0f4d85acc13661feb0f65829ac14c60c63056185f743dfa0afd1f2782692dabf0b9d060987db2eabf231f05985557e137e17e51dcb9457c3c9e0cc534058b39c3f9d515f840087b0cd776625f0ed48260412421e4f2b2fc3004198a720b3df38b71c44a2084929fa8308418f1625f8fda82e44a0f57c5f8ecb85c549d2d6c5fba2f82424c0bd745fbdcf87b5cb475645f84058282c2d661db30fb585a6c18364cdaa82fcd37c137d605fb7cf829241a4e1dc92a335be7e3dae0a492a338572412be1e0f3d575ee7e3d6e1727048b8345c3c6e16b73b8b58e7e3c9e1f653e8f9b67abb3f09e9340b5b67e3f266f1f05318318c106615e72a4f87b5cae3e546705948312416ba1f9304a999fbc7db21e9b0ecd87d74197a16bd0b59826cc10e61d8b0b8d85fac16361f0b3db78b78c3d921f5904ce8348aa93f0b5d0fc985b0c12a65ea50b4d82bf43dfa16b33add8786c2e361f6304495bc7e3fd616b30af39cc7aae3f1eb70b938345c196e17b70f1b85adccadd731f8f6b8fb64165254670edb5f47eea3e0c490ba49a14489dd751f8f6b9cb34b7222ad8a28fc200418920b5d0fc987fac10360c1b050d8586c2d6609b30ed985ecc10e61f7305f98262c1096094b05a585b2c2d36091b044d87f2c13e60953051987a742b3a08330fe98fb6417aa0893044a87c5419520a790fb182b1416620931270587d741a422e67267759fbe13867b351757877ac104679a6a5f7d3bb45f8d73efb1f794fbe13061e4eb1f7cb1845d3e0ad5047287d9416ca16a7064b824dcf2de4bcb1b1c8357457be16b30fb585a6c6152081b060d826cc3b661e4b048d8226c8ddf0c4905ae87e4c12a67b930fe982aa43e264a970fb15f3be14c60c63065e89b8299df08010b8282214194215d8a277c200418920c110508824c291df63a90ee55c3be18020849175c82f6c10761e750bcd8796c1736080705a0827d43b197b6f8fb293f62b6df52ad06ae5adbea6de36a8a5b7c59143c8a1e8ea9b7c242c16161f0b0b59876cc10e61feb06758766c926d656f974f827b4a62d796f8ad6898fab2df0c01052498f147bc20c3f0bc38211c148e179b052d8356c19b61e3b04ad82ac42d620bd10fe888dc294df0c01195885d72a4df1f190b61832e43f461605057c5b1be55b24acca637c2d7414460d05048285f743e320af91f84832e290df0b5d0fc98242c16161f0b0b59876cc10e61feb3b57833ac3b3608d93dd7c254c2fba1e230b6187e8ae75f0c490fc9856543eb241373b5785acc1566094b05a585b2c2d36783705629a0dc2f161db30be582f54112a1ec904a982ea43c460c84bb57c762c3b961feb309b832e2f55f77170aef56abe49be5316b557c7e4cc6b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4738f18356c2fb27900ecf0c579c3dae1db7607087e4b93c359810f07a1b83e3c30c010aeb85f5c186e09970b4b92fb459ce546d16e387e0c14861787052385e6c1ab60b5b059d87aec3e0e095b2f7689714e3c586e1844f877a412be1de70f2782afc137e16bf060e95f2c772e355104678b71c6a9a3d26e170c2f9c102e16172be58269bb9c30c0105248790412821eb105d885ec4124e1fd7051b87a5c2b2e0a9705f2b83843bd2158905ed820ec2f361e5b0bc3876ec5b8e3d490fcc8abebc1c31f93068bb03875ec270250ad99bb8c3b6622ef04cd8eca35ec30b5d3a31a450445de16fd16f78242b2ec30b436db079d8617ca1fad23f571d8610020981053a823d43c19db61a6e5828bb36c31de95ab07ad862b120c1d390572d8619d236a9068b87c2c2fca08730ecd9a23451f27ecac1b0c30042eba1db505da8317c2b9e1f2f0b2f83514a1bdf561ad1db31836ac30c1d2b4b7558616ba1f93069585cac2d661db30fb585a6c183625ef0bee7a5863eea1d9cd4b0c308c9f21c961e0b087fac2d66090b0af387b5c6d522f8f10d17058614c60c630af3be985dcc21ed735b77b98616ba1f930f6b8daa41a16370715549944c136667ef0bf587d7447edfa6194f787e4c46b20c490b4d87a6c133616b304d9876cc10161fab0f35829ac2b660d5d064e859243c92586d66309e29c9f21cc61a5e59d86c2d6e1e37068b9006b28c30801062482d742e26b72142d082b242d9216010580a9e841526171b0f8d8226c193616b304d9876cc2f661f6b05f585a6c14560c1b0f958298c18c628f934469a82da7821f5d1c878348b4f430b5d0fc9a76843fd6081b060d85acc13661db30f1587dac2d36091b0b958226c2d268d4104a987d8c43f215e30f5e9b37b3b430b5d0fc98298c18c617d3057e87e4c12a624f70b4d8ce8c2d86298ec2d0c2d75e9420a930b498b185a3422e9f1bc38772c1796dca10fe57468610020c4905ae87e4c3ed208e95150823242e02b6a105318318c197a17d3057e893db6d430b5d0ff58206c183616b304d9876cc3c561f6b0b4d8246c2e568d413baa8578c3ec60cbd0f5e8783440ce0af4d150c7c7c6d526b6f04858aaa4531ddca18b59826cc2f661f6b048d8286cf9ddf4a1862487e4c2e361f1b044d8326c2d6609b30ed985ecc12161e2b0fb585a6c145617cb060d87cac14c60c634790878743e3e080105ae9a82c6d5228f90f00b4f043ebaed40c790cde1c58c22e9edb90c3114148a16450f22825143baa08d50b6a82755a882d7c16290a64843d620927052b8775c3eae0a9777a0a04842d660a9305598242c11360a9b0ed9821cc1ad61e0b06ae97db443f2d5411f119fb2c1a2dc52184088349c3cce17e77c608339b3243be21589082c3c2ebe082f43e08253b62431f1f40908313c2fee1f9f43e08773b02438581146bbbd037c430c010bae82a4c2e361f1b044d8326c153616b304d9876cc2f66087305598242c3c56169b0ef5835ac18360d730f958782c58c20d5d04afb1084143216190f0c8229c2e2e1ef70b8785fdc12ee0b7710fc8f88cbeda0a0f0407878dc10621de93f6b710863e3e8fc164108239c17be17570457aeb043b9dc8218af38200418921f9304a9820cc3d3ac3410bd18f88c1a9a09b10ad8878042e02170d0b44877831f8316a7064bafd04189dd7c18ff28599c18ae0a9f7c608787b0f831f1f0af3b0f0410161e0b0b59821cc2d360a9b1630acf070b020a92e9e0c2d742fba0a750b7e8783387830801062482d75f58209b10ad8876c4199215d70f0085c042eae09974e4085a243bca1de96f60a07042d2685810b4d8266c2d661db30b39834ac19d61de1058685c3413fa1ebd0bee607062e3616b30b4da1603bd830a930b8d87c6c2d6609b30b658332c3d4a179705ec8a4c41a32c6c185cc85f143b2dfac1c2608577b75830a930b8d87c6c113616b304d9876cc169616cb0b4d8332c10d61deb06b58306c1aba21f91f118277c3dbe7225532082b1418de1ee505cc82ee42eb20bd90b5287bbb09830cbf7c60fbd042d661e2b0b4da160415261f1b044d8326c13661db30bd9877ac1ad60c1b0f95835757e8321f91f11b0d0476f1ef4185ae87e4c1a561feb0f0d85c6c152616930fe98254c13361db30675bcd0416c617dd1370827f42f46356717577cd0616ba76bf0fb19d37c197a23a30bd170d0616ba1f936340820cc3eba17a376a0c2af43c1a76250b866350616ba1f9305b19bd73aa8308010ef287b9419caca410b5982acc1216169b50a09c09413121e8948a082fbc12de16f15a2064506c03a421d3a3168506176e3f250b9ba69043e36089b04d9876cc1996086b0ef5835ac18360d5d10fc8f88d4c830b5d0fc98254d8d021f5d05b1bba0334831f9305498778c12a5ca418fc9879ac2e362c61054985a4c3fa6095304cd8766c3b6608730ad987c2cbeda3f250b9b82f8c16c624f6da20c79c41301d4418fc9aa1043ed60ceb0b59876cc2e36099b163082a4c3fa62246d420cb185b602171b0f8d8226c153616b304d9876cc10e60ab304c585b2c18d6169b0bb985a2c19961eab0435877ac1ad60c1b0f05835743e3a1e0f0f27ae604113e1f1f04af87f3c3dae8d812b9fbf6047c46092705f38205c3b4e57ff7d407f6062eba085310fc8275c157e5fbf05a193fcb1b0308350f1a8275c3bce085362c08334ca7bdc581855f9cf7b0b031f930fe98254b73030d35059a828d43bca1ee50672a7204113e90817a4085abc16bada814b4087d742bce3e2310fc879bddd030c4905ae83274474608a90bd185af42c4996818af38f88c76f2c6818fc9820cc67c1fa819684887e43dcdda8185ae87e4c1ac6095305e9820cc3d3a17a30661832f413863e2305f38205c3dce52df36868b423390308010624826c42b621689048b7d20610020c4905ae87e4c142a0a67042b82ebc11de08b70b5287a942de2098104ec879c43eba17c56840ca39c13119081862482d743f261fd37d809dd54142a0a6704a487d24175e1fc5064e9cab43d32) (ReplayFast.packedGroup 6 0x1f352f2b7eec6171a1d8d0b3a87bd413ea366cd5d8d536de7626dcd0edb7cec63b6e8db12a0982fec100e179b0f2d82e6c1476083b11139e8946ffe1def314b879bb1b6354130b5782fec180e179b06ad82e6c2f0e0bbb1e937e6c7836292b0dcd8c2f6c1076179b0f2d82e6c2f0e1dbb1e937c6c7a3624c6d04df746c62e6a1f351dcb9795c137dc1b1b6e683314147e1de92f4b77ac69f223352cf58c28948c161624d758c2004158209c105987dac6198a0c6d25ba8df0456f6a6b19b7494a5b8d63175d042982fec100ee4b10bcd8796c3e6a178705e38571cb8021792e958c2fb5056192b1da58827b43b6e42194158c2394190617031326921b4f725ecb185fd8301c2f360d5b05cd9db6b696394b12259876db2963ff3104df792c62eba0bfb04038301c2f361e5b06ad8576c190e1e870bc382f1c2b8e0bbb0f368c1c42f260c79043c97104e901ff319aa6900ec147ddf31862485da43ed208e9067487b542baaf6314e9887b2416161db306758c5843b6ec331268083314d36635512992822fc6f4e09a30f618bccc2c5e20c70ad770cc69a02dd31049f8331498d9dd31866297a5b3a6308010624826c43b6209170662b94c411ae081d2f4b794c7a26231610fb585acc1196081d34d98d54415ae3c67063c87b0c1a32c6c10b4b744c618020c3714df9c82c6dce35710fc482b5c78ce0879056185e8442f60b7d19787d8c63dae0c490f649adbc5046090b0f858aaa42d660873066287fac3b3628f934469877d8462e231165f96f2c71fde2319447827b4ece5c23184db9cb7c1a6dfc3185818790d3fa2ffd15a18833a4122e6b6f35e2826db686394313e998245b28635a3b0edb790c612160b0b0f8585acc3b6608730ff5833ac3b364cdad418c2004149a758d1fe087b0c1322507b0ff582b042d661f6b1edc7ff4618ee0c370674968eb3fa36dcd216f7bf462bda1e83426873f46772e5056c7e8c3125dba217690fb4823a419d21ed546e8a774589a208010624820441822161104938229c2cce0be733d68fd1c164e0cc5617087be4183a1ec321cb82b9b3ba3add106247b747aba20d5cd6e8c2d9c12ae1ec8c6e8c31242d4e0c970f647574769a215e7062487e4c193a1e490b5493ccc49ee70cb051987a7417aa0865044f830041492095f7f68879042c521fd759687fb461802175d6b6882864154e170f0b3b878dc141e5ad7040775b4610a6cad106698305c3fae1fbf0f1f82d3c2e7e1fb70ef4833156ac1cad1855f8779d25a2b2d19bbf8867c5bf592d1de68876dc3c9e5681051fb33441a7dbcd1845f831dc3e9e093f0ef4b3346198a5696c668d5a04772e565eda68c3124113a24f70ace8579d89a31ed70f6461347ad2209d50aea87d5415aa15e70f6bb7e4458c2a5510f8f82d743f26f551103c8be64b44a0d5d3c53b1d4418c629ef041988bbc2dfad56104a9878342d3616b30615998938ea30c4905ae87fac10360c1b0b59826cc3b661f7304258252c3ed63e230f25828ac2e5617dd3312b1d843c1a1dfd236f85bf42cf20c850fd490c5beaa3f56114f787fac434616b3674869547dca2d9517ab09882dc7220d5ceca8c31243f2609490fa48294d3ca20a630631a294502a216b30695879ac5dcd815185ae831ac3ed6a9610bee67947cca20b5cf728c312416ba1f934128825243e920a535528b99463fd60c1b0b59876cc18d61f6b0b9585f75d2c20b0cd528c318c7f828a51f12885acc3f561e6b064e83573c4a30b5d063587dac56518251903c8987c5f320d5d3c538f17c10020b5d0ff58206c183616b304d9876cc3ee6084b04a587dac7c461e4b051585cac2fbac761058685c342dfa1dfd047a82f0413820cf90b3c9c24c3da20c84efc8c312416ba1f930faeb0e44974a2c6106aea4e442d8686910531858543fd6081b060d8bfbc2d6609b30ed98f88c2ee61e4b0b95ac6442e1993918f8fb8e479d2216b322aa70e47432216c3053187fac10360c1b050d85acc13661db30bd982acc3c5617730f2585cac16d65a251630835743e3e0c4905ae9e29c7c4676250f06ac6462b7a087504fc82aa410a1a191c74887fac143616b30bd982dac58c20d5d0f8fb3a467c46f560c748cce8c197e1f1f7ab075a4618921f934a30878743e3eca90c348c2d742d860a631ac88306c2b7a1db3217872a4616bac9610622829142c8a1e450eeaa4f843eba089f0f27b4244b302cc917c487b2462eba97610429732461802175d050c858643c320aa7044b85c3d892309774f0082ddbf1230c010524877a50822094105d885ec42c521fd775b0828dba123ef116f88bfc451e2216b7068bbdc43fe23092705b3bdc43be231eb104abbdc43de2308a70b8b878dd1e23ab1144887dc4716221f930af3aac453902080b050585acc3b66169b060d8254c10663122d588c8a8c500623a2c588f4c4417ca8d11063b74c476a22fd110fdb831dc1a6e172766887f4471a229d110af3a24433a230d270beb85a5d9a2349e37288634462c2e0c3744886d44617ce15d7448885edbca230a49748887edc166e0d3704db8b39ca8dabe10f488fa845122217d7488862447dc2223a33a319bb8ce04991118b4b8b39ca8da0a4904cb8235d7c2337936f08e18442fa22ccef708c7e4d902216b3040587eac3cd60d5d0f4e8327412a62ab92c366184618020a490ee885f45b8220d28f508c3004149208170ed38269c15ce0d511673951b42e621dd10be8834a43d2adc11d60885e647962b5e0d608d672cd8ea1e850b4282ee42b76253f052d87ccc2bf63b4ec208c257c3bce1e0f04dfa6046157e1fcf0b5f95f2b90230ab304859c0952281b0118600a3f842eb99011860082924148216410488834442e220c170f0b85b9c2b4ee76104f363f86143216190f0c85c3c12ee080f05bb8283c10627ed6fdf0c214c3ebe0cdf062f87cbc2cbe8361278b87c8c6f9e0cdae9f0c20c547c193e1ee70b2785b3c1a3e18524951b4e8da17310694829443caab5e10f5d894fc2f361f233ae56d786180220c716e387e0c1486)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b04cd85acc3b6617a9040592d5d101216890fae82f148d7d93c9862487e4d1b921f150f648242c1a1616b304d985c6c14d651e30549637263f26d5c95ae4ddac412a5d5c98fc9b17242d661fd342847172610020c490fc982fcc12161ec90f9487f4ca79a0a9b04398782c2d129ec904c4787263b9617cb4a6487f2b03931f930baa920941466eec8cf64c2c8413e1eec9862487e4c12a6169b0f4d8266c3b3616b304d9876cc10e6080b054585c6c163688090f8582a4c3d92e2c905b1859c59a12d0813c9478b2616ba46bf0fae87f8b05930c010bae856d4176a0c5f0ae783544a0ce28d90be67d3263cd60d6b05b5a53262d661db30bd987dac2d36089b050dadc23b1931ebf5aa4a35253a921f1f406482a3c15be083f0b6f87efd8c92bd4941a460327be929f490f418577bbe9315ed0aef67d27ae9215def7a4c270c5d5e1deb0af1826cc3e360a92eba4c76b42c1e080105aea99242d6a1eb506808220492c66397069585cac2d661db306b58c63c1aba0ad505b28f88d32918349841f876b5dc91bd498ef68779418ed9d4984878357c3bbea64905df635261002168142a46d52610020c8172a4655265b461f92f2a4c2a0411cea6490b0b6152610021e810baba9924186d99498bcf8863c92c60d2b059585cac3e5616b304d9876cc2f66169b0f258246c1ad60c9b237783573dc930adf46c4820fb9c930b950ef18dc23ec931ded063b6d9262eba08030ffe83183cc932cef7bf8699263b5aefd0e324e712415d20bad59248577bb49322272b40878ec69622dc6e524cee5c5b8e354d282b6c92718928d8904df87b5db89248df0edb87f3c3e8a47caee24c5834a9419c49fa24b312558931dad0aef731262bbe8c498ef6a3623e8930cc56224826fc3b6e1de92be587f3b889308010624aa624149a15ad0f6194b84137ead893905a2e251b129b8905818d69c141a1ed70fb5833ac2dd616b30ed9821cc2d560b0b065587ecc3f1a1f4d06668227417221ec904c0876a412428cd10edb66e2640f21db70ef487b5caabd8b898f5b85d5c3bd23551042487e2507126b6f7fd860e2618020b03043c831e42f420c2116a66b62613da4d0146c4e134416061f0305418d69c3ed60ceb0b59876cc2c961dcb0fd5879ac16168fd0d4c4e2a24135ab18905819e29b63139a895f44826dc127e1de9060e8d534fbd2cfd0df44e7a25f51284d0cf44c7c0c150635a70fb5833ac2d661db30b258772c3f561e6b0585a3f45f51309ed0edb877a4872d9a898f5b87b7c3bd24d0121cb62a271912ec895e44876b509a209ed04df876dc5b8e1de91dcb6f226107e1edf36998277bd913d0890ed6ac22509a18c898581b5223e9131edf0fd68277ba913d0890ed687c0c150635a70fb5833ac2d661db30b258772c3f561e6b0585a3f45611309ed496874226107e1eb70f6fa6d8413bdc0898606affc43d5a09ad0ad6a6c233e13596f59047bc2610021e231bb19778c19421ed0db84c2d743f26525d18b085a4c12a615e30be985f74197a1fa2cd84f4c247bc20847052d878ec198a36e92cb774c26198a0a3f7684834fb46131ebb0add85e6c14b60b9b051d85b6d4d61ed098600af0242eb9cd09840085a6c133679290b59876cc2d32080b0ad98d1730a131e1b0b8d82a4c19260c830fb17a4262eba1ef504fa824f5d41239490bc374426169616cb056287a9342138e090b5985c6ca4ba08eb0575826cc2f661ecb0fa5ad8231c130b4b0b65ad826158a16a4eb04c202c3c1616b3043987dac2d360a9b18b098f351a820a92f504c30042eba1e750b3a8b4c3e4136eed06946c8261802175d6104b402578120bcee104c5f3c6aa621531ab16f026bf8a4b6d3912bd02410f21e750b3a8b7c3e8130c010bae97f1496da7225063cb6024131a1ef504fa8a353b0131ffb26bc8296c2bd216db21f36202619d6089b18b098f33a013355310a98b50ce7be8008e004c20743b6d80098b5887f4456c5bff1fe18b7cc5dce20a4d75b8827b5ede2ddf0fbf8c7e4d8fe2086305318320c1066d3f0e3f8c2b0db7e2d3f118b0bcfc3b7e31f6b067585acc3b660cf305859d57be7e31f9304198318ba7e31f9304a9893dc2d3617030b59b90c419e6755eeef8e37c481ea1ed73b99830b46f8d8df18f6182b0d9de240f50b89885ec16fa1fcf63588d5343e8a91f10ac6877d456626f2d063c8c1c43b7638b5342b647c7bde20c79336d85e643f321787323382dd3bde3175d0f5d876ed1de220fae778c7b5d28618ef18b3e991cbede309096578a9bc4198a69b3069f69bc6185a1ed714c3879ac1ad616b30ed987dac2f5631fae578dab6cc4166c5f4978830b4644d92f18400a23c5e1e21ed75fb882b0c6b520c630ff58206c1836161b167785acc13661db30439822ac5e3e1eab04b9827cc3f1a17210ff082a455d62165d0466623c761e2f0f18f6ba6dc361e330a530ef8889c2d5e1fcf1dcb8831c7b22f070dfb8c298c3fd6081b0b0d85acc13660873045587aac13e61f8d25f78200459de09810690824c43d223ed8cdb8ea0c44c3deb71fcb887b5d5ae2a3710f3585acc3ed63161282fa0dc346e3fd713865a0dc7e3621db6feb8cc5841906170306758e404b6ddad718484b55c41aba089d2259982cbaae31f930f3585acc1216169b42b8d9f8c12a5f971b105b90c41aba089d6f38bc5c4a0be1ed73cb77c5c6d8be1ed7062487b24f4163ed90fd48298c2d66174d1c7c779c612121ed7226d7b9c63daece70d738d5a054f61ce71fcd8968ed00e20c2d6038827b4f14e0cc54e38826dc1a6e40f51aa6a49c43d761dbb0bcd8796c178e15c718389a15b24e3175d063c821e4418e66db0fcc884cc3c063d2ace38f31c4444e66ed0fe7731c614922a111dcb87f3c42a6f07105cd87e6c2f36085b05ed87aec11b61f89106382fc43fe2163110157c1c618020a49336d876ec3cb6083b10cb701c6f14ef560c038eaec55f61ffb185249ee7ce0ce09c905949767b5f63f56104f687f3c147e0d3f0fa285eb5d962fbb0d3d8d31b4772e) (ReplayFast.packedGroup 6 0x1d8905ed820ec2f361e5b0f438201d0cb1c65984629a4db0cb3175d0b7a8ff3c15da76210bde85ff46811ca5984f6857b413ae095f6e2c856b43c9e1e4504c192b34d5b62ad9362f77166f1befd990f56826b4175a16bf0aef828fc1802175d0edb8793c1a7e1de904c187d942deabf993cb99135cbf8a4b6d1cc09591c2cea0b41066d824f43fe2179b0bfe916d37f33175d049a85d14118a3b970b5787f3d573254130f46859d4127a17fd75cc877bc5612080905ed85e6c8b69eb99a36b9cebb57330bfb040385e6c3cb60b9b051d820ecf44a59010ef791b5c3cddfd99a9f798e7b7b3317690eea8daa5fd32090b058587c2c13da095d0b59876cc10e67eb30ff5833ac3b363d734b548c2a493e628230fe1a0d8413ae66f3207a74666167209d7474c786676e42f560d0ccc56b58e52b721131f7fa662baa1dd56a148daa33d330b99054a82c94650e0c78c74ce71a4188a0a450b22825143baa16d504eaab4643d5a09ad0ad6876b58e321fcf0aef85d7410a69899684c832bc155ec5194f8483544bf8a2309362782cd43faa0a35066d82b6c12f2179b042d82f1c2c4e0a7b05fc820143f320bc3253d824f33133175d042982d0c2e861f430f1f89ba42e7dd099e28c9351d3e12596f0feaafc6410620d3edf8cc2ac419b6179b0bc385d74147e0d3f0b7a826343cea16753ae585c8c1279c719860085d7410a615b505da8573c3e5e165f062f87e7c10620d514164822c419b60adb0bcd8216c147609071b7487f342ba6fbe0d68cc7afc12bed1e90606a14642d5e1fcf207a85afdf231c519869a9cf7b0a33ca1904df7e4663bca1de94e0c9877dc2323de1385685a34148e1db906ad8f2055801e11990df8831c3d7609bb0bcd8216c17361f5b0f3d85d6cf7b60a8d0446a58642f322e60cb0cc3004168217d90ee88318451a217311fe58aa442be209851be5728663cbe2c610af387b5dc8321f1f0b5fa30643cee0d770b1b877943bd26adece0ccd544542220c71d888bc1b1833b7210581a9ca4a366b129540c7906612121f1f440c8583d6e420b035394946cc2d7ea819851fb31a584118819869a87f54146a1ee50672befa410020b5d0ff48306412021f01047b9f2e58fd216b30b398202c3cd617e120529ab344bf24ffce3f4c242c2d9632a6fdf4edc842e060c830ed18c5844c9aa7293a3187dac19d61f1d0b59876cc2d3a080b05458232c3f560b0b1473879bc2d5e42ad051f87f3c14922309066d85e6c1476b9e90b128804da1d1b9e98624831c411526eed05248354446120cdb1ceb82b6ba3d30c490524ad5251a929d4949b4834d43faa0a350ef287b9419caf36962b4bada5fcd280e90f5b82fdc3b9e0c6f6b04beb042e060c830ed18c5844c9a74630fb5833ac15d61f1d0b59876cc2f66169d05458232c3f561e6b058587d2c51cefd7128d990ab43dbe09df1611bd2241aa22ce121fa8336c15b6179b042d85ceda1d29eb10638822a42b52f208e874c7714193a16890594823c4f9e180e9840082d743f26a6490f4185fa43fd20c190b1b823dd9c9209530b4d87a6c3b3616b304d9821cc11961ecb0f859af8bd6d3cb697b24820fb96d315ed05f687adbe6d30adf0bcf857b5ead19369d1b4b7d24137da369fab4af5a42d3eee6952b46f5a7dad21fbf7734bf9a3dad38d690f87a99242fbd8d69d334a95a3ead3081f056f85e7cef5aaa6924b1695a772d2c569857b8767d4c92161edcb4ff9a42c1ea6490ee7adc841606316110a98d54c3ed616b30f35bf5c4a366266361047f9a6151e083f063ba79a69e6684d0f734c7c7d4cd20a8f056f820fc2c5e15af4268877a5b8d1a669840082d7524d216b50f5a85e7cef5a1e0d5534c34ac3e5616b30bd985a6c1936b3c0c934c77a584d2160f5324709a617ee08af0ee7adc85b8d30b0325f6671a7b1920c0d0f5fa31a398d3086d7684631a6137e0cbf6034ba1a5b0d215e7040087c7dff521e816434b0223b0d31f27058bbfea3d0d30b6704abbfea390d308650ef287b94122e1d97067482fb5ac129c80e034c205c2faeffa98f8fb9aa42ed21f690474833a415d20cd50f6a857546d52090b068582c2c3e1616b304d9876cc10e60b730b2587fac11e60d4b06758766dfb5215ad04ae8797c2d7eb9a96a147f6a7e352ada90f2f85afd73527eb2d6d4f96a4156a08df052f82adc10be086d4894796a62d7eb9a96a148257dae5240f4dcd4c57dc2c6e317f0f3b87fdc3bca0cc5396f7c6a610020b5d12fc8797d2d521fe9040c857dc3e1e1f010b1b8c5fc181e1e770f6887794198a0b053bff835db2d533161266d79aa77252b2a90b078257dd5521e5f7394946cd80e1eaa985f6876dc3bca16bf0f2faffc36553160f4e548797d85525a3b415470aa7a56282a984af85afc3b6e1de55ff8672a6149afb290f2fb9ca413da095f625482c0c3b6e1de50b5fbdbc389531f93356d9b17dcc92d7290fdbaffc410ca3f25228f8318c10660801062487e4c12a67f5f0b4d87a6c164216b304d98260419e617f30fa087bc417520930eb94c77942d7ebff0f394c98fd4e531e5f6394cc5847e92fd70fd94c242417da08e5659482c0c3cbe44b2e594c312416ba796f2477833743dba952906ae8c63c721e16b315e28202c3c36171b043485ea42d260bd50b4482f143ec5952985b59444c2f669549050d8318bf2531e232ef16e4a63d5a09ad0ad682eb43cbe16bf6094b44a562531de50edb744a612be9b08c894d8f143bca0cc57684704a617da08e50b0783125c392d4295b14859242b3a482573e482f536c530c4905ae87e4c3d92b429741482e543bc60bd50f8a822550a12a1090b59820cc3ee6098b04258252c3ed6d109053c8c584a4ba16f177848226c13b21db30fae8306dde921fa2da14ed7243f25d429848582c2c3e1616b30ed9821cc3fd6171b06758766d6e11e829862487e4d9f92170306418c58449ee1f6b067585acc3b660b0b0ace87b2414661fd305ea87c550a11cfc98624a072417aa93c90b2485675cf930c4905ae87e4c12a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac9057387b9d640a0b031a9085e1c108e0a472fe285e6c14b60d5b0b9a823142e8a0bdb0f1d8256c134e1da7630285d9412ca960591df82c9ddc7217a6e302ef01419d21ed511df82c9ddc727a250bd38219c16321f5918446c817fb729bf905938269c19d217655e02bcfe43b4dbc058fc9ad01411d60ceb04d9876cc1a96099b68dc6d0163f263cc9640285d543f2ae8050b618254c49ee1e9b15f8bf8e3d00b1ef91cc8b7ee3900b0b5d581c85f75bc72164b0f2585acc1366169b040dac1e3fff399790f8fbdfe3bff31dcb0be585acc3b661f6b1e64ba0e3eff3abf973fc6dfe6171a1d8d0b3aba423cff387f9585c9aeac2f9d87f9edfc82f3c118a48fcedfcc7f3d37f308c52fe298c5b57f3b3f9069f85abde7f31745247e6cfe7e6f2dcf95b7c833a42eca1e5f48fc83124147e1ed73feb879bd2bf20895243787b2484321da945bc657e616ba0bd51c848772c179617cb0fe5823642d6609b30ed985ecc3ed61e4b0bc58286dca7191f98baa87e543f2609530b4d8266c2d661db30ec58592c3fd60ceb2937bebe5bf71b6f9f37c826dd2df30a1d437c79be771f215b7126fa1be63bd27856fd7cc7e4c3eaa17950fca8254c49ee169b0f4d823642d6609b30ec5823cc1a960cb90b5c85de4862efe38ee7cc220c2d068f795a7c82b5c11aefdb9048b6d3e6147ef8f91b5482c2c3b660ceb0f2f8f323f1f3d8f95c7cff6e43b6dd8f985ae8297c2b6e17dd050e909043bd21f6b057598e9c2cde16b30bd98212412ca1715058c91b5c11961f4b06388c68b1ef30ce90bb287b5c3cbe0c4905ae87e4c2fba1f6b067585acc3b661dcb05858266dd772bbb8c5bcd2dd4f2adf379840082d742fd21fe9040c87c043fee0c0f4d3cbf6e42c6e176529e29aaf4174615a342bc85acc3ee6094b0b8287c142f2a1ed0c2bcc2dcc2c960af9044a9ddb332f3080105ae82c0c6a42178704238291c2f360a5b06ad8336c17b61e3b04adac9e42fd21fe9040c82bdc3fee0c0f2fe28dba42e8a0d774d3c832e4a78a0a650b1b823dc143a7a24cd3cc7e4c3b1616b304a585a6df2520952d93cc31243f2683b949dcbc1e4102a0c150b0a8215c1292091f058f822dcbf8ab339067485d942e8a16cf1bc38e4241a5e1dcb0be5823642d661db318b882acc2f16171912037c1e63daee078d83cc2d743f26b0393dd7781e7ff7215b704db8937d8771ffb9867485d953f71dfb9a63787e8b3f7336e9599cadee413da0d3f61dc828fb6f73e8390ed982c2c2f96099b0fe7b2ee5b772bbb9d5dc82f53b7730c490fc9baee6112a3ad8d5dccec7c3f25cbb9d9dc830fc88ce0caed9dcd4a5c2e8a16aec9dcc217c14be1fed61dcc5bd4f1ad83b9850e9f293fb730c01050e877a56272d13925ba98e9ce1de095105fd87e241ae21f310bcd856844d8d85b9859c82f943c860abf58dc8331466e61fed1aa6b92c5ed61b1b98662a46e3a373376304a9646e7a5721ead475c87afc197e15e70f8f8797c2c1ebff0f75cc2c9c176e08b7759c63ae62c8a1fed0fe7951b5d962354d48f8856342bea1df51fe18acc47e360c7905b6835b42eda1ebb0bcd8a6d3a5731f1f539c8b1859e721ebf585c87fb5a9720c0f0ffba32e531729f39659c632e6148a164530efa42e3a9731fed645ca7ce59672e8b94c5c8217c15ce08d76738662e63d8652e0f45cc297c3dcebff0e45cc29142c8a61df505c6c2e6135a15ad061f642e61aeeff390f3b682e63f9e16af2a36afce3fe7321bf5f9cc831c7b22b338cf9cd9bb4a8da354d599c73ce62ed20ce90eeab6ce5ce723059043b79ce660b2eb38d39ceece43fda16f572588763376730a1d573876ce6477e3f9905937ace6156e1637604472ce6139e09a70f3bb0223667336e9230b74ce61802175d1e5089e8416820b9b0bcd87aec17f655a71fa0821e43b1a090325377d4e6157eb539e8cc832fc3e3ea538f29cd49bc2fb9a539f09c826fb8a731f6b067585bac2d661db30439833cc16161fb319d7624e6e59a6adb156c6c4e6950ed1398ec68df05d211e1398f5f8797c2c1e15e7571c7f8e6144608d90f82778e63e3216c30b7c7b8e613ca37fed71cc7b5d7b32a83905f682394f1bef4c970e4b50a5b87253ef591c8793dd0721db30b358306c13369439521c8f76364730c490f648793dd0721db3060d8266d48723dd91acc770e610160a0b0f0585acc3b6608730fb585a6c18369838ca1cc31242c924510d21cc2acc3f6616b3043985c6c2dd6b708cc1cc2a6d6e11e8398ad9912b35073ca5950cca80e58012e038d81cc2364144635493b57780e74c9215ded01ce00e4f1be73eec01cc7ab4135a1dad05d6be764109e0b4f054b8313c126e0a4f0b27877a50fb21e750b7abc3630fb30c0155acb4f6410ca1e6505b28763c2b1e73a70bf882dc46a8dd3d9c1eca8f64188afcd8d1ecf8725a852fdd8c1ecc24d5f9b1fdd986008c19c18920b9b25b685e6c118a0bdb0f479c1ec5612590105948763c2b1e6ab70f647e7663c8a09830fb285afdc2b2095f051f85d7505b217350ef4857a43dd236e90f5b856dc9af20a3b0b1d97f1496da179b042d8d5cc19b61e070b83aab645f9e16750f3a824f4a7ea0bfd05e8832b4139a08b0d56cc30042eba1ef504fa8d024168221490ede8b1a42e5a08b0c16cf23642bbdfcd9860085d7410a6398125b695a5c19b60b41057285e6c3fea0bd10ff88321c3d0e0ac73309879b4bdea08ed0f01824cc1625c8d98edba03641a7df0d98f469591c100e09350f2d9491c107670bac06cc5bd418028f590f3aaad643fe20b415fcc92db31eb30c011fe79e5cc17f60807049a85e6c3cb63b973c3382e6c1076cd59337a8212356b30c010baea1564168209f505e8a55642f361f5b0bc3b3564126a44d76c04ad9243d1a17bd049e735663f12083b0f2d8201d32b21d8ccaacc336c17b63981049a87e230ab30b9b25b685e6c126a2888ccacc30042eba1e8d0bde879d4127a0b41040182f446c91e15986008292412820bb10bd8821c41a2e1f57066b85b5c3bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd65050c858643c320aa7044b827dc2e1e0b770b3b825dddc0217b905dc82c0c17ca8b250b477759782ca095f0ef38227db2c9cd65860085c4c3c8631b33af18831c3ba21ebb0bcd82e6c1682179916b876597ea7217136e32a45953cd2b1650faba369362cb09d70b5fa16e322cb0d170fdb85edda949c165e432a13443e06a64905818768cb30222a342328257dacca0b9f7a9c7599618020a490429af1943c2a0b150b2b87a7c3f92178f0f6782cbc63660d1f133989e4c6a7e2b630ee887aec46b6179b0bcc89b1b78cbac656e32c2d3c152e0d4f71526b19618020a490ef4a6044176217b10b1487f5c183a4b250ac46119618021641060b87a9c174e15a712159f52b90cb0c0170328590419ce1ea70ef495cfbc0cbb5a55fd2a56942cae0a1f4fd26fe97ea728b2505cf67e9618020a490bae8214c3d4617130bf2a56943c2a0b150f4f85d4c3c3e178f0f6782cbc143a1e430ef49a52c418e31b33af1ae6c410921ebb04dd877442f36085b1a1d82e6c2e8e1fdd05a085f0c60d18da58bef82f7da549b5a58581b96952b4b0abf6b527969618020a49042987854162a1657050f87a7c3c3e178f0f6782cbc3bca1de95cd88831c46e61ebb068f85e6d8e520b9b05cf8c6cc143a1dd1042482d043f820c2111ad75a97ea7217e504af830041492f2a505d885ec43fae0a970fab877a4143a720b0ac47ca962d7ed2a4d952c360d09a1d2a5ea528797dc54b82a542688360c3c9d82a5bc6f9cfbd6a72dca58aefa7297df8a0865049a834d42bca17e50b72a3493a94b0b394c52a12956a71a4a58606a99251b1184a58b8982f95564a1e5f632466296188a0a450b22827556a72171305f2aac958e4a9f256b4887c0c16061da3279988a8d5e499f258ee7bec94115daf25c792877a530218f25869b82cdc136e546d13c99278d964a3792e392c273c2e5efb2596739278ca8da9b25e9f0b2c958649ab258606a16e3964bde11052462c974332e198f992f6925664b5bcb060e8ee5d94922dc7271670c963d460a5d055885cc46f260a5105368f16d6bc1cd25c2dc82fdb1a4bbe2505db824dc2e6e37470f9b822dc122e0ab7059387915224a99258f189cabc16063cc90fb5b80942d669b45069b644963d5a09ad0ad6856dc136e4d0167e26f89618921f93571287875cc49ae2585338215c103e099f05c787915bff23786f312c7afc2bce922505228791496de098f064b87fb5704a5a0b05278a00c2c9e086d3f3a648961002f8250f408325c3b2e9c810bcb87fb410160a0b0b59876cc3ed6169b0be59aabc799216972d058235c2b5a645efc12f20943c9db8258f56826b42b5a164f67e28293b904b1e5f55c287ab4135a15ad0ff6b7f13c04b1f6b067585acc3b661dcb04cd9aabbbf8b0d3f67e2828fbdf8b0cbf5be28793b9f8bd80925b697f14dae9b7c58f2287afd2f8b8d056bc28583d1b8a0ce96de2a7614116ddbc5a82faaf15db0a0b26d5e2e8f143cae09cf055bab6146d52500d1b838297b478bbdc56ae28daa4e8e66b6edee2eb714cde6169734a58235b5b8b0d372d05826db1b8bc54549a287b5d2b89d5c5f6c28245b2b8b15e70f2f87e4d938a09093cd9968ec3b660b0305858266d0ae1c9c5cba28937d7d8a81c576c2834dc2b6e09b75562a7b13038b8939629c8f3237d8b2c733f6d9b1bb3d8b175d042985eb42deab7f905fd8201c2f361e5b064387a1c2f0e0bc70ae3879b460e24f6536af929d3558b085305818310c2f0635212566a24e42f0e1f8704238311c55b209b70bcd8216c14b61e5b0559856ccfdb60bfb061385c1c130e1fc70b4385acc3b6615b70f368ff3c60e21feb04cd85eb42dea1e7575048318c14c649f336af87f0c19860b370b69835141462099516f485b34139a1dd306718b75b2e8bb345069b96abc118a0b031e6487dac2d669b458f358937cb5ea09b72d06923f42b6db345850eab614b55d934585338215c103e16cf1bc38772c3f9616b30bd987dace9660a1b1e64822dc103a500d34a582c7c4c22091ee2a2c5d9414ca09655982a9c15560a8945045bade14175d8945cf2282c0c6a42178704238291c2f360a5b06ad82f6c3c76095b718267917688af6454b7c834dc49bec244fb22f5915127265eaeb22c5a0c79921f39163987dac11d60ceb0b7585acc13661db30439833cc2bd61feb37d6829ac16161fb319d7b7ac3848b7b9f044185a0c799208c52d7a87dac19d609b70b59876ccb1bdb44584f69095c2e6e0d374022ae114799235d944226e116959a8939156c826dcfdb641a30adb6211679921f6b0b7585acc10e60cf30fd98cebccc418045bdcf8f324118a5af5247e87dac136e0d3f0b59879ac700db785850eb0a13af0b160f6f82bf61412120ce965c28299c10ae081f1bc389f24e965ab85a96b968eb970b1ed70af3831243cbeff052d1d82c0c1106168330919b2b3fb0b1f1f66c282add3b0b0a1d76c2c953c84adad8585819095b9b0bff055842a06154b0a091714dfb0a15a509a585e4c28937db30a0b27614285e9bb30b36a94d82881e5650a6574e4c2c5c5416329185126fafa143b6d918584008312418221611067c606162c9690850f256fa17190a8a8505818f3243ed60ceb057585acc3b6617b30ee58266c3e966aaf0b6293a5c62ae0c7106b18ed1c109208b53a8062a1640f242755942cab65ff61d28584008312413621db13e2f70a16848279e51a9085e1c108e179b052d82f6c3c764e20c642c2004189217690f6a8daa413621db1274b8765cfe0279e51a9085e1c108e179b052d82f6c3c76ed04d842c232c199690858b59826cc3ed6169b040d8cfa3fe0b0b0b2a398aaa3be0b15d50bb28299412cab3055582a9c15760a08ef045b9af2c175da70591df82c9c10ce63e50bd36ec163c625aaf4d82c2c0d2df21db6d582c245c3b2e179714df98f93660b0ab70fd79af2c15dde3058f188dba52c0aed052d5782adc3f5e0a1d771c7b416122e1d9714dfbb8e31a0b0801062487ab4135a15ad05d6bffe419020a810608828442c22) (ReplayFast.packedGroup 6 0xcab5860085d74188a0a450b2287915916a0be9050c858643c320aa7044b87bdc2e1e167705bb825dddc02c4b50bfb876b5c72a1de56648712d6181a0bb9069a87795d52aa95504d6856b56021c8b58600829258e6a09410f58830a4124e1f17052b8355c152eaf357a9c82f943fdad034d79ac7d5c3b5aa64971caa5d94146e09090ef2827b5cea9c7358f8f8583c3cbe1de7619a82d9c17ce16a70ed38269d266ab54905f2b8cd3266b16bf6bca78cd62d7efb255aa470cd7ea7217136e9a82f943c9ddd3584af85afdca6a15d706a7a6355564a80d504f6876b52ec9e5358b5faa4d5e26a0c970bab85a5c93c6f1e10ed6a9653526b16bf0606aac95df89f1358f2785afd31aa9f2504f6876b541a9c1358ed6a992541aa09ed0ef3ba3543c9dee358f22a18d413dad6350f0f876b56549d635d624a565419ce08e70babb7d930c6b15e704af87b5dd46a4cd70aef7a8d6113e0abf711a8577c3b5a64ed4aca858348bade2358b5fba0d42bbe1dad3276a56542c1a324f4272b8e54156615b30ef485acc3b661de70ff58266c93e69835065782f3c1a8a4296cc1adfde4ad2de8358aef876b4c9da95950b069bc5c649dd035860082924167298d50f5882ec43f620a290b148249c3e2e0a570eeb85e041082f5390b89b1f55f6aa0cc573aa71f562eba16bf0f56826b42b5a1dad0b6b8335c3eae50c50662bdb551baa0bfb04038301c2f361e5b06ad85e1c178e15c705dd8c1c4e24a4f64c6eac5d7410a616bf0ec68df043dea093d0bc387e1c108e179b042d8296c11761ebb0b6385aec12f61fbb0fe3821e418f21e79183882d642f260b93067185b4c1a660a130f198b6a41a71f6d58bae8214c2d7e0d514f4c9386d39aa1d8d1be087bd47b26093d632c85e1c108e08b50f1a85e6c14b60c7b046385b1c3f76179304bc87b8c13a60804ce6ac5d742d7e0bfb04038301c2f361e5b06ad85e1c178e15c705dd8c1c410f2b8e51dbd82e4b31ab089f746ac5afdea7217135592a03543b5a9b95066282afd81a9a0d5cbb2a362381ab16bf7992603562d7e0bdf66928239c3bbe161f0bcf833158c920a450b22a7c93aeab0be50bf2824dbceab0a490b5f858a5752a0a96fdaac24255aaa0b390f2285d94113e0c494dca8797cf3665a3b1e64876cc160616eb05859848c10e61ec90fd98f7648019ad55daaa8797c3c9e0be56aaa6d556113e9b94eaaac3314113ea9550f078275c3bce16bf4caa8257db529995585228591592a9a9558f07ac95392abd1550600829042c82a654e8aaf8554157ece54f0aac292410a616bf0f0a82c5413ee0a1f0f0f87b3d9aca0b2ee72ac30042eba095f532a828642c321e1962486995613ae16bf752a8339c17beeb6905f2a7c93d4abca5528fabd4e394ab16bf0b898779d5649b2558af383125a0aa0b390f228257d50aac45505a48245c2eca9c8104058282c2d661db3063587dac2d360c1b1e6497e4388ab16bf77b2aae142e261727068b85eddb949a8558b5f85d9c3cae0d5705afb4a93a0ab16bf6fca82ad42ece1e5706ab82d7da94a1f8eefcac5afdcf2a97650f588349c12ae0c970babb5e57ea721713559279e5612be1de76e32bd4e4157e16bf04eba1293372b0c0d71ca7ae5619d21dd5059385adc2c6e08b705db878dda529e3959630bea552b2a8d9552ca824dc3f1e0a77064b85a9c171e9e68c6cac2fa4114e1ef70efbada532b2b1e5f0b07aca934b2b0b390662bea543e3e08010b5fa3a5419020a8104088249c16ce0be75aa4a1345494a0be50581829142c8a1da704d38b39c93c616bf10dfa6c931d2b160f0f2fada5709a2a4a50f8182a0c13aa9765153f8245bf52b1ded0edb6ea56e4162dfaed4ae16e417beb294f54ac2f943bca168f05f6878dbe52b1f4f594af02258c91d2958bb4833a415d215d50f2faf253052b0cc559927f2576f8a179ede4ac292410a6ba15059cafc55fa2a0915058a8315c6d52090b058587c2dfe0a16b30ed9821cc3d9e1feb06758766c118a3cc9147c9adbc504649f30b8f8347c3f860b2f04189e2337e2b0a490429824742e3a15d71b548242c16161f0b7f8285acc3b660873061787fac19d61d9b04628f32451f26b6f0531927cc167e163f066187abc3f5a0d5104168b93cd241fd158600829243dae36a9048582c2c3e16ff050b59876cc10e61d8b0ff5856cc19d61d9b1e648a3e4d6de28230531927cc3f860cc321398c93c2d7e961504888344416220ce705d38279c2b4e0d4516848336c15b6179b042d879ec14f62084cb0afd4e596c2fa150f5b8d37d5b89fa15926f99bcb742ba2150f588349c18ae15d70beb8325c122e1de56044bd1254c921756d10ac29246d52090b058587c2c2d661db3043987fac19d61d9b53f28259c2cae1e9f05e485e3c196e1de50662a0054173efe993f598c5852d5209ed0af685c7c55520d1f0f0f87b3c5422c658c00af3f94160635a70f0f828744d0aff650b8f73f96d6de28f915548347c2e3e1ecf2a36b19634fcb93e50ff382f5c2b7e17b706a7833143bcaf5390b89aac9417be35a71554a604327cbf2e55d72b3795ea720ce70f0b87a9c62c20cc524f98aaa4ae7dcde58600829242e2617e574f282ec42f621fd7054b87d5c2b121e430662828749649e9e586008292503ca091106888305c17021dc9067387a9c143ad8e4c0f2f9b94149a6b6f134282c0dadca0a1d5b7282d3cf476173edb72ec6e5df89d6e58befb1924189de6e58b5fa1b94143aad88c372d9bcd564ac4e4dd72c5c9c1a2e1fb7049b87adddd720be57a9c7cb96181aa4a553248d69c13da6b6f0631927cc51f22aa90edb96605e9ca1e17051b87efd89c9f4e5e5b0a53943d4e66f2ca72c33152022ec916324713978c9266f2c272c360cd5b66aecdc72c7d147bc5d8e58662877a42e62720b066d82b6c2db63c81042485e6c10b60a5b04ed8271c8de9ff658436b4ce37ecb089f6bb277d963eae1f9f46d27bd96e7de1e17051b87efc2f7e16df715275d963bcef538cbb2c30042eba0c450522859143c8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe375048485d95bcead6e5549abca53c6ebf5395ebabb6d524eaa274febaf79d575c9bd75d49abb8d3baeb17137a9c675d778eaf5390b89bb9d5a2ea0c0d05aea15d43bba9335549a824d5b2e985758b07ba5d5266a1e4eecbac5afde2eacfc4f4bac2ce4197e16bf4d5abc5d613da9ca4d8bac34d55269d1758f5fb79d43bbe1eb704738587c17ee17574f3a779d63b5a9b94cf3aeb125f6a9ee75848485f943d7e15e71630bf6d418928a75059c8583d94ea0857040f825243e92161f2690876b4f159ca758f2fbb8d314eb160f0f8fa89d43cbe9275eb72876b55b11a275e81a8313c3f1e0c97609a6f1d62ed21f690474833a43daa0cbf0f8f82d743f2616bf4dda827b50f6a15dd0eee8598c3cc60963050b820dc10ee2461048582c2c2d661db3046585c6c2b660c93043f8dd1c143a1fdf0ed69bdb42e9e0cc52fe28b71c96daa309063c96db41a321fc50bb761ed7ea72fbb5860ebae543b5a34decddac7afdea72171351dabae542c6e0b270ed6aeb957b6a85b4d1dac579d0b6aadb57edac5f955269bdb586248245c156e4cb2f6daf5d555269adb58b5f93485aeaa15e772da829dd052a1636f2daf4a543b5a179f6b72616d6100289b50b408245da52a17e50ed6aa4d42ead89b5862487b24121616b305b98762c2c961e5f6b5ab5d555d6ad2950ed6aa4d5adc9aeb58b5f8c5fc14ee1e7706629e4abad6b080105ae82ce5f56a17e90ff4832e3f56bd2950ed68577d356b16bf4be2824d59f89) (ReplayFast.packedGroup 3 0x8b70b0fa4cd4171e74b30bb285acc3b963786f0fac7b5c2d7efb550f5b85eddfaeaa9355592ac5d410ca09350af285b942e6e99250f9b65bd7f6aa0ab6f37ac7ac4124e0a570eebbed541a2dbaf584848275d7eca17130bf2878c43bd20abf697a6cbd63baacab4e97aea4d585ea1e4f0b5fa0a5385eb0b5d0b5f82ce43c8acf750fb4823a43daa15d52690a13d417ba0d67040f8357df92a1dad694a613d610020b5d065fb43d42fd21fe90f9382c5c15ee0cb915e78daa3a1eb15e777ba87ab4135a15ad0ed68587c3dbe09df7ddaa6ed3deeb1f1f5e4a6bdd63f5ad774e7bacb1842c1e1e5f0f8fbb8d3aeeb9d75043285754197e8774e3bae4cd4129d87758f8f8797c2bce1ebf0b0785afdbaea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1dd5597ab79d43baec7750eef60fd71bea09ad0ad682eb413ae0abf051fabdd41a7d8df5f5cab79d42c1e2c610af3afd942e26e6f56cfa8795c103e96f4ecfaf87d410ae) (ReplayFast.packedGroup 0 0x89f0f078779c12be1ebf5d7aa0fd43c8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 3 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩, ⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scIncC 7 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 4 (by decide)), ⟨(sz.scPropC 9 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b47 : f 47 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 95, 97, 106, 113, 124, 128, 136, 145, 193, 212, 215, 242] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 95 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 242).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h95 : (2 ^ 95 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h95, h97, h106, h113, h124, h128, h136, h145, h193, h212, h215, h242]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 95/2=47 by decide, show 95%2=1 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b47 : CertH5.Sinz.extAssign p w 47 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (46, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 46 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b68 b72 b96 b106 b107 b121

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 120900256527653245146988680)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 112713566560397)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 64327403610133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15369789603) (.fork (leaf 15504007331) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4325727)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 942091)) (.fork (leaf 1138803) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 942099) (leaf 1204339)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201489432) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275231272) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139))) (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 942147)) (.fork (leaf 1597555) (.fork (leaf 112163608428616) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 13422714952)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691150412)))) (.fork (.fork (leaf 942171) (leaf 1794163)) (.fork (leaf 37716295688) (.fork (leaf 37984780302) (leaf 38119047188)))))) (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39864483934)))) (.fork (.fork (leaf 39998783592) (leaf 40401535092)) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5227125)) (.fork (leaf 42954826297) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5390985) (leaf 5407371)) (.fork (leaf 5472915) (.fork (leaf 5489301) (leaf 5554845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 5636775)) (.fork (leaf 5653161) (.fork (leaf 5702213) (leaf 5718705)))) (.fork (.fork (leaf 46981849669) (leaf 5735091)) (.fork (leaf 47116083781) (.fork (leaf 47518786119) (leaf 47653020231))))) (.fork (.fork (.fork (leaf 47787254343) (leaf 47921488455)) (.fork (leaf 5882565) (.fork (leaf 5898951) (leaf 5915337)))) (.fork (.fork (leaf 5931723) (leaf 48995361355)) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 5939787)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (leaf 49935000141)) (.fork (leaf 6095583) (.fork (leaf 6144741) (leaf 6177513)))) (.fork (.fork (leaf 6226671) (leaf 6259443)) (.fork (leaf 6308601) (.fork (leaf 51814277715) (leaf 6341373))))) (.fork (.fork (.fork (leaf 52485448277) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (.fork (leaf 6587163) (leaf 54633194075))) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1661059185ae412b63da986d98292a5b5308010f6e8dca43ffd39a985598212c2d7131a9840087b741966089b05c0834f42cc216d9043a82ae418960a4b0f2587acc1b661fb306d58256c3cd63a8113c04dca61096165b0b5c822e416460d230b3087bf4168623709294c3284590139298f6e87ffc115616ab141482acc17661e99044d8356c1a7a09c306914f0a6112a0d65054c8a0a43f293829853482aa2505308ab055582acc1b66089b05258e72411713bc99d648256a57931e7505064cf26156608aa91e4ce7247b933b2104554b7262eda16dc9ae4c7a4417a125c986dc829e273931edd0fff85c0c5b2121c98f5987daa7d9308290b2882e026d932ee1044d49b263dca0a689d64c36cc3db52ac98b5a8308265930db3058d48b26117209210b5c4b3262e360adc9a64c2acc159609f89c64c783451930b3b0b434c3266e9220c9853d8fd2616760dc717404dd26180209491aa4835041ae2172f11888ae845d0135498b5d895263d76082717404a52618020d49044a8264c3ffe17a50fd28219418ca0817050b87b5c1bae0bf70ffb82dbc2ede1def0664827246b222bf1048183414171e1ff91f0489a24144a17af17408371c2f8e0827059d832ec3d760a7b1ea849a26180209dd11448bc243c9122898b78882247dc217af1444858143f9d28898bac8c9443e8920898600827745e130a7b0b3d82cec3e760d3b06e3826ec1a821f3d1970825f43cfa0c210600834ec69213e0985108982419a23c089304c2254144a17af05048882641c22e809e04c58143f9e280906ba8bfc270130cb305c04a0262de20a090bd785d6463e12ff18f2482e8414f60b3b06dd4afc653e2297099f8c23645c4123f186c98be843d26169305318e7c617c61f5294f8ccbc44c4131f1840087d1418560a2b055987acc109616b313084cbc614f60b3b06dd833442c12177505d04e3c63c9228f1853d835ec16761ebb04d387a9c61c12771840087b7415b20cd911b8c34f417022d718f4d8d5c63f6617b292b8c32ec174e2fa094b8c200418021df90b02824141a0a08d50fe787d3c171e2dd1046c87d642eb217af10d88e4c43c7235b106a082d0417020cb30559859cc2e96165b053c8ea04152135b184ee85aec4aa21ebb041387cf243630801060087b743ffe0c831bb0834e41a7a0ab3064d87a6c2e961eb30fd9829e42cf216cb0bd98284411860c2305c085bbc3df20b410b66829441a82314106184e4c6180209dd0fff8e0c416820d41069d85aec16761ebb0b438209c3e7a22810b7782d3454213831840087b7417020cb30bd982acc3f660c73042587a6c2dc20d3d0f4c85ae25ba30c0104ee88b4414f6097b059d82aec1a760dc706c3835043e7a1eb505668783245a31e4904a485bc461a232510fa28a0442f5d30d1860082d24112a0a250f1285ebc3e5e080919a8c79c41ae235009ea8c7dec2d76231106a0495461b260d3b045d8f38416760cbb05f18229c174e1f53053187a4a64a308010f6e87ffc18560a2b0b1582acc3d660db304258326c2ee61ecb067c82be41aa2162104e182ae45b230c83069e4d64618020b491248858141a0a0a3905fd85fec16761f3b053d85cec2ef61e491f0882522592309491a48c2dc41a8124918600826841b421e49053d825ec16760abb06e38361c5d020acd0b0648c4616921e4904a4820242ce20aa89c88c29ec3c912911845c829e4422329a106254f8461a8216711b08c302415512611855c8e78411712a118f6e87ffc11863a8112908596c3d3227209c08c2acc2cb528118f0485bb43c9120118400822543bd21f95045582aac15660db306598292c157235e1863082d84170139e1846082e0253c31fff04618e68475013ee18f04879225dc30ab3048d4db863d6616ca9370c5aac16460bb306ad4cb861b2223a10fa74f3861a7608bb059d832ec114e0ba71870cbe842d2520e186e38fd8664421e4897b0cbe843d2537618f6e82b2c11360d3d0fbe833f415f13d61844d8326c6ac30ab30f598246c14363161842e82b7242c30a610bb082e025cc30d1505544d9863dba1fff0455832ac15661eb3044d879cc3e960d3d054882d0c12f1306186ad87e54176616aa97d0c364c11661f330fa94ee8615522ba1948085f1a674331a1050d48e863ffe0a1105c88ea84404125a18442879127343312104bc4a6863d661f4a98d0c7acc193521a1865d85f1a7d430d410f9e85aec3d7608269d50c5bbc3cb608c30f5987d2c12f12ca1859d8371a69431edd0fff8b88413861dfd0691827d412b6372186d9829aa4e430d3d1d90c2acc11352b21865982acc18e52321853c859e411860a909a90c2b04152125218fff859e4164631218fa5884863d661e5a9f10c26f41a252e21911087ffa6c430bfd0f9e498862c121e489d10c25241b8e3221859d829ea444309c3069182be42cb60ab305654e08616760b7a9410c792460431ff1055448086112a1fff06c882e443e9e16ef0bfc8ea02678309dd062185e0c3e792dc1840087b742fea0bf51e6085bf417021e35069e4bb06112a1edd069e82bf41226161306928318a79831edd0fff832cc2f660ab30fd9831ac2cb61e9b05fa8348c164616fd06de834f266833d41069148d062cb60d229ea0c7b742fea0bf50b1a85bf41a792941845e834f2628317bb059d834ea7c831edd0fff8340c3e060d3c9d20c352413261fed040e8337278831e4904a4830244883097105544e106112a1edd069e87bf419720ab90f12821624f032c8105fa829b42e69338186a48264c14a6165304144d6061a921f1f0677820a2530309dd04be8256243031fbb065d8261a5d0309dd0fc18360c3e793a818fff82d3411860b229140c5b34116a1e0c9640c7ffc2e9a1e830efa4e20610860b830f9e4c20617220d7104a48277414f6167b059d87cec1b8e09bb0f9e836d41841350186a082aa411762901865d87dea6203080106a482e3c3f1e164f05c0820a41366320186d98242a44030d490fa78273c105134018400835241966160b05c08287c1051) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec104c648e5610020d4904f085f841319259584ee8371c2c4e1f3d05ba8780a7d2b0ad9046c878526d2b0b63064949a56112a17650f424aa563dca3295844285912452b170904364f2562dc21f38964ac22b43d26280505a34e2561b260d3b045d82cec197608a705d389c563ea62fa118724ac5610262164998ac29ec1af60b3b0f5d8269c3d4e391597d08324a522b089505d185e8c3f9a0b650f424d856100216b9045c82484642b1f6105c0488567a7216b914dc8366415c924159e9c85ae2702b0c0105a482cc42e6216490fcb4bf961aca16789bf2c7c443cf127e584ee82dec3ef608fb059d832ec3d7608a70be385e9c74c929e58f6e834f41306089b05598366a6dcb0a0d0f2e8258c3d260a93045985ab4173a24e49a72c5ccc3ea524e584b185cb271cb16631472c229c3d2530e58b3187a4a41cb0de30fa94fd961b8e2d25059d822cc114e169295b2c5e9c3d7608fa91b2c364c16f608fb059d87aec114e17a7131287c4a42cb1ffb11128201a5ccb0a090f244d9962cd20aa89332c5f3416693a658f9e8a9965f4232249932c246c4f4a16dc9e32c9ce458cb3d391fac4d196180209dd1140878342c1a1f3d065a87dd41a8137a5859d8231a4f4b1edd04c987ffc2f36165b0491832f4714935a58bf187cf24b4b0b750f9e4e69613ba0d930b438361c16760abb06e38269c2d4e1f3d1952c7d4c5f4209e30b494b296167609a69a52c220c16060d3c9c52c5b4c198528a59ce48b5c4647120a586008364c1a7608c704d3835043ea6177506848378c10d92d2586c98371c2f8e0b3b065d8229c174e2fa10fa98378c2d2526258b3187d4a744b1e931512c258c3e7932258bf185a4a444b0b3b055d8269c2d4e30e09212c5a742fa538258650832e2504b39c5053d4c0962fd6091b19e24ff163cb60d5b0f5982ecc3fd6171b19e2c2a7419b923c58f718784a7b8b3e2106614b7162cb62d45055989de2738b0b3b0f834a7163ee20a6898e2c369412e209491762c29a42cf61f3b057d4eb1613ae0b3713f44cb16112a1fff06e1828543df134c585a4821442f22169f0f7782aa2418b09930b2d8b51415661f1d04ed8254a568b24e9056e4cd163ffe0d4319224f5162e0a1e8496a2c596c1ab60ab305d98582c2e3624e90b6e4f916113a2e389722c5b442c5d3645866a89fa411262a459c0282dea648b0883059148916112a1fff0bca893a4608a0d229c22c2c2417892845855987fca608b38110b05481165dc20adc9fc2c5da419f12f85840087b743ffe165b04ad82acc1b660cb3044d829ac17020d3d053082c0c10ea0bf49f42c264c3ffe094b05658276c1372095306e182be2790b09930fff824342e1a096b05b582acc1766165b0bed8dc1612460dc304a94ec16121a0ab304b54cc1619aa16929182c7cec198d3d05869d822ec2d760b3b065d87aec114e0ba70413827741b263ce117d085f8c1bc61e931e02c7cf4580b0a630fa94d016157616a69202c371c3e793805859d8229a500b1f3b06534c016140a1e0506a74ffe61a9209930f8e8227476713bf9844a87a54192a16c491fcc5b747bf316d304a94b7e617660a3a9afcc23f41a6525f9840087b743ffe0b030441834f411361e9b055987ecc3ee617b305e885f442e8234f9843082e0249f3174304a94e3e611ca1678947cc2d2410320c6904a44fde61a9216dd1bbcc36a42f11277986a48264c2c1609db160c820a27af33fb90fe84b5e66c221e489abcc7cd43c192579858282b1272f30c0105a485a1c1b0e0b3b055d834ec16f6097b14108350264f33239113cc32cc136617b30559836cc3f66165b05ed87a6c6cd13fb98b1082f425f730c01065a85f0477731e0d04a48cee61b0e23b9855d825ea7b731e6d1acc85b74163a39b9971c82b72537308950f6e8264c3ffe0b25184c82acc109608ab0b2d85ae415720b23069182ef43dfa1f43063c834f43f2a0a9b0f198bb624e731e6d17ec4ece610520953058587ecc3fb53d399af0820025a7308291a9ccc804153525398ba082e02727309c306e18c4e61a7a094304a94f8e61a8a1704971cc35241326160b04ed8a8e653320828991cc20043f42096105c04b0e6188e1f3b0f43490e660420d409c1cc2cec108d28399c1089fa2607308010f3085e8417012fd986a48264c196609b30559836cc1236090b05ed8d6642dba0add14ecce664105131d98bf48206415513ed98f1987e525db30db305ed8254a4db30b1d1d6cc58cc12a52ad9841487ac42f1122d98b0485dd417592cd98f9d859ea69b308010f3685e2417120db10f7882e027eb3091b05598226c73923a589dacc36cc18152b5994648591a66b3091b0b8d8f56615660bb3044d8276c1ab6366894acc79c41291315985748792242b30b8906b482b725cb31f3504f6878324cb3177105244e9663dba1fff058d85c6c1b660bb305258356c773138598f6e87ffc19e616f306d987ecc14960b5b1dccc2ae42d720b23069187bf45b330bbd069e4d6663cda171d0b6e4e666163a29998fce8254a633316f31a4c4866610020d49044d82a6c3d360ab306d987ecc3ee6090b0bd98d2662fa21fd10f08834447d913099840087b741966089b04ed8d9a412b60db3052585ae4157216990f4c82e04723316d9069e4a4661236171b055982ecc113609db06ad8e86673923668950cc79b42db93219852e85ba244330cd11e0cc35d42c992c19864e8254a68330d4905a48225414a20ad104fc82aa4182a16a9041449fa616921fe9060c82aa267d30cb506a048fa611aa1e929ef4c7ffc16460d2305a187d0c7dd129e985598226c13b636689f74c7b7413261fff04e18370c55d30d3d04a982a6c1b660bda9674c7c742db934e98bbc836e249d30d49044a827a42bd208289074c582c12160b0b0559836cc3f66165b054d87f6c6cd13d6986a4822544a420d7906dc85f94182a1705041487aa43d0936698f6e8264c3ffe0b23069182d0c3e862c69869e87b0c12a524698fb48217270d308010fff8b6a415660cb318d482e041686) (ReplayFast.packedGroup 6 0xc090b048f5f4155127fd8ff887b442dd12bfd85f285c541a2a0b2f06b78d7f62eb208c492fec3004169209dd133a8b2f412921e4905b8825c41a821ff112de4cbf61802335105a44f3f613ba0a7b06bd82cec3d760dc704d387a9c5f42169311f887f8c3e793b7d84a4879242c12367d1ebec59c41a812d7d8b058d5843c15257d8fff85d643d060ab898beca5641551217d8f048204c71e12e7d86b187cf26cfb0c0105a4830242c120aa917de8350278fb1e0904098bf343c920a7b059d8281c3e0e3fbd8f8282f125f7b0b7b047d89f9416761ebb0f5a88d52477b0cb10bb883614175d35bd9ca689cf24b7b0aa905bd87dec11f60b3b065d87aec114e17c70bd38aaf65f421e9304b18598c6e792cbd84ee829ec1af638d5059d87aec12c6166306e38dcf67cea1f3c939ec7ffc7e3a2bdd044e8b8f4675a33810b058782c15661eb304258596c18b6289c971ec22543ffe27dd060a87f941ade3bdd04618ea042cb61e5b055987acc12961f4b06dc8dd545f9a0bae93eecc3b477bb090505e74af761a92089519ce85d2445ba21dd0f8d89a743f661eab0fca487761a920895066e87da43f2a08ab0559830ac40b922dd840082254192a30ed05e78b5741566084b04958246c2d720ab9102e8fcd414561eb3121685acc17012d5d840087ffc19660c2b042d881741a360b1b0b8d87acc1b660bb306958292c1ab60ae5162ec5ae415720d2304cc82f0c60bb1f5905c0481761a920cdd06b4833141ade2fcd1cf64ae763eb239cc99cecceb44d3a0cdd12ce821726b3b172105c0496763ffe0c1b0f0d82acc1766084b0b2d8296c5139269d8fff8246c1636171b0559836cc1766085b05258356c513b0ab90691823e417853f1d844a8253c6fda33ad064a8a8747a3a1e0505e74f4763ffe08c31d408596c3cb60ab30f598582c12d61f6b19c0824341122098c950ec20041a3a089d19c08f7342c160baf055987bcc2f96201d84c28ffb61b0a09c106384dfb6112a1e0505e78c3b4182a0a0505974f7b612362ded8559832ca6bdb1769066e497b62cea1df49cf6c35241b260d690662835bc3c1208130f24829ec662a0b3b0b318281c3e0e09a70fa987c14162a0bc49876c22543ffe08c31d408596c3cb6095b06ad82acc3d660db305d9825ac3ed60a4b0b55824343f2a096506b282ebc6f5a091d1ee682d8c2ee2094f0b5c8326410f209450f4685c1c3faa1ebb0fa382ab26f5b098d043c85ae4575b0d0504a74ceb6112a090505e78ea042cb60d5b055982ecc2c1616ab19c087d943f2936ad8b308c8524d5b34cd0bfa4eab61aea0d409556c2004178208589156c2acc795b0c1b042e4b2b63d660a1b042e492b61002091b0b8d82acc17660c8b0579823a417a21e21129c4acb616920949053d859ec16761f3b05bd82bec155217910534484b62ee20b6315aa825126c5b1f3b0b3d82522745b089506258292c3d660db3069582aac7869242d8fac83014165d282d840082ae4118208b89fe6c35bc5f9b177105b18cf324f9b08c50662833643be133cd8f048204c74693dcd8bb882d8c47aa094892e6c2d943f2939cd9f9a82e02539b2f0d05544c7363ffe0cab0b558bb363d660bb30fcd8356c19860b229966c7ea43f2922cd86358246c13ea34cd8f8685b72499b168505724e3363e420b809466c5fc43d1130cd8b74883361a120d409fa6c2e841a812f4d85838b3641491274d916482002769b0ab30b054ad36146a0b8099a6cc0d45d01234d84a4879241ae2354d8b04835024a9b0ab3041d4e5361206207494a6c27ac1459314d856d8338a429b1edd1a5287ffa5c9b32c906054d936131217890b1285fc2549b1eb10b588218a449b0aa915b287d4a589b0b7b13f282cec156a168706a387b1c114e36e497c6c22542c4a080106a4822543dba0919058c82fdc161e08290ff2827c43e89318d8fff8c154739226e09746c2004112a089d05b285ac41b0a17cb041582acc1b660cb306158222c69ea08690b8882e025e1b0813068a82c243f893b0d86e38b494167608b31c724f4362d6a0d409686cde942d0d350d85a482dec17f61f07046382aa416121fc5043682dd42eea0a389506c2d242caa0b15068a88d941551340d860082d2413ba0d93107a8229c194e0b3b0f9d82dec140e1f0706e38269c18ce0b0705548be842e660b090fa987f14178a1663041c87f643e0a1f3d06a0827943cb20cf104a24d3d619b215f105624e3d616820b80947ac3474543130f584f88331241eb09dd054985a4c2cc6096317d08b4941b4e1f3d0f9d82dd410721e270f014e5d6140e1f070f828371242eb31d905a44f9d61b261ea70bd38ca924ceb2a7504ee4e9d612221fd0953ac34ec2d7638951e7082cec3d761f3304f18229c104e3a24903ac2774436a17e90604890d43c9209630b31829ec1af62d25059d87aec3e7a09a70f538a992436b0b4904ee8e2d412c6166313f28b49415521f3d040c825c42fc628f104a44e2d616922435066a8206469a93f358b4c8266415c937358612835943f293b3584ee834ec117616bb059d832ec3d7608a705d38209c5f4228350b498e2543d2609e315124e8d6662a0a48951ace714114d32358fde87a12446b08d50b494f0d615ca1f94961ac32ec3ef60aa8921ace3544c422ed4941ace20413b9303586c98371c2f8e0b3b065d8229c174e2fa11f6a87d4a47ab09dd053d8e3541676084305c18901253ab0d3b06a04c75619b21f590f0a4fb561bc60c92976ac30047a0a38d516484eb564caa098c956ace3e4112932d586d282dda45ab0b630bb88e354129134d58f498a914155138d5853d835ec16761ebb04d387a9c5ec13755844a82a645fc93b55991c85f4256ab094919aacb364160d23558b438229c2f4e0a0d17d0826b42d2529559ce48226c156615eb13ca4b956140a0a2e9b2ac7b343c59265590e48796a74ab09930b2d8796c15661eb304ed830ec1ba609529c2ac7b14114928558b51834f260ab0d49044a8264c2f4a1fa50fca49e56139a176c9dcac2004151a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4b0fe5836ac3f360b1b05058254c2e461f23045182e5c196e0a8f05f782c7c1b3e0bdd041e8e3ac48360a011a7a835bc10260b5f0bff8d06c2d52171d044e836a47ef21e9f0b9a836143d12095d06b682ebc11420c9f0b6682d8c3e6a1e75052f8357c10be0c5f0eff858fc2e7e09ff055f85bfc1b7e0cff043f859fc12fe0b7f0bbf823fc3cbe095f052e8ee845d01341b900d8225248370801044a82e047fd6201b93f58ce027fd7089d1af585a64198527eb860a82f0a77d71edd0f7e823e463d616b912558212a6bd70d49044e85ea46a460cc298f5c7b7413260bbd16d585c8c3e4608a305cb832dc151e0bef058f8367c51d638eb980582dda51d7080106a48e6ac48d60829044e836a474d60cc30b4c8e5ac3e4231d50f448a1142e55396b840082e04196616b3055987acc3fe60bf313d94e9ae2f361f9b055987acc3be6172b04058bb2a48d708010b058782c12160ab30f59836cc3fe60bf30f95826cc63aa0b8104e089eca5b571edd15748264a4b570db3054d4e6ae1a9217490fb4825a455561e6d14558ce8c45560b2e9555c2e245c9a0adc9155c79b451563a81060282f3a49570ab3042d82f0a51570a9d0ff587acc6c453f2b8400822543dba165b0f2d8256c1ab60ab30f59836cc17660cb30ef98582c1716094b04e585cac11360cdb04ed827cc3e16098b0fe5836ac3fd61f5b06058292c14d61deb0f6d85c6c2d720ab91d208786419322bb310f98cd2c7166298b156582ddc5d9621cb860a85814165d2ecb86a4820a463aa0da913d94ab2e10020d490f6e8264c12a62779064e82c743ed20969056e8d92c3d1209c113a5c29c417020d991c8c4cd2e1a921f091a85831b445162e4b0b648fa5469261e991f25c24141aad2e4b94c58d92e100208950f6e8264c12a6309913bc8327415a60b1d0b69830543fca1705111188e2c1bba087d06ec832843bea325291c5c7b741a7a2aad0efe857f43bea301294c5c20041a920cdd0fb4820a463aa0b8104e085b0410d1328b91858200245171edd04c985c8c3e4608a305cb822dc196e0a8f05f782c7c1b3e0bdd041e85e4c65aa3ff29185c7f442fa216c11ace4d42e1a921edd04c982b742dba1f691f4a8bfcc2e461f23045182e5c116e0cb7054782fbc163e0d9f05ee85e4c601732d50ef68ffce143222c297f9c7b744ef234930f4c821f41b320d570bfa8235c146e16e50b52857b41432212c90f9c20041a921edd04c9832042ece0c17048b85a5c1b2e16010580823243d9209531f4a8234c1a7a08bd0f4c82ef410fa0d990fde85b9c74aa1de7058e85b9414e227b304b3828642ee216a5193985fd42e2e0bed10964c9ce13ba0c6d05b182514606a0d07058387cf416761f3b0bf18269c194e391493d9c7a242e8a17f095d9c22541326085305c9828cc12661615050a8205419ba0add06368a8cc71662ab31d59c581413cd2ab38f6e836e456660d3d0efe85b6441a62f329c59c20041a9216310f1887a242f2d2f3386a4820a452a60da914664acce10020d490f6e8377410fa1fbd06ec8784c2e020ca10f90820a45902171d06d487a242ed92a338400835243dba1f0913e9834f41bb2087d0fde82c042e020ca116408784c74a527d38f6e837743bfa16d91b698599c2ece0c170b4b85f9c194a0a191e3e4874e3c9223110504835026da70d4906dc8834c52a61f490bab8804c1a3a176d0f098318c15320c0506ab4834e10020d490536825b43bea0ba305e082e042e6a163104988223453c20d85042c4a54e10020d4905c0820a41332171d06318c04a74a708290b8e85db264a735631d2a87854163a376314e14914e48d20cdc9c29c20041a9208950f6e878647eb20d3d066e8226c19360a9b0f4d8227415661eb306d987ecc1096092b045582a2c121617b3055c87e5410523f3505c085c843e4208e89a49c20043dba165b04ad82acc1b66089b0525834f43c3216b89d89c3524112a1edd0fff8350c1646165b0f2d8256c1ab60ab30f59836cc1766096b069587dac149616ab048685ae43f2a087d06cc87a3417520ae49809c784c2ed9201384e682a727fc70b490524829ec2cf60b3b0f9d82dec15f638289ef1c2fc411d12de38400822543dba09930fff834f412860b99043e836643f7a0b2305c08356c19b20ca105d98b2042d561f9504e9833945a8a08711b2a8dd8e478a176c93b1c225413261fff05558256c3f2a1ed305914d58e3dba0993044d8276c12a6305518c682aac177a0db31d31c292c2d712a638f6e89c845585226385598276a78c708010f6e8264c3ffe1e1905fb82c3c2d72084b052582acc1b6609db04ad8b48a67471edd04c987ffc7eb23a411051834f41a860b2318c68596c3cb6095b055987acc1b66096b04ed87dac1496090d04a985ae43e3a087d05464828e13261fff044d82a6c15660db304558596c17b630551691c93e4164535238fff85ae414f20a4b06dc836cc2ef2095b06914d88e18b63a229311c78245f853a238fff8312c3cb6289c9111c200413e61fcb100e4d08e112a0a9906b282612504708010fff8312c3cb62c5c97e1c335414aa217505bd85dec3ef60b3b0f9d832ec114e08870f038870a53870d49134e8eb0a4387081305e28324c16c61f049361c7ff43e793ac38fb482b7255870895186187ffa458735bd103a8240c4c06283504a782734668530c38425822ac2f36165b0b5c87e5416460c7906614cd0e169208951281829ec2cf60b3b0f9d82dec3df60a0704d382c1c71060ab30ef98582c1856085b15c18ce042d520aa906048aff414ba3c7d0b74835bc13a227cd0bf282cba57070d4905a4822543ffe16690ba482aa412e22a8306b787f94690635fd06b482f0c75073fc506914aa0e1b263c7d19e682c544c492c83848a8f1f2690708950ff28331271071fff042585f2c2f36165b0b5c82c8c19320cc3054c831e4175e23bd17e682d8c4b412503860082d2412921e4905b8825c4181216091a804980e18020b4906e385f1c104e0b3b065d87aec14f61f7b0b5d825243c92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb930b698327416461e5b04ad8b7143d660db306b4827cc18160a6b04c485fd41b820a709187c20041a92220f0b2d8256c15660db30ef98b8e418160a6b0ba4836a417ea0989045085fc2441f0d4904c987ffc1a462fe70b198254c13b60ddb055987acc2fd60a1b054e85d2410b933f786c987c1c134e39f105e24d7de43420ba692fbc3004169216410f2082cc42e621f31045882ca42e520841119b85b74123a08ed1c7b4d3de2fea0dbd05914e3de112a3e77049282c9419ae09571ebb8a0d41b8e0b3b06a382d8c11593d7798bb82d8c42ee164517d08b2941a0d317786aa885de16c62c949f3bc7e5c4b6e0a190524829ec2cf60d7b059d87cec3d760dc70efd82c1c776e2b37066b8fede13ba38d51bdbc798c1ac6373c9ddbc2254506a095714c08789419ae35b785b1879124b6f0a190524829ec2cf60d7b059d87cec3d760dc705838e2dc112a283504ab8789419ae16e513734e2de13ba2b37066b85b942c8a0c45052c87cf43cc63e74959bc2254184a24d6919bc7b743ffe091b0b8d8cd6415660bb305ab8226c13b60d5b05918348c786e0943069e8270c706d3c3784c987ffc12a60dc31c1bc30143ead2837865c828942e420dd89febc276c74f52fd78f6e87ffc57760ab30b2d85b6c16460d2306898244c137a0afd14f34a75e2dfa0bf498ebcfd6415ba2bbb1ff38b2ec156630c719d14ab5e112a099304ed8fa14142a09529a6bc341412ad24d79e7e85b5a71af1f2d0f9a824da61af0d4705a382cec3e7609a706538ed5e5f4216930f498258c702d3d57968682eb25aaf0d4904c985ea4191a301694abc264c172621fa90abc352469b22ad8972bc352413261fff0b6e82b74163a171d171c82acc3ee6165b0be88fe5c1a4530578f9e8798c5a493f978bb4858cc5afa082893cbc7ffc12360b1b0b8d82acc1b660bb3044d829ac1ab6334094cbc264c2dba26d9056e4fa5e2cb60d5b16a282acc17660b1d194bc5c74452f171b1cdc4f25e16760d06964bc7cd47075349784008352443323d171b348276c17b61fdb0559836cc3f661f7304d982c2c69313d178400835242cb60b5b055987ecc1966160b18cc4f85e3dba09930fff82c8c1a461ec30b7e8254c17ea16d305358cb242db9381784ee8ec346b4930178b6982a72402f0d611a7c4ff9e60f616dc97f3c7b7413261fff05918348c668a174314f387b0c2dfa0953113188b3253cf1edd04c9834f45b56089b0b19881124dcf0b630b224eb9e1a86174316344cb9e10021edd0b2d8256c15660db306598226c14960a6b1b3d82ae4678e0d3d0b6c877f417020a3516404f59e4e9a0b8096b3c7ffc75aa0b2292b3c7ffc164626550f464c59e10020d4914528ed543fa23a7505888fb2254cf0b7b0fbd823ec16760cbb0f5d8229c2f8e17a715d34c19e105209d30fb487e525f4f1edd0bf78d6046a720d3c95d3c27741b4a2abc91d3c5bec1976174696d3c36944bf935a7860187cf24b4f097117534e69e1326095306618276c1566179a9753c7a7414d136a79c7d830324d4f2e81165e4ea9e5d021e0c9553c364c134e0c671a724f29e4ec63b269653c79d4567534a78f3a82334181938a786a4822541ab63fc505d985aac2e362c270fca4ec9e1a92089505558206c16361f95066e87ea41539392784c9893a45f8e212784c98d89c12a52e2786d28940a6c4f0d49044a8264c3c6616330fca8c094584f1fa9066e4d09e18020b49069d82dec3df60d4113fe82aa25f8f0b930b698cc1c4ec53bc78ba882a82578f39db0b054cf1e2cb6095b0559836cc19660a4b05358b81a538f0d49044a87b7413261fff05918348c177a33db0b5c858cc3c660a4b066e836cc153a0aab19664c31e3dba1fff04258596c6e8f0ab90f7e8348a768f1edd1274889142c161efd191d4b51e112a09930fff82e4c3f26398705918596c3cb6095b055987acc1b660cb30b0582e2c1396172b06758226c19b609db04f987c2c131609eb0525829ac3bd61edb127485ae415722de3064a8b92a730f08950f6e8264c3ffe09430f6985b4c1a7a089b064d82a6c3d360ab30f59836cc3f66170b0425822ac3e56090b0bd985ae4157224e91583ca62c3f293307947d83372460f09930fff8c7344c0e0cc3182a87b0c2f36210791318254a7c0f1eb306254b81e6c2a3407055c4981e3dba1fff069e8d24c11360b2305598b8ea680f08010f6e82e6410fa252905c04801e3ffe0d1b176685c6a6ff71fff0b6e8b5141a360b2311fdc7acc3f360cc296fdc81d46bf72e810be38980c19761f7b10ba487ee1a92089504c987ffc2da609d305918356c5b8a0bb30b5585c6c75861f949c7dcb2842d0d28fb92348352261f724e916e28582c3c160b23055987acc2da6091b050d8f5ee10ba1f5c96bdc2a7412a6257b8b1987d7272f70b3b06a34a5ee160a27cc98bdc5fd417ea0ca105e082e026cf736ad0400499ee3d661fea9d3dc3524112a09930fff8254c5c721633049987ea460c20d22983dc264c3ffe2bbb05598596c43763bbb8b6982c8a577709db06a48264c2dba0add165d8254c5576277894ddcfd643ec220ba90ddc7b743ffe179b0b2d85b6c7b8a0b22955dc7da415a627631d648344a597709930fff858cc18660d231de48244a41770801048d8fd641566233a939dc2cec76770a7b04a44acee4a0633b9060648cee2cc238089e9dc246c58763f589a9dcba042c19253b8b02824141a9d293b854e82acc2fd5213b8fb98ec8470b12e3b8bcd8330a6c7721a11740498ee112a1e25051285cba64770ab3042582ae278771e7506064b0ee15660cb3191c490ee18120a489c1dc23343c19283b8600897f45d020dc7041382cec3d760a7b0b5d8b24267b71edd0fff82ef4128616b91ab18e76e1566084a94edc20041a921edd0f0c85ae410960a4b0559836cc18360b1b12294f36e10021edd04c985b4c6eb61e19064785ae412a6226304254dd6e10020d4905a487b7413263beb055c8212c18960a4b0b2582acc3d660db305d9832cc2c16094b06158216c13b6) (ReplayFast.packedGroup 6 0xb4905bd87bec2dd20aa8a190c27942fa57d2185a482dec3e0e0aa9068a87f12aa431e4f04278263c16c6334cac90c7b743ffe09230fbe82c8aa24322ad0b2d5848610020b81042c87c843e716e21848685a329c43089504c98254c174608150b8283612b4431fff05918348c724e7821044e83372844309930b6e82b74193a3ad8a610c2db47c8234af17eb590863f523ed913bc5e08613261633042e5a08610021fd12b608584416420b80a010c20041a92089504c987ffc1b5216b104d482ac4549a0cdd0fca82e04126631d504a987ce41ba61f43042c5b70616760c26a6e0c5a1c1b0e0b3b055d8269c2d4e3b56ace0c20041a92089504c98325413a60953054e87e74ee821e692e6087a22ad831fff0fa685f428d831f391f1c87a12b583089504f887f943d121f950542826c44ee21f44ae60d53042d0a09b11ace87ce2a98308010fff829c415ca0a0104e08230c6fca0b510fbc8248a81830d4905ae8dde2be830a9304368de94114d774184008225413261f9504748274c3de209f104a982e042dc63f35069987ce47dd20dd8a6a0c5b4c5c7175418f838221cca830b3b0f9d8229c1b4e30e0b4a0dec0493027f81048d8346c1636171b055987acc1b660bb3065985eac113609f30605829ac15e617d10fe892104b8820bf710a65710610020d49044a820a45f7e1e69155582624124a0ac105385210610020d49066492a043e02284ebfc0c20041a920add0b6e9ee0419924a810f8088afaf7030d4904c99f60417ee09c9062988534595a0c9abec0c3524105217690be887dcc11e60cf3055987acc1b661df33440526063ffe160b0f0582acc3d661f730bf58246c2cb60a1b0be887f4415ba16dd16ab89e3c12454a8186a485d2491020add0b6e85ea43fa21f730479833cc15661eb306d9877cc2c1668818bd58b3fa91030d49044a8246c1636171b0559836cc17661df3060582bcc3fa21ea91b265ec0610020d49044a87b744dfe1e19048c8346417ee09010f808bffc12360d1b058d85c6c15661eb306d982ecc3be6160b061585eac19b609db0b1d879cc3e960c0b053582bcc2fa21fd1290085d243d62364ca900c3524112a09930fff820a45f1a176905b4879a42dc62aab0b3a87a542bea08350f488eebc2cf209531fffc308c1a652fff86a48264c15ba35991edc82acc3ee617d10bb4820a43c162d7d0f59858cc12660b730b6582be43ea126ff86a48264c457e09c906298f58442992cff84f9836ac18160a6b133f4a3fe11ba1f9504e982a727eff214d044d8326c153628ef055987acc1b661ef30ff9826ac18d6091b05f987eac12160bdb0b6e8a6fc4cff080106a4822545f7e1749044e836a47ef209890b1285fc4140208a10b9a857d25f7f080106a48225410520d6905c482624124a0a710500837042cea15f494dfc35241326359914ec4fafe1a921ea905d485e124d7f0a1f0f8f8e9046d92214c915fc20041a9209930fff897e4429a089b064d82a6c3d362199055987acc1b661fb30fb985fac1236179b0b2d8286c18b6090b0bd987f44607e17490bb4859443ca20add066e82e0414da2d571d3a82a7412460b9305e14c0fe1a9209930fff820a42f520b11066e89e3c10ba092305c98330a5bbf0c4f0fc7885324bbf1fff064185c0c3d060c9f0b8b8583c146e2fa6936fc79d410193adf858e8d73a55bf0b891fbc835a410513cdf844a87ffc3ff229b918eb4e37e3e6a080c946fc85d46c3d30df8f3a8583241bf09dd06e38269c5f423e9f0b5382aec1b0e1e0d0b06822d44b49355f84ee8c97c19aa217505bd87dec11f60b3b065d87aec114e17c7100f4c97e563e2fa11e0f8c47c13ba0a7b04538d87c3d261f7b047d8358c3cc60cbb0f5d85f1c6e79339f845d895c4783d3d9f97d08ba7a5b3f0b3b14724d67e3c92094906048582465f9319f84598798c3d253e9f9b77827725d3f0d930b4987a4c1bc61e630fa94ca7e4c063d051d8f829ec1af638d5059d87aec134e1ea717d08bc7e2d260de30bf18f012763f3b7d06004ac7e134e0ba70bd382cec19761ebb053d822ec11f6361e988fc2cec16f60dc711778d87e18020b490f24825241ae21e71121c4f07e13ba0d3b0b5d82cec3d7608a704138807e6f6e1e929ff7c36bc13ba08d512f78abbc1a7616bb059d87aec114e08271b77497be13ba0a7b06bd82cec3d760dc70f538dbbe2d261e930bf18b9f255df234d06004cbbe1a0a178e9177c35ec3d763fb69677c264c10660b5104628f78a51df089b054d82acc1b66091b04858ad124edf0cd71c0a829ec1af60b3b0f5d8371c7f6d356f8f6e87df46bf1396f845287e5252df1edd065e87af42cf13e6f964b87bba5cdf08010f6e87ffc3c320d19048088c8244df0b7104b88e5e258df1f4306e94d1be1b260cd5052a885d42ef608fb0f9d87aec14ce17a71a724eebe3ffe1f43156a4cebe17da096691d7c2fb42f2d3daf85f685ada5b5f29af06a44d6be17b6299692d7c250c2d460dd294d7c79a412d224ad0be84fabe100232391c20832e4755f16c10fe84aabe100208951daa8c8e4506e3d3a9a57c7b7413261fff05918348c2da60943066985b741a7a0b1b057e836cc779d232f9817884bc2cb60d5b16a282acc1766089d114b484be13261fff05918348c1a8629e70f618254c13b60bdb0559836cc2eb616db054d8bb02605f09930fff82e4c2e8620c5059149f3e595a0dda9de7c7b6c2c252bcf8b2d8356c15660bb30b8d8f6e26b9f1edd04c987ffc4f2e0add1b678f6e27d9f1ded04f6859da6d9f0ab306358596c2fea0bf50691858d42dfa163316d54933e3dda0aed0b3b4a33e3ffe16dd16a28246c1a360b1b05918348c15661eb306d9833ac113609db06d5827ac14d61ecd10a7c20043dba09930fff8f504431e0d3d0f618254c2e860cd30616828b41b820d349427c20041a9216110f5482e041642098893c7c3524132616330bb482172471f0ab306358596c17ea17f5069185bf42c6a29e690c7c7b741b7a09bd06164da3e10020d4904c987ffc461e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8950fff9f7847a725209066e824741b521fa9044e96a24156617cb04558596c2eb636270fca8348c124639c906418790c1536169b06d982ecc17b60bcb27109aa849e227988b6c4c300416920b3104588e35acb1320df146485832f3130d93234498284de42081305b182a4c114e0ca7059d87cec134e08670fa98be84864146898f8b858dcee115a8985c58226c739229b93e4498a26714e0be53c445f22613261fff0691962241b861e330f6183764402178899f958e29ab1131edd04c987ffc1a460b230f1988c1c764e0bbd06d98292c4e9977098600822543ffe1ff30be5822ac2cb6175b1b1387a243f2a0d231ce48320c19360a9b0b4d87acc1b660bb305f982f6c179617f1271082884d5424f111e828c35c1a825a090b5785c7c16c60cf104da82ab2b4136f210b5a82d8c19e20aaca904c20041a92089504c987ffc126616333df882acc3fe61e8b0425822ac2cb61f950691826a416ca1f651ce48320c3d120c9b309087acc14020bf30bf85efc610020d49044a87ffc3be6089b1ce48348c12b60d5b06d982ecc18160a4b0b5582ae43f2a09a90f4487c842fe171f1840082d24112a1edd0b0c878641a320b190fb38295c181e1f010fee857dc2c1e3d0504098fd941a0a177705929bdc49b822a0d24089b6c4114e090f162682cec113a0aa913f487c1c19ba0b09178685e749da16f7185a48246c1a360b1b055987acc1b661df30fa587f2c3eb60c0b0bf8905c41b12291505c293704541a48110f7b9b6c4114e0b63162682cec6c8a0aa90f839aac282e30d490f54826a414f20905047b5d9c6100208950f6e87ffc16da1f253a388786412324c710b41822e459760a4b196482b7298e30d050bbb5d1c61a92089504c9901c415ba16dd17eb824cc3f523e411ee487e5280e309930fff8246c1636171b0559836cc1766089b0f6d8356c7c82091304198348aa7631fff0b419cc4487c23cdeaed8c2b3461bd6db18b668d5e29b630c1b3c105d6c616920a132e5882e5c196e0a8f058f8327c1ade3d0504098fd941a0a4dc124088a834114e0b3b05bd87c1c155227e93558cbc3416120a5d276854ac618026f3104ee50ac616f61f0714e6572c61802089504ee8ec34be6216190f8c8226411ce16570efb8204ca62209f704929dc84cda15f318682928c2de6309d506ea87fbc18de0a0d040985a1c444a0d86b598c276c17b60ab306d985f2c1b963d44be98c204c541a2235060082d2413ba08a7065382cec3e760b7b050387c1c160e0aa905848bc34178a0bd90bec87c141a821f3d05b1833c43cb21e5504a2528c6112a7c313a1887d9c98620ae6be18c2254181e084f2618c2c94cda17431844a8f4149b827031336882c94124a09573a485c0c610020d4905a4822543dba099306c9878641a320a570afb8583c1026481115068229c16760b7b0f838269c155227e905848bc349da2179d0b2e87d4c11a6095304ed82414156608f70ba58246c3eca0a790bd4833729da368611a86857e4964166d1860082d243cba5d11278882734d5426f510598822c412ae1637066b85b5c61ae7de105b18204c7a720cad045682a4c94a21f3506538234c3e7609c705ce5bd46e9227de11e9c8fd6494a208d3064e833742f3a3d051d869370461ae755132a88204c702e6a6105375d54617ce51610b575954616920d9305b182a4c114e0b3b05bd8269c3ea66e51053787f9cccc16e51bc2882c543e2e4a610be1827743e7a0ab5056689b7a94a309930fff8254c13b60bdb0559836cc2cb60a9b1ce48c31c164633db16d55e14616922a0d3828930442d5d7051860082d2413ba0d9305b182a4c114e0ca7059d87cec16f61efb05fd87c1c134e0b0705138219c15522fa105848bc349d225f4106d08580c1a821f3d051c82ed419e21e59055682df4128a0bd304aa929842bf216e8a748c364c3ffe179d0b2e833743ea6091d064e89de413ca17d305598790c2cb6592105918320c5b55749185a48263c1b1e0c4f057382d8c10262a0d05498229c16760b7b05548581414ba350ca788c300413ba1f19044c8239c2cae09f70efb8204ca62173119e328d662a6232a0d05b183714546a0a92ae88c3004112a09dd064285ac416ca7e110f8c8226411ce16570efb8204c541a754106e25f84616927a11053787c5c2c6e081315069d04444697a1185a48273497c20d8f04ab82b9c109e08131d8693704541a4c11a4089d046114e0b3b05bd8281c3e0e0aa90f828e11290230b4904ee82a4c2d26096317d087cf44fca0da705ba82aa43e760a0d05848331c125a1faca5f0d4e8411a60c9d3f7090f867a727de1865985acc136617b3055987acc1b661fb304558246c2cb60a1b048582f6c3d3639c92d105fb8618020b491fac833742f3a72e12a7085cc4116216d70409933842f5972e18600827741baa17d506378204c1b5a4ce1846399504198d54e18600945843f021fe71d868c35c9b8208133fb082cec114e2234bfb0c27741b261e5d050387c1c134e0c670f8287d4c5f420b150b4985ccc72ea0bc506538200c3e761f3d063d8271c12c60ab50578832b4155a1ead05ce85b34101951619d8693704b4c27661059d8229cf8c20a92bb30c2d2416f666618554882942d6a2bc8ad30ce05cd4c30ab515e452986152608a7059d8269c5f422aa6be30c277412c638170f9e82dd47cea0a0d0f5d824b42d8e0dacb430c2d2413ba08131a068d434167608a7054985a4c12c62fa113f287cf41b4e0aa905ba87cec16120cc7043654e86112a099304a98276c17b60ab306d98212c2f9608ab0bad826cc1b961f951e9c85c148d820d8506cc82e8afd4308950b5882d941b0a1e8905a287e52cd430b6506c251a86113e0a430f2756a86e1420944b550c3004169209dd06ea85f54162e0c370557831bc16c6081305498229c16760b7b046382aa416121facb850c33c41a8150a18fe187932c1430c6f2790859bafe4309dd06b18c15ade431eaf2790d3704592d77218600827742e321f190efb8ac543d716b21853585fd29643) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffd06e2573e618ba1f52b67cc2a9492714cf9840087b749af216190f0c82464181e7379048782274def27f79052185ddafef308950592822e2def31fff04258292c15660db3060d82c6c12b60cdd25bcde0841a4573798b6687db4c6f31f3517408371cbaf30b3b0b438f0ea9af308ed05a48225413ba7c79041282c942c4a46a1213c989e414860d830fc18363c2f1e1f77042787cf41b8e0bc70be387f1c16761f3b065d82aecea71627985218255a84f30a4305735f1e613ba0a4306c187e0cf7721f77042787cf41b8e0b3b0b43981e4e0f316cd0f9a8f0eac0f30a4f044e9bee4bf7309050b475bee63ffe3a8104488230c2cb647b99d828b59af77373113ef08f4e47eb229b9231c9cca49a720b4904ee8364c2d9a5eb93f5c830743c3a088f048f8373c3e7a1f3504288371c7072178cbf5cd12e4f1715eb9860082d2413ba16410f2082cc42e6208b10f9e87cd41b8e0bc7059d87cec1a8e0cc736c4832b4123a0b13066e85e742f5944b9848287b9af1730c0104ee934e42d9a613904ea83754180209dd0fff82f54159e0851369c82cec108e178d0fc6824743c860cdd05918596cdad20ab329048f2b2da7351e905a4534e6183e6138ba9cc229c110e1f7b05d38241c15522fa1249cc3454161221c2a89cd0ac4169161398566879d48c724e39371cc241419ed4e39848287b3c5d021f351b53518e6113a79e9066e9482410ba33a32e6c8306ac4730b552e1c508e6154a096ebe1cc2a943f5d5c39844a94ca42c4a7fd9054782fbc163e0d9f064f9a0e63eda6e48a41cc34242eea5f41050682ad4702d7fd984769c764180209dd25ec827541baa08ef0ff78247cd7b371e9050652f6665de63d929ecc34143c9d63d9beec927a43c1d7dd9a6ec9d764dc921636a6ecdb9243e2d75d9b2a4879d418020b490566976c4cfd27418a4ecc2e44419971d9b76c858642fee0c0f0b879b9242c1d6ed9b9889f7847a723f59360c930643c1e1fef044f87c5c2c6e0aef1e828ec34a9b26cd8ae6cc2acc618d6cd985cf945643ebe175eaa6cc200418021edd04ee87ffc3f6a08f5067a87cf41a8208bd05a082e044ee215f131ac8e7241a7a6d6906918270c618e0ab30439835cc778d6359844d8326c15360ab30f59836cc3fe61e8b0425822ac2eb6083b0f9582f6c80421e88a8acc30041a92089504c987ffc9332089d3cf48337473920c830bce8226c19360a9b0b4d82acc3d660db305d987fcc3d16084b0bb58596cecd20a2b050d835ac17960c9505d4826a416ca1f653c1082174121a1e89058285abc2d9e61210491830cc2d1a16f105b182d043c8608c51afe87f54be820d4105ac8b914702e0ba1052c836ecdb820b7ca4ccc200418021fff0b8f8333414be42191ce48320c2e06089b064d82a6c2d360ab30f59836cc17661ff30f458212c2f9608ab04d585d6c10760b730f9587eac17b60bcb0b75824d418ea40210f668317c3d1215f105c0835441682736906a09fa8419a216af0bcf82d8c11be0d5f066f82ffc2dbe15ff04ef87bfc17be0aff0fef87dfc187e0d7f0f1f879fc3e7e0a7f0b5f85efc177e1ebf063f822fc2cbe0d3f049f828fc10be083f069685f7c3f3e0ddf0f6f82b7a843329b93e0cc24142d9d5c198b0287f0ad8330b6d29d853066e2d269e8ba0cc5a1c130e0b3b065d82dec3df617870b2387eec155227e9052e82b44149a0c31068683154172230ccb3f4c2d241a76173b045d82cec3e760cbb0b438791c3ef61f87040682aa43e6a0a5d056883434149945e984668e37af3d3089d247483372d3d36ee924f4d76c4e3d36f6906c9547a616f61647055482b44bdd30a5d05265bba61a920b4906c983074143a161d0f0e8265c3e6e0d2906a995724113a0cdd24748e72411360ab30ff99d9a413521e890b78879d47aae5db0a474c264c3ffe6d6905918348c2e86163325285bda62d0e0d87059d82aec134e16a717d085a4c3d260de313125cda6112a0ba3043183394133246c10fca5b5a61002095b06d98292c15722415056c83364d2d3349305cc82e02e2d30b4906c9829943cca161705eb8203c11de7268bb34c225413261fff045587e5412664a510ba190f22e4d3080106008225413ba1fff05cf976c42ebe16870f4387d7c16761f3b069d836ec118e0dc7063d82c1cb6520ab30ff985c2c3d16084b0455826ac2eb6083b25948e72419061703064d82a6c3d660db305b987cac3f560bdb201087a242de215f105c0829d416820d410bba8317cc552089d0b888337410d2179d05b287d9410da08af046785f8c16c60a45052c87cf2c5531eef049a85b343e6a085f052f87efc137e0cbf059f828fc107e17df06ef87b7c1aa20cd10bcf82e8411be0b59056f87ce43f3e0c9905789eca616c60a44ad94c226c73924b2994dc9cca6120a08cea994c2d24112a0d93047690324a19268c905929cc44fbc23d391fac9e324d0525f490b32879943f5e08132ed885a1cc4520b3b0ff98282c3e0e0ab305d9837141136164b05ac8e724157162298b438361c16760abb0f8385a9c178a0a930b7882d8c3d1216b104575a0a616920d93060e828742c3a1e1d04cb87cdc1a520d5304b78204c13261fff236482e4c193a0cdd2ae485d0c455a43c98fff8596c164609231ce49d72667427820aae4c7ffc1046169f0b669b6c43e6a16870f4382cec3e760b7b062382d1c164e178d05c689394698a0ac2a364c352494a25209066e836a43f52089d0b4f96a24db620ab30b4387fcc16761e89046385bc42f5978c9844f82bbcbe9168c986828793c2f1e5f48a864c5fdc2e1e5f48a064c2fbc1b3e5f49844a8264ceb6208530fe982e4cece271f121a482c94ea914b498b1d8d5bae693091b0f6682acc19d54349a2a48246c15660cb316329d526ca9252b120a4595261a0a0c4ea2a4cd664b8924e49044e833742f3a7649397090526bc921f77372457926ee426e49a6e0976c29c9372493b24c29bc189e1e0f0ff787c5c2c6e26751d869f4c2e4930d05052787ddc109e4dc136d8571261a92) (ReplayFast.packedGroup 6 0xd9f05ee820f42f26085315d6858e4f24a4455201a831b4886a64350f769131416ed6435ac1a82252886b0895341a960d6164a6034b41ad40d43dda7dd505bb540d6bf8a60358f7682dda806b4ad533ea820941b4a4bd5196a5df562d520dd1384259f56112a5cd52dea5ef5674422e80adead6b5416ee4bd5beea85aa4898a0dd106b69c212fbab080106a4822541052160b048591e1415660db3156187fcc1096092b04558596c13663a810b5c82ae43f2a3f35057282e042d0a1f210f4456b563e127384b56ac204cfff14ad586a485d24f1aa0895326a95354b9ab0b2505129515416ed74d58f4e82ab2a9ab5fc539c259356104a5fc5196a5e356112a7c5505bb82c941ada0c9f17408360c1b8e0bc70be387f1c16761f3b065d82aec114e17fb044382e9c120e2fa126aa87a94154a0baf3122835ba9aab695524aa830ac1566165b15618ea0477b9695590e58225292ab0d93187a835bc10260c9305b18598c3e0a1f53058a82f141b8a17090b02828e2b4ab08950fff82f94192a3f2b06918f36c16457c558f8483694112a7385051295156cb0a262306b7511561a920b49300a831b4e92a16690ba49e65416ee32d51afd8327c6cf60a6d065985acc15661eb3050c85fac1236165b05158940ccb0a0a7b059d82dec155209712c0a881743ed20cdcbccac2254164a3d39067083224196616b3064f82acc3d662e810be5828ac1b8e17c71a4182cec19760d6f045382e9c154a081317d08324c16c60baf1a118ef72e92b509505bb8f4e411c20ce104d9836cc1216746519c0542561a920b49044a87ffc3e120da51afd8327c6cf60a6d0b30832cc2d6609b3055987acc1b660a190ba585fac1236179b0b2d82fcc14560a1b04858352c4a0665850591877c467020a7b06bd85aa416761ebb05bd8281c3e0e09a70f5382aa45f426cf9042e835bc19ba0cc505628b55c3f52089d0bf2824e44b920cc2b20ac85d44c0544158b6687cd4754d5815848e82a7475020bcf06f28acb2c02b0d492d32859a42e9257e50f769039416ed57e586a4822543ffe40e505bb8cb54f34a0cb30b59826cc9dca0ab30f59836cc152a0b390bf58246c2cb616cb062d8352c2dba0add069185da417860cf904dc8ea0440254ee586a487ffc196616b3055987acc2fd6091b0b2d828ac3f5616dd056e82c8c2f3a0d693f428d20c1ade08130f0492394193e22cd1009523965d021e7505e388c1410d940e586a482d24112a1fff05928f4e419c20cb3064f82acc5d021ff304558246c2cb60dc705e385f1c2dba0add069182cec3e760cbb048e85e741ad21f690b61833ec3c8e1f7b06c487e54155227e90566879d4196209650f26820c414d15a6586a495c94a8ca0b771e9c8238419c209b306d98242c105274658b549c212a8cb1f09196a877b41a9208953ad28246c1a360ab30f59832cc2c161fcb1b3d820a4193e0a1917408371c2f8e0827059d832ec3d760a7b0fbd85aec1292361f065899a84175d75a58b6e82b742f3a71a53cd2cd9ec193e0a1924d2c980c5d0171a586a4822543ffe0cb30b59826cc15661eb306d98212c2f9608ab0b2d8316c12160d23041485aa43f520da9044e87e54477a0d850f4f82f94175e0b63050c82f0c129217e5047c829ec662a0d6f045c82cec3fc60c9918408d09aae4b0895041282c943c4a0a2505bb835bc3bda7d2506598d5842d657d259b3d8327c14322e8106e38c32416760a091c885e496112a4d45371282094164a5e2505bb5849642ea0aa9040482922bc4b1eed29c25b896e44a5a2505bb5d89614960a6b3312c5ae41572317b04005689665aa1ded050c897f2e44b0d490f8499b142e925fc51e9c83384196616b3064f82acc3d660aed048d828ac15ba1f69187a835bcbb620aa526e057f1610020d49044a87ffce90a4ec50559832cc10b649c506d982cac15560b1b04ad87e5415ba0d2306b482f0c17120a0b05d98592c2d722b9d055c5271610020c0b052585e24171216b9055c8270471994ec586a487fcc12362158b362c2254e68a44c519c08582c8f0a0ab30ff98212c125608ab0b2d8ab0c2f1216b90fca8ea04499944c5840097d141b6609b306058292c2f120b89055c82ac471995f4586a4822543ffe0aab058d8256c2dba0d23059187ea479b61f94b9a2c35247a7208e10670826cc1b66090b37c25351610020c6d30228209465aa1ea50552836941ada0baf06b798914a48a33810b058782c12160ab30f59836cc10960a2b04d98d3d4482a099905c0549161ba26784b122c22543fca09f1187a830ac14560ab30f5987fcc109608ab0b5987e547a7224150b4287a22c08b207505bb835b4dc920c9eb7c2d9e1410514f8584bd82aec1b0e5db0b3c2c5aa4c47147858b0582acc109616b9123582ae2e70b3ff305bb54e16112a0b250f1282ddc6abe0baeb6c2c7a4c2d260de3160289f92cb0b08950f12828947f9a0baeb4c2c980c506949858faa8b69ae30b0a190f768b69ac30b1769056e5061612420b80bf42c20041a421674b742c200419821734bb42c874c18015685900b82002cd0b0b150fa951a1612360b1b0559836cc1966160b06058855ac50b0ab30f598246c2cb60a1b25bc82b72e90b0d490fb4825a45555448590b082002f10b080105c485fd411422b4cb842c2d24112a1edd04c9988e4120654050f1e85c8c3e4608a305cb832dc151e0bef058f8367c193e1f6d052187e0c5d02094f06e382f1c2f8e1fc7059282cec3e760cbb055d857ec1a0e168704538221c3ef60ba7048382aa45f426cf90442835bce0f21e9f174682ebc3d4a0b63181a827942c8a0a4506788241412b15405a67c8583cd00944058b8a87c543f86094cb402d9524112a0b2539889f7847a724218bffcc27741b261fff041182dec2ef61f7b047d82cec3e760cbb0f5d8249c114e08870f0385e9c5f420c9305b1859f42cc61f050b2187d4c3ffa0b1506e2527e613ba1fff04118335414aa27e905bd85dec3ef60b3b0f9d832ec124e08a704438781c19260b630b3e87c142c86))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e9da2c69ea74104a0da526c69aa74a7997a9db6b6823b4f9396a9d844a8264c3f260c530fdb82c94a2597c9db3f6992742fda1f0f0af78787cc2d9649da44e82e943fee176f04f794cb2913b0b49044a827741b2653cd0f1282894a23a0a1d0b0e8223c123e0daf04b78204c3c1217ad04638331c2d8e0b3b0f9d87aec14f608a705e38321c4cb20cd5052a8324c7d3e1fc506b189b0aa23b0c0104ee87ffc1046641d04a087c641132080f059e85cf413ee1df73af68204c3c1217c50f838221c16761f3b04938229c1b4e16431ecf5907616920d932ab6859943cca08af0fd790bd410261e090f8382cec14f608a7132c833546d2967eda6c69f7b4a7da556d044a87fdc9bda16b6a9f6c2254174a4ded043b5f7b6112a09ef06bb937b6164a53ccbaf6c2d24112a0d932b7685fb4143a161d0447827bca79a0a2504b78204c3c1217ad046392db4198d56ed86008225413ba48ed0f8c8226411ce1ff7040787c3ca79a1e250512827dc3bee08130f0485f14110e1f3b0bbd885d45f9948ed85a4822541b26616d05d2859943cca15ef29e6828943f5e08130f0490bd43e0e088725b6c2cec3e760a7b045382f1c5d0233050f245b5b61bae173712fb94f32aadb089530b685dbc3c3e53cd059287894144a6d75053b585b6112a1fff24169e1b43d2e3a41048d82c6c2e363f590559836cc17661e2505128226c14960a6b06ad826bc3cde0d23319687c7c2fea5cad05fa5e1b6112a532d29e687894144a73ad2f5a8b7ea80db0c930b2a87f12bf5b09930fff8212c14960ab306d982c6c12b616dd056e93504164573adbc568596c12b60d5b16a282acc1b660bb3048e829ac2e360add0bce8b8e4605e6bb50bfa82fd43faa1fb52f5a9eab44c7608130f048286410da3f6104635eab616c6177105568351c168e0b3b0f9d82dec2cf66374ae56c20043dba2dc10b7e832841a7a087d065c5e2b613261fff069182c8cae5a089b054d8a3bc15660db30b198246c17b623f8ab96c2734e65a472db5969ecb62dba734d056e5acb61236226334665ccb63e2e4374a996c285c9459632dbc968d57c5d020dc70be382cec19760a7b0fbd885d4ed09792d8b5d89524673d692d850c8a5241b06355ea896c7b743ffe3055045582aac2d560ab306d982ecc1136356305258356c6e8e0d3ca516cb7ec19de742d182a822ac15560ab306d9832ccec49742d844a87894144a1f2f2aba85ebab05b75c91ea05a0b613d6162ca416c22549b1a67cd0fdb82c9460aa08ab055582acc1b660cb324e259f36112a53cd0592878941ace0bb705b19f732a79b3f590b6e9293415b97dcd844a87ffc139a70cd048d82c6c2e363f59148c82acc1b660bb30f1282894136e089b04ed8292c1ab60bb70bdb85b941a4608130b619a3342cee67f529068229c194e08f1059d87cec1b8e0b0717408251419320a59065c82d644b2968cd8f6e9b2d4e1e970cd844a85b7415ba091d0bce929343c4a0a253e2682edc2f6e167704099cd3412b63da93ea65cd3613261fff059185b4c441d7d4d86a48596c12b60ab306d98582c5c720a6b04148c0bc2fea16690f3b87f54ac9a1ee50478830643f220aad11d3829a2ac9b0b49055491434fff2470d186b82ab2949b09930fff8a55c94a26535171c5f13618020b49044a87894144a0bb70bdb8204ccfea08a7065385a9c16761f3b055d834ec16f608c706e382d1c1b0e2e8133c6dce34155a08f1067882aa490720d40b9c6c300413ba0ab50b5a87cf41a820af5114a53636112a09771d2082c947eb1458d86a4822542e920cc9056485aa4c66a0825059287894144a25f7047695dd4b7ea17b705db85adc10ee0a7706bb8359cf919528d86e38269c5d022f60be46c3004169209dd040982d8c8a1a6b0d059d82dec3df60bfb0463944e4e61a0aa90bc08345416120a5d043685ba42c0609d1051c51c3619e2730d2d86c2cecd61b08a7046a8324ae61b0c0105a4834ec16f61efb289c8350415520d090f50834546431450d860082d2419aa095506498229c194e0b3b0f9d834ec16f608c7289c82c1c15520b590584833a41972086d064c83684b541520d860082d24cfea08a7065382cec3e760d3b05bd8231c1b8e5139058382aa45d020b59068a82c2419720c99052e821b49da2177504aa96a82cfeb0c930549822cc66995bf585a48364c83ea0c1d050e8587412de0daf0409878242f5a0b630bb88231c72f608acbcfac59ec3e760b46b4fac335442ea2a450649547d66bf6355eb0fac5c74519d41f585a48364c139a59752e7a9dbd614ca16650f3287ebcf5eb08af05b185dc42c8a0d07059d87c1c85eb08130f0482f12b9eb1edd22ba943d41236171b365a82acc1766089b04ed8356ce1eb3e17069e543d63dba16dd056e83274441e2dc5253a83774c56957758fff8212c14960ab306d98276c1636095b29bad08841a45637590ba8252286eb2dfb0b57955d414dd6d75858b831bc155e55758f048bf0c5f994575af5a9eed49d695975860082d2413ba1719044c8239c101e1df704fb82d8c2ee21e45068382c1c8ceb0b3b0f9d82dec2cf66124a53ac7ffcf66a1ec306918796c12b60d5b16a287acc1b660bb3048e822742e3a0dab0525829ac2e360add0bce91ad4af6a080f0447877dccd6a09f6abdadaed411de091f3ddac31bccd6a0aaeb5dadd6d4fd6a0aef0fd7822bc10261e090f3a82d8c9b6b48e52fa05d6d616920d930b0e87874132e0d2906a98227c12de08130f0492394ab917eb5a75a97ad63fce66b505f353ad65bf676b58b57829bccd6b0a1917e651ad610021edd0bfa82fd42e6a1dfd05e0832e2c56b6cb50b6e82b742e3a68b4b65ac7b743ffe0b1b0b8d836cc17660a6b06ad8d3dad16b08010f6e8883c2cb6095b0559836cc2f560a4b053585fd417ea087d1c12859d2f66b1edd0fff8a79c1a7a0d231c088226ac66b09930fff8fd642dba0add064e8ff5c94a265358559858cc468179358f6e8264c2c7a1e3d0b9187c8c11460a530b2982e5c116e0cb7054782fbc163e) (ReplayFast.packedGroup 6 0x5e6385bd87dec11f60b3b065d87aec114e17c70bd38ba047b3d4a63a4d2885f2e4c70a5510ba85dec3ef61f3b065d8221c3c0e3fbcba31c2d241b260a1d0b0e8265c3e6e088f048f835dc1b5e096f044f8204c3c1217ad04638331c16761f3b053d8229c2e760bc715778ba0419aa3e9eb1d1c2d241b266bc337e19c68c183a161d06bb836bc16c61771050c822b46c5a0b46b8d1d868c2cae5182b0d1c2d24ed460b29066b85b5ccd6a1f96bb51daa8cf5464a232d51822baf5470bb72d51c2d8ce5456aa384779288c14ed72a385a48364cc9460a650f32821dc115e1771050c8ad542c8964a3a5118359c176e17b73451dcc8c19e208132d868200418020d3b289c8350416b20a210fec832e41b6e16991ef49ac8e17022ded0b2d5cc8e16920d93040991434d61a0b3b05bd8231c134e0c67289c82aa45f420b59068a82c2419260cb90653832643e760b0704a2827943ea6165d0b9992c84109a086cad11c57acef861deaa511d6f0cdaea7e03352185cbc2ee20a192a1182cec14f62502aa11c364c1a7609a723818abbc13ca20e5198a5c08e973a1f3536d885b345676177518645bf0e10960a4b3be1c2acc1b66089b04ed8256c6cd15bc3bd219fa0ad787784326e19460cdd8617b70fd787f9c2e5e0b6322415370e18020b49059885cc43e620cd70fcb82d5c2dca0b630b2282c1c3e76167b050c82922dd870b4906c99460cd5860a650b3287994f5ea0876b561c3004169209dd226182754162e0aaf053b82d8c2ee27d0306a3919d4168d44c3bf218359c136e0bb705b185b9410266f43066a8324c507208a6b7a1d6c3418020b49069d82dec1b8e09a7289c82aa45f420d1505849e50c19260ca70f9d82c1c128a0cf106a087a848a870a5d25905e50e180209dd052c831643e7a0d410484830e4fa417e43ad219e90ccc856e4385a48364c1a2a0b1511265990e16c616633b415e90e16c60be6ad21df80cd487081322215290e13ba1fff04118255442ea0b7b153382cec1a0e092704a2825f42c8544438f049860af0870c0105a4827741b260c1d0b0e8265c3e6e088f048f835dc1b5e096f06e782d8c2dca177104568351c168e1f47059d87cec3d760d3b0f838371c194e170704a28296418b21f3d06a087f8c14120c3920365460eb2ea16b6b0c1ccc54d3ea1e48bf41c2d8c2cc6263b05579da0e95065a8310ba87dec6c762a66ad41cb69c41924302a541c2d2410261e0917e19920c15520d151c889320e16760a070f828cfdac9077ff915335120e1692174f0b9785b942ee24703059d829ec1a0e164504428781c19761f7b0554885d44875470385a482dec140e0aa910ba8221418122f4d0b2250c0e5cca283abe81c300413ba17d5055785dc41959550386c98be84484a1f52bc81c324c15262fa11afb8ba02e2071edd0661834f47642179abf01c2d243e525eb4b701c3524112a09930fff8fd6442767b7d0f849600c19ba171d0fd483274113a5bbd25288348c3c661ec30fca8a98c1956267b14e35600e1a9208950f6e8264c3ffe095d257e82e4c2c660c3304998348c2cb61e5b04ad8356c15661eb306d982ecc19660ceb044d8c264131609eb0fad8292c14d61deb0f6d85aac3d9a16b9055c87e5416ca09a9237e859b4edfa087d0fde878b2edfb2aad0bd1878b2cdfb090505ab51bf63dba507d37de8cf1c2ed94afd8f6e87ffc94a22d47186382acc1966160b0b958306c13b650fd069187bf415720a4b06d982aacf67950fd8f2d8256c1ab61eb306d982ecc3e160a4b0b5585ae4b6fa0ab8bdbec2734e6f95b7d844a8264c98fa0952b9bec225413261fff2e5e836cc136617f306058362c3f160a4b041582eac14d61deb054d8236c3db616b9055c8ca2cc77a0b230b2d8796c1ab60ab30f5982ecc2c16172b04ed8c2643e1616ab2dde83374e8fa0b93263ec3394560d747d844a87b74132609530619824cc3f2a0b65203e941f63c261fbd0631501f6df7a33c7384285db2df7b1edd069e8aab43bfa0ad90efa948242ed95bbd86a4825743f520c9d044e98a22c77b080106a487b7413261fff05de834f42bfa30c70f7e823642db20ad905598348c1702160b04a5825ac61321e5b0b6082f0413821eb30f8587dac3f3652bd0b6987ea4556552bd844a821a419ca6e210661572f63ffe0aab0b0d8256c17b60d2305919f974917a0ab33d9e522f63dba099304258c31c2d720bbd339e82e4c3c6616331c2988c1ace7b09931cc38254af67b6b3d3c1083372d67b0d49044a990841325533d840083524112a1edd0fff858643c320919068c82c643ece0a570bfb8303c161e170f048087c043fba0a3d065c8212c18960a4b0b258792c15661eb306d982ecc3f660d730ef98582c19160c2b0bd58276c3ce609f30fa587f2c1b561feb0fcd87d6c19e60aab058d8256c17d61e6b069182c8cdaba59dd055b82c943cda0d6d25ee85d24efa94bdd86a48264c3ffe0829236e92374e8ba0889066e85b4c12a61e3306e182d4411d159dd86a4822543e120da5306e820a4b9ba0c71050c91b743c4a0a250f7b8bf342bed46dd84c99237419ba16d3054e8254c17463a810f1982e1474595cdd844a829b42c1e51f50f7b8789491ba0cdd05e683734170948dd86a48b8e43ed22762b06ec3524112a09930ba494d7414da171d0b0783374a3ea16330f7b8254c3c4a17b1134a54d76baba160f332e85cd44bd95d5d8b7a85db2dabb0d49044a8264c2e4a0b6d0b36919742e92665d3f2e8330c17260c9d14ed89d8afcbb089504c987ffc3e861f651f6c8254accbb089d37bc519761a9209930fff820a4e8ba4c5d048785d0c78c62e390f198370c59dd4c5d85869e172e8bb0d490fe895b045aae35ecbc2ec22543ffe0dd1048282a4411ee0a790fa1832545c723b26b7cec20043dba6e9d0f0c8246417ee0b0f065c9ae76aeea5faca5cec300413ba0d0d0f3a82b34bb622b3b055a85ad43e7a0d4105fe888628b3b0b7b059d829ec2c91699d848d8596cf659719d8b058242c15660db30b2d82a6c8e59)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66cb860082d24e61a0b3b04538324c1526165517d09ab541b4e0ba7055487cec19760b09052e827ec117616e90f688350291970c0105a49e4b43cea5e6306a082aa42e120a5d26da5dd2ed216594aaba5c2674b9f2086ca3a5c20043ffe6fc31d408230c4a420cb90b2d8796c15661eb306598252c3e960db906bc87d643e220b80aca5db12c4c7616d70ff3831bca3ea177105b19a92cd3ea17e325215d92e14f6167b059d87cec140e0b07194a5a92e12920a7b0b3d82cec3e760a072a1182c1c55296c4bbf019ba2cbd166d7539c587824102672632825825c4fd066a42a825c364c679a0a490b31829ec1af63cfd059d87aec2e260a070f838269c3d4e668510e15ce2e5f9a0cd5052a885d416f6177b059d87cec124e08a70443827743ffe08230f048204c3f8a69f50b4987ff41ac61642af45d9ad419ad6e8b860082d24e5161e41059885cc414320a49053d8fd2479f9728b860082774da165b0b28fa837542faa0b490f048204c9a1608c7066385b1c16761f3b0f5d829ec114e177b06d38321c14922fa10f388324c15520845068a90bd2b6170cd5052a885d416f6177b059d87cec114e08872a855b42e155e65b2a685c782410261facaa85c7824102642f522ce821141925690b85a49dbd41b25710b86a482d241b2651b305dc8cd64df865a231074820a42cd24cf33e05859943cca1faf050c8782485ea28250f245f02efc060c0105a493fcc3c820b310b9887cc4108216d7066b828641492167b1e7e87cec3bf60b0714c08d6da9fe70b49050c97bccdaea45f30b9787abc3c120813324182aa43f2209710f4e8cf3414923fe30b31829ec10aa4c82a2f9d67cc5f9a166eacf9cbf342ee20b6330f989ceca84561f38fc887b943d3a31c4af79d73cc18020b4904ee827541baa0c1f055785b34181a168706c382cec15760b7b04bd8c5f2b9e751f5253185cba99e70801060082d243f2e0a77043b8359c3cee17b705db919cc2dea16cd3c9692b4c2eda5e63055489fa43f220c310b02829441b6e3de90b2d8796c15661eb30659877cc19160acb044d8276c3e966173171c9becc19a2341906a087d6471e9617384c987ffc19ba08e9058e82fc412a61f5906e18d0628ce7081305b1906cce4e61e9d34515c9ce1692587305498324cd5aa0d5517d082aa4134e1f91047882cec19f60a68ac39c2d24114e0ca7059d87cec16f60afb055487e44e3656fb38f6e87ffc13860d3d0f4c8eebc16f20cb8add9c5eec3f760b3b065d8269c154e3914a1d9cff1453d23024aed9c7b74132639390fff5d6ce180a082eaad9c2414159d65b3a8fa85cbc10261e750f049c98ccfa571b3847889b22a3677eb330d9c2414136d41b3a4fc8d912fd677329050c82414169e2fcd0ba755ace7eb278d304829134af567095b2e19836cc1b323a62b959c22543dba099336598ce8c17264ed2b659c20043dba1fff06ee8c31c15660cb304b582434cc6608950fff82574a0664a510b0a970cc9e671ec306915dcce10020d490f6e879b4b2660cdd0fce835a43ed24a5132299484c4ec616b9055c87a241b6609c104d9857cc1536274aac99c22543dba1fff04ae940cc94a23fc50b0a8348c16466453118382ef42d716633866e8b8e491ba174306d98b59c149616b9055c85b042db20b80ae19c7b743ffe165b04ad8d24c15660db30f61858ec14960d330afe82ae2a067089504c997f4c3ffd7fd3b8f4917a2bfa70b930b698274cb4aa3061059159f4e13ba260317408f414763e0a7b04bd835ec71aa0b3b055d87aec134e0d870f538be84141a169306be8d692b3a7165906105a74e460a0da6a4e9c5eec3f760b3b065d8371c130e353aaf69c30046a020b48a769c58543f3a3b13069e8e14c7352089aad69c2d24d92625fca569c5eec3f760b3b065d834ec1b8e09873669cba0468c94cd38b5c82ae41b32099913b85134ebf265752bc69c264c3ffe6fc3184c85ae415661e990b2d8c31c1a460b231d4087d0cdb255753a5f188804136e1e6d20a99cd4cb5254b539740976c2e6a708950fff83054f2a64a511d898370c1a46165b1a4982acc11b22ad6bca9c264c1726276319d1836cc11b20a4b055c5054e1002089504c987ffc2c0a0d4f060a9914c2d720ab9046c87d64d8a60b9313b18e61c1b660b2304d99a5a2d8a71fff252887e741b863a82b229c212c14960ab306d992374794d485385bd87dec16760cbb0b4385f1c88295f938f8499e4c119e0da5050c9d64acf2709930fff9bf0c613216b9055987a642cb630c706918ea045a8e6d9396d5878cc54c57593856792f8c44021ee705ab859a4b92616cf05a4822544a060a7b059d82dec134e0aa904b88aa0c2e9e1fe5354996a4e2c0a0d4eb549c95f42eb2084b052582acc1b6627631f425724e159a6492b649cba04f7aa17c704b88b0d2c9270c0105a48940c14f61e7b04bd82cec19760abb069d82dec2f0e16470b9387eec1b0e0aa90b0294c4c18621e7506688f434181953138600827741b261fff0411826443f22083106a0834342eea3c192ed88293417fa0b330fe15444e159a0c0cb089c300413ba1719044c8239c2cae080f3bf182094120a0cf714dc96f8c2d6e16a504fb5484e112a1fff0ff98202c18160a0b055987acc1b660bb306598226c13160d2b05558256c4ec6164b0fca8348c2d723f35110a8e102efc708953af1827dc3c4a6e392df1c2a64df8616b8a5f1c7ffc2c160b0b055987ecc2cb61fdb0691922f4164575e386429e78c2d6e29b9371c5e78e3e1254e3060496b8c3f125ce2a8f1c35245a8e0b1d056c8c31c19ba0ab905598292c2c160db3246e820a2b5c70b490bb88ecec16760b7b055490b8e3dca2b5506225738e12aa217506228f25c16f554e3850c9a38c3dca1e7117a683112d1c750e30bb882d8c746950e386a482d24112a0d930bb18204c1bc61df705128e44416760b7b04d382aa43ea616690469820a494a21e0b0485820543d660db305f9828ac1b96297abcb1c3524112a17490b549b80c104a0b250f1282894c745) (ReplayFast.packedGroup 6 0x171b055982ecc13b60d5b37fddbbec12a54ffb8600834ec1b763f4cb3fdda7ecba3547fb844a87ffc2c16090b0559836cc2e9608ab048d8596c15361f9526108248cb242177914b78a792f3f70d490fce940ead3f7214d16b891212e3f70d49044a8264c193a3066bf7dc2254142a0af8b77dc22543ffe0bf906e18348acdf708950fff85fe4775d5afb86a487b7413261fff065985acc13660ab30f59836cc18d6091b0bcd8596c3f56090b05ed85b7415ba16230b698254c3f3a0829044e8330c1bba0dbd2bbddfa1413e9677b844a87ffc1a46165b06ad8b51415660bb3065985c6c15ba73bb20bd82c941a0a597aaabdc20043dba16d50f6a827d2b2f71777042787e3c890a08ed3f3d8313a82f729571feb5f9ee7a721f77052782b34c6f1767b844a87ffcc076082506ca82a543d2a0b250f92824942c4a433b0b6e82b74123a179d3add8240c1a46165b04ad82acc1b6617ab053594eec8d4208ed068285e3c3eee084f04c78363c189e2e8105b18204c1b8e380533fa5ceee3e3a3e44a9ddc20043dba0bf5314d9f2ec3e020a3d0b3a5d6ee1a0a178f0fbb85ddc109e0957057387e3c3c9e098f06c78300416927cbb06278204c15da3f651e709798c16c671e9186b82a4c114e0b3b046399e32857728c9106f5f2eede764cbb2e8d8da3a99771fff15e78f6e451ea3599069182acc2ce6174b06358c994c5362e6f2e8d5fcee1a92174929225bcee10021edd399d8b95c9302368f0f8087f74147a4a813ec05ccee3ffe0b0304419ba6a86771edd0fff8246c1636171b0559836cc17660acb044d829ac17360d5b06918248c12060cbd271d830f4c5360982a71dc20043dba6a3b048c834642eee0af92f4d5a8ee3dba0d3d0bbe9c0ecceb60d050bc78213c3c9e098f06c782bb410265db13f908361c680a67f4a41dc341415cd703b86828b77aa07752450414580ee9c36525b286d93f6c2fde7d5aa7edd9f6c2c320a0f3bad59f6e3ffe4bdb0481877e41a456bdb8fb6976c297b763db0bfb87dbceeb563db86829536ccbb61f8f3bad5b76e1802160d0f0685dd47a1965db844a87ffc3ff26d5b049182b542c3e0acd0fff8235416aa16050482830bc199e08c3040f82bb4bb62168706c382cec157620df0b53832bc2d260a99040987ce42eb2086eaa6dc2004112a1edd0fff87864123217770ffc87ce2a1b7084b05258592c15660db305d98582cf235775bb6ad91d6cceb70d050fbb51d6e65de1fff0efc82d541a46090329ec83414109e6838beadc583cca926d5ba32d8a3bc112a1fff0ffc9196c7eb2089b054d82acc1b661ff304859abaa82b73e4104895f96e180209dd04ea8375411de084f04d29af628cb708950fff858e43ff239c939755c96e3cea7fd2a92dc2004d336160b0f058242c15661eb306d987fcc13560c6b048d93b1417e60a2b0fd5826cc2f120b89314d85b7415ba5b9b2e8d85fd417ea0dc1045082e02b73708010f6e8264c12320b19048087c043fba0a3d0b3a857d4105a17351ffc824cc186608c50bf85a66eea36629b2b4d931c4c33708950fff87fe4dc355e9b850282bdadd3708950fff82014d281569b8f6e87ffcd9365d1b056e85fd417ea162306de93c6ac53708010f6e85b543daa15f4b64dc22543dba09930fff9746c2fea0bf506918588c2ff20dbd278d85b74d5d61f0d0b6988fec10154f1b84008246c1a360b1b234282acc3d660db30659836ac181617893c42837042e695d1b8fff8220c16063f7eba8dc29ac2cd60db305d99e46e16360a0b390d5a46e43025db0a48dc20042e820cc10f465846e6cf67e1aa08dc2c143e897e1b8fff85d34dc371e8325755386e2cb6095b06ad82acc1b660bb30b058302c2e36721bb57582b72a4371fff0f418d9ecec497c1b854e82372b837173905b082a443cf1741b8508830c2a8370829060a87e528837165b04ad82acc1b660cb30b058302cc0373d3910ab5006e3ffe1e230b2d977ac12b54feb8ba49d192efd717410f4855fae3dba0a1f1d208db241a795beb8b8282e12d7d70d490f8e822745b561f9d041450fae10960c6b3312577ae15660db306599d7ae7a7249c4aaf5c5ecc6cf565eb982a9cbac11562ded1b3d5a7ae3dba089b1bb08b8841a7961eb96cf82dea83d70bed1aaf5fbae3c660952af75c2254d5d6162504928da3aadd71edd0fff89e5c15ba238f171c5abae55be0d48a575c58e4e5d70d4904c99be7418da50eb0fe482e94142e0dd705fb87fdc13de1f9306299aa74a25a08253a16543ae112a533d29b585fb43d2e17370f87857bc74824d8d1fac836943c4a0a2504d7955d43cdd536b85a48364cf2c67b2b060e828742c3a1e1d0ba987cdc111e091f3f95835dc1b4a0d49044a87ffce3560daf0f1296f8c7eb24be304149cacc2d3e73ab05368227ca0d6096f0ff29478c94a21f9d3d598348c2d8608cd0f3a831342c8e1e47059d87cec2d0e0bc71a9d541ae3c1208130bd68231c198e16c7059d87cec3d760a7b0b038321c3e0a42f5052a87922e757080106a4964cc19ba1f690fce9914c94a216b9055c8b51c4ec609990b6c836cc13660b80b8d5c3214cd56096f0f0482d8c2ee208ad05a387cec2cf61648b355c3524112a0a251fac9e34c97c608290ff29cacce9562d4728f182b64c8a60ab8ba55c20043dba1fff1d1685ae415720ad9066c8981c177a0b99359182c8afe570d49044a82c9453723f5925f1820a4e5667732bd95c2254c22656b3041282a543d2a1725059287894144a710b05869dd2c3f2e0a77043b8359c2f6e0bb7040982d8c1a920b4937659272cdf96742b059d834ec16f60dc704d382aa45f4216690649820a4194e20e90f9d826dc160e16e53ca182512e8570c010f2e8341c1a8e1ec704538324c1aaa0cd5045982514cd960b9d041082ab2df971ee52d86830041b260d3b04638269c5f420c93065387cec160e0a8705a3825141932474b04db8316414b20d410bda833d42e12574b05565272ecfea08a70b5382cec15760dc706c392d4add970cf104789232c8366))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16330419878cc555e61370ba49a4dc175216110fca82e04e3ae08a534eb82c143d8a1721049085f42d26f080105e887f442c421f50b09bc3524112a08293deb8b6bc2ca209d92d1b87e542d8a5beb0572568de112a1e952ceb9875c2f095237840083524112a1edd04c987ffc17260943066987b4c17861efd057e8fabcb7ae08293deb8594416d21e6905c087e54b3ae0c250b8285e1411823aaebdebd915c10015bd7840083524112a17490434858441702179934eb9975c3f2a1f8512bc87852cbaf0895054a9c75cb3af0b051c2a5a75e10021e2134105c75e112a3ebf30ebc30942e0941d7840083524adae0b81063887aa47af156d78400828041582785705e856b5eeaae0d4904c982c742e3a4f5714cb8254c1236171b2403858cc3c660ab305d99cd2419660d730b058322c15e6759704148b6bc11d216513c2b53d5e10020d4904ed87f6c15661fb30b3987dcc12360b0b056e8b95cb4ae08293acb85da43e8235c8baabd955c8cae7596b2abd195c92ad45578b2d8356c15660bb3114b5255e3ffe16dd16a28246c1a360b23055987acc13b609eb282b8863c6ff54657ba2b9cd24b4af1fff0b6e82b742e3a2e390f6682acc15d6165b06d98d6bc1a457457858e9cd242db9645785e89dfac2fa17857840082e0416a21f41056087f42a0af080104c987ffc163a16dd16a28246c1a360b1b05918348c15661eb306d98250c19a6089b06d5827ac14d6214f061687d041a69759784c987ffc852e0ab304ed97a5c163a16dd16a28346c16461eb306698a532bd2f569706ad8b51417663296ab4bc7b743ffe0b2306918a65c1a3620070f59836f4137a682ca14bc264c3ffe1eeb0b2d9e25c16460b1d0669828b2892f4b790fff5e25e3dba1fff0f7585e6c2cb60b230661826f41b7a162caf8bc29b4f62e49171ef695a12ae2f1edd04c98eb9c3ffd7b1785369e45c4f2e4916a58bd205c164573178f6e8264c3ffe091b0b8d82acc1766089b04ed8356c16463ae706915e45e1a3a2d4517f35a45e2c725c16a48bc7b743ffe0add0b6e82c742e3a56eb171c82acc18d6179b0b2d82c8c1a460cc314cb837741b7a0ddb04fa87acc3f567e84ae0bdcbac14da611b0659826ccb5f60ab306d98246c6b5d68178b669405a902f5db306915c05e3fe22208a80bc7cd4ffcd601786c388ee4b3cd7fe785aa8b29abfcf1fff0f74893a42c16090b058582acc1b661fb30b2d82a6c3fb62da704818348c164636692ed9894ea9bcf16050f175d79e2c0a1e8eaaf3de0843eb965e78f6e85ae4768e2d98acf3c89bc129169e792d58e72293cf089504c98254cf3f63b27181285854cf096ee7850c8b69a9dcf0c092f695db9e1a92089504c9820a43fca1f950bb28254cf3f63024a973c26cc15365b66a173c239458dd7ce784b18e692b9cf0c0104ee878342c1a16b5055a825d41aea3ea0ac73c2b0c171968e786a4822543ffe1639059291d9c156608ab0b2d87e5416460c1533b3cb4e47391476786598226cb6cf39c928335ad9e18020b490ff083044192e16cd0f9a8b9645872178ca6b3c2254164a6d5b14ab8f4e45ae239c8acb3c3524112a1fff05928e72419061703044d8326c15361e9b055987acc1b661fb30f7987fcc1096174b0495822ac2fd6165b05b982a2c2f160adb0f1d8242c17b617b30fca820a47a7259c0a433c35b4cff5706786279419e7a7272eab033c264c196609b30559836cc2cb60bdb37fd55e9e1a92089504c987ffca34e4aa704818f7a42cb62bcf05598276c12a60dc3050a9c69c16da095d2cd393fac7f8959a78fff8227411866986b8d3d9dececf551a786b699fec900e20e91ef482b742cb6095b15e782acc1b660cb3060591214bdd54aa7844a87ffc8f0e6ac723039fcecb44e0d1d385387c94465e16830f819081c7dd20c9527a39d9eae14f080106a4822543dba09930fff9589c5c720ab3047685dac2cb609231ef496484790a0dc31f748ffe412a616bd0641830541ad20ddb05ed87a34a7b21eb306d987c4414560adb04d982e0419c666273c63995241a0a178f24f45589ebc0e6986b313c22542c4a1ed90b625689e1a921edd04c987ffced8e2bcf04918f7a4b2420dc31f748254c3e0616bd064182af43d7a09db06ed82f6c3fb60ab30f59836cc3f6616730ba587bac12360a2b056d82bac15360b0b056e8338c3d9a08290b16835a41b620bb10548879e41af20b791dfc9e31ca7b232ef381d9c71e1a0a098f052787ddc109e16cd0f3a82bb4cb1176c7ad6382a7415ba1feb0f598346ab58f293b171c5ab1e1a92089504c987ffc16863ee93b3d93d1c182a0a1504a987f6c3f660b0b281d5e31e154a09a506c75a31e16920d930b0e878743e6e0d2906a98227c13da55c8a7a3c7b74948e5347056e8a3bc12363359069e82acc96924146a9a3c7ffcda8e20e906919e7ec5b896d47840087b74828e79fb0f058242c3d660db305b985b2c15360d3d067e9691a828f08010f6e8264c12a62dab06ed833f43d660b730b659691e13f26a478b1083542948f0d490f6e8264c2e92504705598246c2cb60add1ef485da43f3a095316d58376c19fa1eb30b65827e2a08f1edd04c98226c13b6163b171c834f412a60add1ab78cd628f0f1edd04c987ffc16da1e6d04ae9fcecbc0e698705a18230c604a43b305598226c13b6163b069e8d5bc12a56987840083524112a09930fff91c1c15660cb30b058322c1596096b066d8276c2c76082904a98370c12460d330f2d8256c7f8a1eb306d987d2c3ed60c0b04869bc1c3cd2095105c087c4492361e8d05e0837041af21e950f445bc1e3dba08e904fc827c42bfa16e2a383c20043dba09930fff85dac2cb63025049182c8c790a0dc31f748ffe412a616bd06ed82f6c3d1a1eb306d987c44151609b305c087bc412a208e8af03c2254182a0a151ffc89de415663024a303c264c3ffe08ab0b5582acc176609db06ad8dc12840f0d49044a9506c8ff620e8a603c5f0c554d740784c98582c16160ab30fd98596c3fb66ffaa403c264c1236) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x505f8f6e8264c3ffe0d3d16d5994d411354f9f84008596c12b60ab306d9832cc14963d66b5cfc7d54973f489f040083524112a1edd0fff83414120a16050f5b826dc1b6e4aeb2d118ea0411867ecf0b2d8796c12b61749060a82acc3d660db3064582b2c12d6089b0fb5829cc121a491b0b70878842c4209210474827e4e7761f9d171c8270c2dba08e5069e85db415463a54a44fc300413ba6d1f270f85c64113216570f0782b343cea731f353782cec14f60da504a485dc4c63d731f84b89747cc63f09f733ad9c2bc95d55d1f8b5290b8ada3f0c0104ee827541baa0bd5061b87fbc159a0c0d0b438361c16760abb369c825ec12e20da504a45387e18020b49350f82cc42e621637106483122d43f656f25759bbbcafde0acd0f3a8b89cb83f0c0104ee87ffc10460a7b059d834ec1b7617870b2385c9c1a820d0d0b048334417423c19052687ff4efdf0c5d2e0c55fbe180209dd38f7836944c062503053d82cec1a760dbb04d3835042c120cd105d087ff43e7a786f0b3e825c4b75e2a833525898eae3df0c01067a835041a760b3b053d8b89adddf0b4105b89b5bc1b4a5aeeb377c200444f241852d6756bbe4c062503053d859ec16761f3b05bd8269c15f6080105a4822543dba09dd0fff8235418aa1e550482858142d9e162f113c8ea04fd9e0b810b2d859a4182a1621049082acc15520acb044d8264414d209f926978270c52821f3cb6b7c2b343cea16b506d28aceacadf726f32a482b343cea0da50600827744a062603159d829ec156a0b3b069d85e1c2c8e0d410686833446c423c18b537c5e1c1a1a6d38b937d9524159a1e750b5a82d5456755c6fae57858dc3fde1e0f0f8b82bbcddce1676bc37c300416921fff0411834ec16f61efb0bc38591c2e4e0d4105548343419ea0cd1052e910144ff95baf8600825c4c35e49af06a0828842c120cf506688312414f60b3b27fd82d64f832080137e1889e44c2149af869d82cec14f656aeb0d7c2d04176a09913357826ec3e76167b2b57c2d544a0566af84009073c184216cf064c9bf0c44f23d66a957c300413ba0cf5047a8fa82b95f0d052d9785adc3eee0a1925759c2bc13ee16a50bb893e14129170af8400822543ffe1e25371c9bf0c44f208c3054c89d3417020cc10ba0924bab65f0c0105a49b4bc3fc2081106b382864159a691b06185b4bee99e412ea697c364c123a099d066e87d4c2f3a0c1326035a4be2c124ee6a497c7ffc164625671d828596a825f080106a4822543dba1fff35e787adc95d609050b02826dc1b6e22791d408230cfd9e0c150b2d8796c2e920ab30f598322c1596096b044d87dac1876090d248d82e043c4216210490823a413f273bb171c8270c151a08e5069e85ef41ba56bcf860082d2413ba0a1925679f33c13aa0dd5050685a1c1b0e0b3b055d82dec12f60b55048282524159e09711b329fb3a839f0d912ce95fb3e1a921fff10748ea04118608290b2d82274112247b8ad67dbf0c153208b8a567c300416920b310b9893e1418917ccf85aa9f53cc02e4ccf85669739ae99f0c0105a482f5c11de1e29043b82864159a5ce70b4387a1c130e0d87059d87cec19760abb069d82eec3f76097b05aa8241412920b7106a08314419a20c30bea7d3e1470295d4f8f849a23c18da0d6d0f3683414ec9d454f865985acc13660ab30f59836cc1156165b050d8242c17b60b231c938348aec9f5c4f3e275593e196609b30bd982acc1b661fb30b2d82f6c3d360b232b8b8348af89f4c0f2bc75713e112a1fff23b382c94a5ce50670559836cc2f6608ab048d8596c1216161b05ed87ecc16460d230f4d95c5c724d578f86a4822542f1e1e4f05738213c12ae1f77062787d54bf7220e904149863c93d208250f5282a94131e0d8f06b287f943f2a718f84558f5642d55618f97408371c104e0b3b0f5d85eec2d0e16bb0b0287a3c7bd2165b0559825ace51f0c010fff82434159a1e75060687f543e6a16b505278350411860cd13a0d8959ad11f09930fff9743ce62e302f0b6e82b74113a455705918348c75020d430b198fba412a60bdb06d9826cc1a0a50670f47830142d1d5d0fb1078cd642dba0add113c9a83c821e0d0534875643ed6ce1f16b487d703c2f1e1e4f383387ddcfc1d410f981c8d25afc1f089505aa858143d1e57a704698a55c124a1f6d2a909c71ad41f44851d6f9cd34afee5df6b107c3414b81e5fb8be07d1bdc136d5c0fa83389ce4881d4c0f86a485d242d5254053f9d5103e112a1fff23b382c94a5ce0ab306d9822ac1236165b05ed85b741a464d67109355fded96a719d0b6e82b74e69a5eeb1dac8256ae7ef1fff2fbb9abdac7ef091b0b2d9c7dc2db95df784008596c12b62f850559836cc14021761044d829ac5b82767ab8fbc264c3ffe0b23069185b4c734e6ef784c982e4c2c662007056e59bde17da632ca37bc33b4f5ef4af7225c983dad5ef777706a452bde18020b490b208790416621731059485ca416ae0da50b24829ec16760dc70f028255cdf3a63771353858dac1ef732925bb9fdde120a0dceafbbcfa5c1a465f172d6b5ddde876e4a770ba485ea4193a47b7283b969da96ef55b321bb5cdde129279f50f9658dded22e5576a1bbdb8e4139a0d052fdc9be74ecee557784c987ffcc2360cb304d996bec15660db3048d8596c17b616dd211082c8c2da676c6bb3bc24142d9e1ecf050c9a05af4ef0d052fdc569de64726067349b529de1a9209930fff9db1c172616d305918796c1ab60b5b16e287acc17661fb30f3985c6c2de661853deb541de3ffe1f73057985bcc15660bb30fd98276c2e360b5b29ba51ede3ffe0d7305b982acc3d66091b0b2d8376ca6e943b78f6e8264c3ffe16dd16a28246c1a360b1b0b8d87c6c16460d23055987acc1b660bb30fd9832cc1ae6160b05c58272c1856172b044d8216c13b61e7304f987c2c13161fcb06958292c3c561edb057987aacbb6641d7285b8d2bc6ff6095304de820cc2c2550b7840083524112a1edd04c9948dc6ff6095306ee82ef4137a) (ReplayFast.packedGroup 6 0xab30f59836cc19661f4b0fe587d6c149616b913a682e043e8217410fc2835e419a60b4305d1733076982d8c16a60877db6983a8c14aa075307498209f757a0a550349830a450bb88ad5309831fff0ba6889e4c235d8c1840983714b61a1f06d460c2d2416c60b1304fbabd043bee0dc50f838221c16761f3b053d85dec3c9209490404891035e83ee41044a73d06112a1fff2ea782c951f020d4d05a68783c1a1e1f3505aa8235418aa1605048285bdc19eefd410efba8d0416260dc52ebc87c1b4683081306e28a8d41925fd41c3c0a3504160e1f3b0f3a87a1c1819cd418b4e85cb31a83089504b283594f65209f6caa0c58142dede54185a48225414320da5116a8b25c13ee168706c38789416760abb05bd825ec3c9209490b028241412e216f7067b82aa410121df77720c5f942eb23c28e720c22543ffe0a1906d288b5413ee0d050fbb87fe473921e25044d82a6c15660db30ba585f2c1156165b06a5a91041a1e2c970b438361c16760abb04d3825ec2d4e2fa104a487a4c120a0cb10651833dc15320d650fc269106112a1fff0482833dc11860d6504918dd5469d21f94e420d5c5c16458841844a8e724164a6d5b0f4d8d5c47a71a041a24b82b73808317bb1650b6e03ff031fff0ba687a0c171e094f0bbb8593c90cd8f818fff85d3419c2619aebc0c7ffc193e174d3c9a69e063e660be30b4961e06112a17590bf288043b70309dd0bdd87eec10f60b3b065d87aec134e0aa7155e64e06999e168706c382cec157609a70b538be8416aaed81c04087a4b5b030d49044aa7204142a0c1504148242c8f0a0db304d98f4e30b0309dd046a82d55b30316930f4985f8c5449a98185a48371c178e17c77c0082cec3e760cbb066887d542d0e1e470fbd830c4181a1f9106c697ba415518e81ff80830043ffe082306c18ba041b8e0bc70be38209c16761f3b065d87aec2d0e1e470f9387e1c2d760c0d0f9a85ad4192e0d410686833442c9a77ef052667207a1025deb5c406b2062f761fbb059d832ec134e0aa71dab6520619aa27e905bd89f941676096314726e207d102d881840d82c6cf835e881844a8264c15560b1b0fca8274c11b9d081844a8264c115617eb048d8a3fb010316633e737fc06d7b60b5526e077c062dca764acf80f9c0419aa217505bd823ec16761ebb045385e9c90bde70184ee8ca7c1b25c7018fff87a0df6030d050fc76ec063bda4984ed80c2a643d099b018fa18239412f1ab01857082fd396030b4906c9828742c3a0d77044f828641b4a910104b79fddc44f2718f308d8793c112a99010bf2828141a5db50186008371c104e0b3b0f5d829ec2d7609490f2482dc46a999901c880825bda2020daf1ff785dc474422834e880cdcd4112991018409878243c9217ad1bd2829ebfc030d49044a8264c3ed21615066e87c7412a58e0185a485bd54c02fa0104949e1fc1aeda60185a4878a4f0fe0876fd00fc00416aab200ed00c300416920c29056882974964249d906186c806142661b319ac9688d8401a201b52382003840308950682858143d6e0db71ef48596c156609cd0bb685b7415ba091d20bd85e743c4a7c4d05b182edbf0030c0106e38209c16761ebb0b4385aec67d20c0cf800c2864c2bdb001913c915fc1b4a1fff31bf9fdfc161a08c31d408596c3cb60ab30f59825ac3ed6090d20ff825c412920a7b0f3d825ec16760cbb055d834ec2f0e164706e387eec1b0e5cff2e378cf04e51e08950f1282894e04541ffae37825c412920a7b0b3d879ec12f60b3b0f9d832ec15760d3b06e3826ec3f760d872e7f8cf04a9fd5cff86008277413aa0dd52889553fee51e0801060092bac92360b8127cf8288419320d4104c88ab22feff5b7f060f825c4c02e09492ed882b343cea6d6f2e0f56dfe3f2209710f4e825243caa2ec4b1bfc25c41292167b0f9d82beccafe0b0d2abfd197cb8dd657fa73f85c7a8aff0c0104ee85c6411320da504b8825242cf61f3b057d9cc7c1a1e4e7f8fc887a743caa0a68b33fde1fc11ce165704078223c3c1e0a19363f8343ce62e09cd35cf9c17ad8ff16cd0f9a951fae8ff080904e2551fe1b4a647f8f3a9057c1819787f860082d24fb7e0a410ff08204418221f17050c82b34186217bb0fdd82cec1976164706e38261cbb6209dd0f3a830342c9a1e7d1b105f6fe18020b49255f8790416621731059485ca42c6e0a190624829ec12f60b3b055d8371c1b0e4415049b9cc5c9c3e4aceab5fc2774f7aa2fa10b0688a046b4e1692a55fc2d241b26403f060e828742c3a1e1d048f8354c113e0a192e9f85a7c2d9a0da5305f5a2fe1b8e0b3b04238349cb1cd60bf84ee87ffc10461f3539bb82dc4120a533f059d85a1c108e0d270f0682e3414fa0ac2a99fc30041a7608c7116c83502ba7f731704e682004112a1fff050983414120a16050f278373c1a5e4aeb2d11889e4750208c33f67830542cb61e5b055987acc1916096b0fb58243492360b810b108788411d273bb16e45b0fe141208092f695d0fe14f6097b321fc2cec15760d3b06e38361cd9a5483fad698a0ece02e2da6b01fc84841a45403fbb6f823bc15de0a1906d282b3487be1e49053d825ec16760abb069d8371c1b0e2e8136ed50f7e112a1e090fd783414120a16050bc78233c105e0a2537e185d642fca39291ef4822e43f2a165b0f4c85ee4156669eabb6fc300413ba0a19216f827541baa1fef05668303416aa415eb16fc3024175942df96d39857c8cbe171f066685c7c1b4a4b5f36af82d2416820b91061883414120a0c4f0b6792bac15a20aa905bd82cec14f61e491acf878242d5e263b337752d7e169217bb0fdd82cec19760b7b0f3d8b5e2dabf0c0105a49a4bc3c920a7b059d834ec16f60d4105548234418aa4542b0afc79d4ccbd415f85a485a1c1b0e0b3b055d82dec12f62d78b32fc3694cfa5465f85869cc5c139a4b9eb52fc200417022b210b705497e1692168704c38361c72f20b3b065d82aec5f720b7b0fdd825ec1862315905545217edb0a0d92b82fc2c34b95d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174d060f87fbc181a647f0b4387a1c3f220b3b0f9d8231c134e0c477cf087d4c1b3a178cd8c8faa441206c69106c99af643fde214d044d82acc1236ade105bd85dec11f60b3b0f9d87aec114e0cc70bd3be7844e29c69192748242c1b660a9b1ce4a6a461a0a084ef548fa844183eb2911274883a4ab65b291d048ad2441b26ade105bd85dec11f60b3b0f9d87aec1a8e0cc70bd3be7843ea6166366a06d2463ffe091b058d85c6c66b20ab306d982eccf5ee0cb3044d8276c3bd60d5b0bb682c8c1a46611b2ed98c014109da091c0488cd64ab65809186c9a1c4411a60b1d0b6e8337414da179d0ff782334181a1687059d8231c134e20e506d661c4613261fff62888254c13b60bdb0559836cc2cb609b305918348c3c8616c3668885b7419ba0a6d0bce87fbc119a0c4d15ac830339a23091d708887fbcc2360a6d248b8213c7bd22e54e288c264c3ffe811105598596c16460d230f21858cc15ba0cdd0536824743fdee11184668303458720b8cc088c226c13b69e11670887fbb3c230a6d248b8fa5c6cd1ce11846683034c8fe1e8706c385aa43e760abb171c8311c12f60cdd147c824742f19ea1185869cc5d72c2089504c98364c3ffeade105bd85dec11f60b3b0f9d87aec14f60d470f638331c2f4e1e4904a49342c2de2177104b8831bc155e0c2579f0aff843fa608150fa98598c2e5a091d066e858cc1a46165b06ad82acc17662e390b55897337fc308950f6e8264c3ffe095310518276c1bb60ab30f598596c14560a1b05918348c1a860d3d0f7e82bf42d8a28fb0ff28ffe419b9f3e1844a8264c3ffe1e5d05c98234c2e861f1d0bb282e7416463a55065185cb35bc30d9368f0829ec2cf60b3b0f9d8231c134e0b476cf0a17863ea6f9e1862e8378c1b59d9e185a48598c2e5a091d04ce833741552179d316f7478678820b48c8f0c34143d6de1e1ab2787ffb43c3080106a4828c42c621e3104988799c18ae09d70feb82cdd8dc2179706b68262419c2a6e186828795b8dc30a1959708f92bf5c31fff0591924bc3cb60c910f59879cb95c3175706628b20c15adb2e1844a8ea043cb61eb30fe5836941a0a1e577a70ab38539c308d706b2b6c0359c3177105b1955d4d495f4e1844a828943c4a0ad717e68235b49c30b494470828c418ae09d70feb82cdc146e0da5050c920fb11c3667f0f14824a41032557ec870c59dc1ace17970fcb85adc14ee8e00dfb0c5d0c3e3a2d66cfb0c20656001ef618b2d8356c15660bb3060d85aac51f61f94cbb0c5d24f041e7618fff8330ce20639a70fcd87b0cc07ddb61844a90b9c3ffdeb6184008352413c20de105e87cd863dba1fff0482858143e9e1fcf19f8834f416861e9912907758744020ab8ceb0c300412923bb9053d825ec196a0b3b055d834ec1b0e0d4106ba858330ac316dd35f582b7372c3f161127476586112a1fff0bfc87fe42d1dc96184a9858541051f1618b058242c16160ab306d987ecc2cb60a9b0fedbc2837cc31fff0f4c82d0c11721e2305bc859e31cc31ded2aba7d986112a0a97069b8e90412360b1b0f8d82acc1b661fb30659878ac3d56611b1cb7729867d9e76b4c530c7b743ffe09c3047c85de41a7a1e990b3c884441171fc618f6e8264c3ffe160b048582c2c15660db30fd98596d4f420a9b0fed8236588c30953069e8370c16861e22ec30c3524112a09930fff85f942eb2eb2153d082acc19660acb04e5830ac13b6f8210582b608414960db3055587e543eca08e504148254c3cd20dc304fc69e86112a084b04558596d6e4208b8edd0c22543c4a0a250b57a0e8414dd8ba186c987ffc11a61f430fa98788d47430be30b6185ccb074324cf17e67f68618da2fccded0c933df401dda1844a8264c1532af416880836e4102a66fb04a975686112a0d657810b44034b431fff0ba6bbf04c23629bb22a7766862e821690ccd0c592c2d71e9a19422832cb534316050b177268613da16cec4d0c300413ba17190f8c8226418ae1ff7050787c3c151ef2a10ef6822542d6e1de947c082bb43c1df6a184008225413260ab90b5c82e243fe60ab306598322c13b609530b0a87e5411d23f351ace7ca863ffeebc1765087ba42eaa0a190b5b9753d1f020b4d0f079c96c1a1deca1844aaa284104a0b250f12828942d6e09f70efba6f051f82f7c1059d829ec114e1e4918cfa5c835143ab210b5b836952141f0a18fff82d3590822244c850c241419ee08950fffb3c841a1e0b4d1d409fb3c65ce09e92e3773c870e4284c172a08783b6e431f950472bc8832e430b4906c9a9e041012224cc390c7ffc49d220e90ba69c96c3c1deb218bacb8883564308950fff877a4ba9e8f8105a68783c1a1e0b55392d70c863cda441b5d10b04841002f5211e9c8905415721699182e7d486112a1edd04c987ffc196609b30bd982acc1b661fb30455820ec17b61e9b0fca8285412a60b1d0fa18788c1ba609c3142a70486112a1edd04c987ffc11caf221045c8905411b209b30bd9836cc3f660bdb0f4d8254c1a7a0dc305a19006b7443084b0b2582acc17660cb30b058282cc035f2218fff87a6418f23ee90f11788862c161e0b048582acc3d660db30425828ac13660dcb0582b60831843080104ed82f6cd6620ab306d987ec4109609b31eb37e08613960c2b208d7608610020ab9141687d146cf61e21352f7c08611560cab055582acc3d660db306598252c13961f4b0fe58292dcb81efc18fff85d3509826916c7e0c2155cf81f7c185a482dec3e0e747f055479f0616920d15372182aa43cc60b7b1e4b8291337831e712e8f7af06139a089578e087ba43bd2099505ca893a42d6e160b04858342c1b4a0ab306d982ecc1096174b0be5826cc1b960b4b371ca0705cb830801054c822e44e9a16b905c087d042e82db01053c85c142eb20db8f8e0c22559e8216b7050c836957d821e2540e0c27dc16c69ec0df60db8e43caacec0cf60c5dc4129233550f2273b0799820be54b60827dc16c6a4c0cb60c2004112a09930fff82a641aca1f950455832ac1556) (ReplayFast.packedGroup 6 0x78974ca87f0261326165b0f2d8256c1ab60ab30f59836cc176609db0fe58302c2e3690517fc882b741b4a0c3304a9b03c41b0a1ded046b85dc416c6331534fa82523201387f177f88596c1ab62d45055982ecc52ae3fd716647bfc63dba1fff05918348c5fce0afd60f88cd6416861f43282f82b730fe308950f6e8264c3ffe09e912748891412160b0b041982bf41b661fb316e282a6c3fb6313905917f7c6139a96f0def8c596d43e23e96cef8c7ffc163a25aed6f8c596c12b60ab306d985eac14d6db90caf8c7ffc7dd20d230b2d82acc15960c1b19628217333e3335910037a7c6180209dd06ea82f542faa0b17048fbf64414ede1f186829d79b43e33b4d1274707c6ba9ec150c0f8c7b7413261fff0635829ac15660db3044d8276c12b60d3d27998254b2de3080106a48225413261fff6c5882e4c11a692710518858c43c6209310f338315c13ae1fd7059b878042d92ad716eb882c8c2cb61e5b04ad8356c15661eb306d982ecc18560c1b0fe58302c2e36fd71045eb03c536e20ad306c28235c3d4aa0f1056e87ba43bd208ed567085e5b41e3179d6fb8703c6112a099304ca8274c2db9df7184c9a6dc415a60d5d06c2bfe4411ae0da50ef682d8c6abe09dd181a87cf42fc60bfd1a37ab38336e308950b6e8e9543bd216950f5185e5c198a08d706d2a398415adc3718f8e830d50721fd71fcb887c747af5dd718fff8250c2e86f970d6b8c264c3ffe0c6b053582acc1b660b1b04ad82c8d1d6216d30fae7e5c613261fff4f38bc5c415ba16dd0b69944841645f1718fff8246c1a36171b055987acc1766089b06d58356d10a20d22cf38c225413261fff0f74877a4132a179706d2877b514e2afb104c98796c1ab61eb305d987f2c2e361f5d0569bd34314e351217938c7ffc16461f431f25649c6112a09930fffadac43dd209e90af4877a417d2169504ca8c3ec10020d4904c987ffc3dc209e105f085f842cce1767060b8245c2d2e160105808259c1b4a1ded7b58a7ac58762dfb10535836cc1636095b1ddd87d73bf6309930fffa1ec55f630b23069185b4c3eba091b068d82acc3d66089b06d5a21430f631edd0b2d8796c15661eb30ef9830ac11360dab069e85cd4694209f504f3877f51ba1c3b18f6e8264c3ffe094305918796c12b60d5b0f59836cc176609f30fa587f2c14e60a4b053585c6c18e209790fae85b9c15a6e1b10bfa821f43f0a16b90ef38f73419cde1b18570ae2c43bce177105b1825251cc2df00cf58c7ffca2420b230fa1b89431d630c1b224b7dac77ec21ffedb58e5ac4e62e2ce8cb58feac4ba9e295760a88cd642db9fab18400835243ffe16010f64b32c415ba091b068d82c6c2e360ab30f59836cc1766089b06d5829ac1ab60b2306918250d10a1ccb1fa5888ab41235f4b1844a8264c3ffe16dd0b698274ddec20b22c258c21f415c217f4dc58c36643f09d8b186a48264d9da2165b0f2d8256c1ab60b5b055987acc1b660bb30fd9877cc2c160acb061585eac12d6089b04ed858ec13e6098b0fa587f2c3ed61feb0fad829cc18160a6b0b5585c6c2de609530fe9a24c5da62c331056e85b74153a08c91feb70cc610020d4912748378417c232c51d597b4c610020d49044a87b741462163104988799c18ae09d70feb82cdc3e920a9d0b6e8265583a20ba3191a87e8b1263080106a4822543dba1fff6ee8a90c4146216310f18824c41b921e67062b8275c3fae0b370b80a28c42d2aba31069987b0c1a7a1675061a827d374631edd06aeb0744121a0a8d0bde82e8b1463099306c982b75ff22179d0499836943bda0cc5056b8782410262fc3282582dc4c30609630b3182cb4a55e1f5334e982eb34863c5d1040083524112a1edd04c987ffc13c20de105f085f842cce1767060b85a5c2c020b01046487b24472a1e8d1962830d413ce0d3d0f61a0f4415baeb61049987e5411daabd17128822543cf20d650fcc829c419c21788d5e8c259c3be20da5050ca4f44590617e6c9e8c7b742d8a0ad90efeaac0307a308950b4a835741a65ddd18fff8350c11860ba37128a97431ba309670ef88369414322c830b6285f9b4ba3b9d162e8c93a45a8a3fd7056e6e74610020d490518858c412621e67062b8275c3fae0b3760e8bfe443bdaa1e0e0e8c22543dd21de904ca85e5c1b0a0da50ef6ad3439da3080106a4822543ffe0b230691a054566a21ee904f4857a43bd209957468ae584e62e33450518858c412621e67062b8275c3fae0b370bcb836943bdad4d1044d82acc2f96175b4668c2e8de9a30d855a68eb38411add4d18f6e95c5c1a7a09db06ed85bf415661eb306358286de4a1e8d18f6e8264d76a2cf5112748582c3c1620e93a0382acc3d66e7610bf58246c18b60ddd054e895ec1785cf518400878050ea2b751f3b08d9a413b60ab304d5831ad10a187518fff82d0c7c95bb5184c98226c15360ab306d985fac12360bdb16bd6cd465fcedd51044d82a6c15660db304558246c17b62126eea8c7b7413261fff4ca88254c6cd21e330b1987b0cddee3b27056e836f41b666b2d0435b654614d6577acca8c352413b60ddb055987acc2fd6091b050d82b742dba9761054e70546120a7c0ec0a8c20041a9209930b0082c0411921ec951288254c13b60ddb05ed82acc3d660db304d5831ac12360a1b054d87b75a4a22dab442885bf5e4a309f50f869579ba4a31fff05a1b8946120a16e6d128c264c3ffe16330f618370c13ce8451044d8326c15661eb3063585fac12361fab0fae82a743e1adb90c228c7b743ffe0d3d05a1830142dcde851841982bf45b55c851cdc8829db10a31edd069e85cd42dfa09f4c828c264c2dba0add0569830cc12a5ff918400835242c621e3106c485e5b5f23083504fa73e4611361e9b055987ecc2f6643eacbc8c200411821741053c71e463ffe08230f2387c9ca141db918b3a827d337230c0104ee82b5413aa0dd505ea85f54122e1fd70607877e5fb21c39185d187e130723090d05467f64614260da50f76828641b261fff58c883534169a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd768fbb4c245c3fae0828ebb4c352419ce1e57041469da7f2d2a16906a4822541326e3690fa487ea4193a486716d5823b412661f950412b35a3c6d30993054e82e4c1a92085d0b649219ce3f608250476b35a665deb56933adb55a36ad30c377854755a6a7b2483b42b489dbc566e3814c2b4dbb9d23c1f96986a487ffc113a1f1d14f38b6ac12461f9d0461a85a410520d570f028795b42d30d050673705a610020d49044ab1324104a0d9505ca82a543d2aa9a90640827841bc20be10bf082f242f9216010580823243d921edd0fffa81a41bbaed896234a09a42e36886905d9836f41ab60b22c134c264c2dba0add5ad4ad1a338d3089505928789412ce1de7050cab38368d31fff05918348c1286293b26d8711a613261fff0b1aa21a415baadf106918a65c2c6627cec434c246c16366cb50559836cc2f56d950d034c225413261fff62d4a0ea412360d1b058d85c6d33e23359055987acc1b660bb306758226c13b609f304f5829ac1ab61ecd3466bc5c416460d2338fb976cc19a60a2d4ea482a243c4a0870c1d4c5b7415baeda9058ea57c47565eda98fffbd6a4164685a906917d6a61326b5a98f2d87acc3fd60a9d05c9944838b5329e17128616a613268ea90b6985b741636372178b86a6a6112af2a905188799c18ae09d70feb82cddfd5217970592a9b83fd5308956754828943c4a0ad747308235b9d53f6a90f2b63aa776a2b750fb54c225576021ded141a8ecd41b8e17c7059d832ec14f61f7b10ba8f734ed0a08d7061282b5be5531fff7be4b32a4748257eb048d85c6c15660bb306598356cc2360d2368648593b99530d490fffb74a5095209c95ba49846c196662850b59612a7265284c1113c8cd64ad0a16dd056ebfca47bd2e1f0f854e8d2414edb0a9860082d2411621f970f7685b5c14329100ff94c35243dba165b0f2d8256c7d2e0ab30f59836cc1ae6094b05658226ce7761f4b06d5829ac1a7a6e8541a4827d43bfa97910b7e836e413f21769510064ca783e22fe7398b8596c5a8a0add0559bf323ba53b1297a94b07c4e62e16dd42e482b73ea530d490f6e8264c3ffe0cc904e487e4c18a6be2905918348dcc52ea2926d882acc18d6091b13566c4a61a92099349148332413921f930629a38a57c53165b06ad82acc17660c1b0b8d8c5831c531edd0fff8348c7502ea297314c2b7412360b1b0559836cc11360a6b14eb834f3d4533cad0559831ac2fd6091b0b6e960b41539922984c987ffc44f2349719ac85b7415ba8c2905919cd342da661f52b75630a610021edd04c98596c3cb6095b1f4b82acc3d660db306b98252c1596089b39dd87d2c1b560a6b069ea0d2417ea17f50b7e877f410ea0bc10f60835e414f216d306dc9291c1aa209f8fbe4c35243dba09930fff8377533926cb51d2085b7415ba9dc905a1b5d2416460c650b2d8796c12b63d17055987acc1b6673bb0f3987d2c14d6fac90bfa677261a921edd04c987ffd0b9209c906299448416460dbd0bfa88ab418d585c9bd8bbf3241566699cece4e130465dd99c98fffbab2416860b230b2d8796c12b60d5b055987acc1b660bb3065985eac3ce61f4b053585c6cc23656851d2085b7415bab74906a487b74e7767e8504fabeb2610fa1e3506bc85ea41521eac9ce648596c1ab60ab305d9832cc2e36611b1d2085b7415babcc97e64dceed83e1bcc98fa787814171d9cc9844a8cd15d692c1f1726485c951f02d4c9851287895ecc1e4c9d864add2583e1c4c986a48264c1426e0c90ff682074152e0d370fae877e5e19329bb5864c34142c9dd0c984e182814125de0c986a48225413261fff79a485e943f4a0c65040b87b5dd69217f96da4add261a0a0b8eeba4c7b743ffe0b4305918948412b6087d06d99ac83b693ab4979b066d2665ce3a80f5a4c24143e9dab498f4db3e443f6655eaf9a4c22543ffead490bfc87fe4f4eda349858b8247d37218349840082e042e6a087504fa6752613ce0a0506736b52610020d49044a87b7413261fff7ef885d8d1b120c810f70827841bc20be10bf08599c2ece0c17048b85a5c2c020b01046487b253092ca4967848348c2cb60d5b055982ecc1596089b04ed85c6c1a7a095306198cb1411c60add04f385f9c3dd21de905528259c3dda2c82e524c7b7413261fff05c9bdac5f8920d23057e834f5d7120c9afe24c7b742cb61e5b04ad8356c15661eb306d982ecc1836089b06d5829ac2e360d3d04fe827d42e6a0b1d1ebd66126112a1edd04c987ffc1bbaed8953c482e4c12860b230f2d8356c3d660bb3061d85c6d81e29df15b5887ba43bd20be904b3836943bda9eb161d869e2613261fff55c48348c1066095306edbae263d66314cd5c4c264c2cb61e5b06ad82acc3d660bb304ed87fac2e360953061987d74153a163556f87b6263ffe0d43061a8959b1b13080106a48225413261fff4804828c42c621e310498834c43cce0c5704eb87f5c166e1e010b8087d242d92d6090f74877a417d2169504ca85e5c1b4aeb096444bf224e62e334506a1830d42cb61e5b04ad82acc3d660db304ed87f2c13361f5b0539829ac12a617f5061982b843eba0d1d7d70b6c043d321fa3063e7f227691209930fff82c8c1a460b430419ba344420e7896da44c264c2cb61e5b06ad82acc3d660bb304ed87fac2e36095306198804c3eb9c8898f6e87ffd03e2cf0906918596c3cb6f709055987acc11360dab069e827f413ea09cd0b9a73c263dbae85104c97dc263dba165b0f2d82acc3d66089b0fe587d6c1a7a09fd57c8823b519a1eb098f6e8264c3ffe0b9356b8bc9c42cb61e5b04ad82acc3d660db30615825ac11360cdb0f3987d2c3ed60a73608487c742e863a5561b88328c3bda6ee7069e8cc5413fa15fd05fa87d1415c20ad704a4879242c727ff91188825c4d87dc1098fff82a459c1209431f2587b741af21e994258738263dba0d3d0afe87d1415c5d6098f6e8264c3ffefc0905918348c5fce0833057ebc82412861f43069e8ec84c7edf20984c987ffc12a62dab04ed82d0c1566) (ReplayFast.packedGroup 6 0xe0b9844abfce43f2a23c96ad07fce6112a1fff040ab5ce42e060c831ce48b6ac1136254d517475ce7e0429f19044ab7e641325c7398fff87d0c775e09790b4c82a433673099304a98276c17b60ab306d98212c2e96165b054daf9855a72c1d8c19cc27b5d131fd398fff8270c11b2dd6104fc7b4e6142a85d8d69cc225413260a95060a8285412a62dab04ed8376c11b20ab30f598212c16e616cb045c82ae43f72a2015c8c7c4e6112a09930fca85f94182a0a1504a9835247a7217050414903041ba62a4d0bc4b6c043cda0862db1cc27b505d22e58cb1cc2004112a1edd048187e0c5d020dc705e385f1c3f8e0827059d87cec19760abb0f5d85eec14f60cfb0afd8341c2d0e08a7053387dec174e09070b5d8be85dfb21e19048c8346417ee27e904828581411ee0af7581c822e4fef20a25055b857dc17da7684d81cc264c3ffe084b062582acc3d660acb04ed87d2c775eb81904a97bf661a92089504c9b366510b2bdd90bd287e9418ca1ed7066487edc120a1de90592858143e9e3055100887f3c11560aab046c82acc1b66366106598292c2d322414deecc3005cbb21e371d62be9635bb308950f6e8264c3ffe1f954f0c8239588c1e5d9d8ec879dc499e9058c2ecc264c3ffe0a994f8ca308412a61f43058e8268c74aac1d8d8ecc22543bd20b25606cafd65fdb1c1d98fffa29843c45fed9844a8264c3ffed11906d9825cc1216088b06a58232c3d960b2b05558256c17b6a0d9596cb0c841aca0a994b608285412a61f4370f48788b65b3080106a482254132609b9526c87e54182a0a1504148254c2d620c9d668c821a41416169105d982d842d8299a0d26cc3524112a09930bb282d9412a60829196287e743cd2d8815d1082ec5ed42f11974d08f4e341b327e9632c703664fd2090543acafd6618da1e75474067d661a92089543c085f942eb208e50fb2bf1854f4208290559827c5f0418759e88c836cc2ee6090b06a587b2c16560aab058d8256c17b6fd5905a7858142f9eda59622c85cbbfab3089504c98364dccb209b90b028353c18aab9590bf2828542e9e095364d08234c16c639f13c816e5661a9208950fcaa45651cb2174f7440833942eb23f85110064566112a099306c987ffc3f2a8e59046987b4dd1021f530f1185e7547418e5986a48264c12a60ae50ba4a77a3ccb3f4596d2cb19669bce0c017d2cc795413daa058ed2cc225586428a590fca82f9504b18a5986a482254132608e50fb28254c10521f9d56c0609661a92089504c983054142a082904a983275d4328ba0fa2cc221528b2a4590b376516788b24de7522cc7955e0b1c45986a4822541326c32143c085f9411ca1f65151cae20310b3d059040f7c1672232e0593d947416615da90598f3aaa603c0b30b9104ac681663e6ac059c88c8303417223aacdfcccf6a41555df99840ab5e641566094b04ed8254dbb429ae9517475e6618e6084b0be5aec6499a5c79986a48225413261fff0ff6820743ca60a97069b82c3c143e099f0b2787fe50b322e8106e385f1c16760cbb0b4387ded1b32097766ccc2fb4c8298d99844a877a5cb32476717708e903cb331fff05a6a07a4153d8599844a87ffd4d32da9906a682d34153ec19904bb877a523320c6d744c64667013208dd1b648e72383330c0105f6828656a32d51925699d0fd3ac21f910b43879242ce20c31059d85a8453a9a699844a82c943c4a097720f5826bbb5330895794c87ba43bd2097705f6b9c03e53308951d208246c1a360b1b055987acc1b660cb304a58272c113647670fa587f2c149639c904bb82fb46abe09af0f12be264120a09cefc4cc22541acae5c0ec4cccb1536020952f44ce0ba4b9cda89984eeb1ba43e7a0cd105e387ced8f21909984ee87ffc104668bf0f9e60266112a1de9688c8cb2411b99f19844d82a6c2d361e9b0559836cc17661fb3042585d2c2f960d4b05e585ecdcb81bb19cd8c822e3b633be61069e66c6610021edd049c8248415b216e1069e87d0599d19319844d82a6c3d360ab306d987ecc3ee6090b0bd98c59bda3372eb70f08c8e39a3308010434b66842f11b519a92fb54662c1a22817b7479466120a0cced28cc264c12a61e330b198ec9b72331fff04e1823642df1e9198fff87a6416861e78c48cc5a946c3df119844a877a41b11d11984d99d7ab22330c0105a4830c415a20cd10554835043d3a29c4cf0cc7ffc11b209c31a64a9e831c330b4905bd8b9858c31d6198b02824142c5e8c190b677186616920b7b0f7d82aa414ba0ad10b747a8662f3a08dcd50cc2d2418aa1e5505aaa7fa44a060a7b0b3d879ec16761f3b065d82dec15f61fbb6d0082aa43f2225a6c60cebd05b0c1f419844a82e542f2a88191274790661b8e0b3b0b43a07a30833160b06158be3370330dc33f7d760662f961fcb055987acc1a363db8c40cc582c12160b0b0559836cc3f66165b0b6d82a6c3fb6b5e8dff4c7ffc11862520cff4c34ec11760b3b065d829ec3ef62175128175fa63ffe174d467479fa6962e1ffed3f4c35b5f7d1c7e986368933df7d31fff60b48240c1606088310a68226c19360a9b055987acc1b6608ab0bf58246c2cb60a1b0485b53a3bbd30ccd0f1b677a610021fff06e18cb14fdf6172106a86d7a63dba09930fff9056c7c820d1354f48254c3ec60833069e826f43c45a9e98f6e8264c3ffe0aa30669834f415fa1e22f0f4c22543f2a17790b3c607a63e6a1f6d1a536fba6180209dd0f9e8280c3d721e050fe083563edd309dd04ba835d43e7ac6e91c648371b8dd30c0104ee832d4116a3ea0ed74c7c75b6c19ae996fc8332bd5d31fff0f8e85d0c121a3b94f974e43853ec24abee974c22542f0a61d70fc268ba6163a09a36db060ba62d0e0d87059d82aec134e16a717d0bb60399d30da30fc2633a63ffe096d0541b05a3a9d30d49044abfda413d215e90ef4a03a561d2082905188799c18ae09d7059baec042f2db0e98f708599c2ece0c170b4baec0412cd80e9fbb483523fed316dd056ea9da42e3a0b1d16d587e741a0a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb230691858cc7bf1f1c58400822543dba1fff06c0858643c320919058c87d9c10ae0a570bfb8303c2e1e09010feea5b143ff24c70cb62fed1418da0d050bbb822541426f4c5055b879b41ada0b250b07b9615028a09030f5282a94fe761ef70afba10641566084b0be585d6ca9b6168905c289a541745f4c58f8483695c98a88450b07793161a92089504c987ffc14da1e83050cab3843dee1e25045c8212c18960a4b055987acc1b66160b04ed827cc3f961feb0fad82c6c12b60b230691a9d142e920b65332e8261419a6a518d3a2c352410520c71236e7ed1698e208950fff858e43ff2b3450ba68583c1426b944d9a2c2255aa8a0ab776a282094144a1e250afb87bdc14321eed17e67b5163ffe97050b41836943d0681450b0775516112a1fff47c082c942c1e97050b41ae51616aaf244eca2f8944112a0d65054cb95e414f18945844d82a6c15660db30ba5822ac1a960bdb6ed0605178f32f2450fc785ddc19ce1e5705c78253c15da08954b22877a58c899645ed22a1914120ad960e322edde43d6d8645dbbc87adddaf25d4eed22c7ffc1a9a0b4d6e228293b948b08a7321f85a9be48b08950fff87fe5108a0d975c2283534169a1e9f0576b711695a60c010f9aad8e490a62e8113f48371c104e1e55059d87aec19f616870b5db0163708b0aed7422bb5e4f269e845844a877a56ef20b76c422c225597728e854dc2abe143bd280457bbc87edb008b3ecf6fc2adde412cddf85f28c986cc7c965fe6d7c2fad247c96e251728cbee15b40a5d4f06368240cdc91c785f68ca4c647391fb85b0d982fb5aef2bda0cdc2c2004112a1edd06c08786412320b1905b38215c17ee09010f8087f75830a8d85059287894156e1ef705f6b25e31b0bbc850f84b9614120609ed49c0796161a921fff2575822e52e0a168904258312c14961e6d6c42726161a92089504c987e54130a1e8504d185ec592c1c185844a877a417d20b9512748582c15660c7304258f2531d0b0801044a87b741772ce0506c08786412320d19058c82d9c10ae0bf7048087f74147afc850af482fa4132a24e90b0582acc2ce6174b17377f217b90abc85fbbc82adbb90b0d49044a87ffc3e120b250576bfc15270209032575822e52e0a168904258312c1496d885855987acc1b664c0f0b058276c3f961feb0fad82c6c12b60829059191b741a45ff058f36b60657be29705048183745b20a090f758285b341566e704cb82dae741171e705844a859cc2e96091b1acc8b9bc1acab0b90f7b7ac16112a09930fff8582c19d60cdb04ed858ec7b720d1b058d87acc1b661e730fa5836ac13d61f5b052599bec1a6a1f3904a9bf814f3f62e6f420c9706c2dc60c951fff7641613261fff04618a3d41246091b068d82acc3d6609db0fa599bec12a60dc3485c7f816112a1f650b8e87ac46caadb010bd173816112ae07957bc87c243bd2ba05040b87b5c16de305519e491d9b740b0aed4d027681710825d4ecd02c2005e40a098140bcbcfe572f1f205840083525040a168104f08378417c286b8c102c3524112a1fff75fc8a4659cf2e57923b394b9cba9e0ab306d98240d1082170306418e7242ce61ef30ff98212c125608ab0bf58596c2ee6168b06a582f6c12761e6d064d87a6cfe761eb30fd9820a42f160adb0bd9a35e47a7287f90fcabf804182a49e706dcb1ce30ff308950472967045b561f9d066e7afe63dba17dd72fc832bde7f3938117408371c3f8e0b3b055d857ec1a0e08a7048382d8cf2060c01181a8204c13ca08850522859143f822980f2fcc22541aca0a9976bca4e045d020dc7059d85eec139af6f9044a8264c3ffe71a7527c8246c2e361f1b055982ecc3f6609db06ad87aac16461f950fa19fbabedf308950fffbb3e41566160b04a58272c13b6bcf90f2d8256c1ab61eb306d982ecc3e961fcb0fad8292c2d5616b90fca85a247ad21f4327106f3e67502081f0b66a4163d9f31fff042585f2c2cb6175b0b5c82c8c2d121f4361c8693e6112a09930fff9ae74e34e16dd056e822e452ae417b0b1982acc12a6174b045585fac2cb617db0fca82c8c176608f916ab82d2c4b91af79fb3ca9de418eef77985f6adde66bf69f00ebbcc240d3e0197799533885d44bf9a779e73ca05e5caf2eb790bcb88ebd92f2b978f5bce8de4499eb37904b3b25e43bcdb3799274bb5e444f2f9793c6968de6112a0d65054cbd5e449d224cf62bcbb5e612069380d6bcc3354c3d627e8c6bccc8e44331f57984008352413c20be1053c795e62e96be790fa5715e644f25be37cbccc8e5e5d1b979840083524112a16310498a738392f3355f3c968ba041b8e17c7059d832ec14f61f7b146f605e62f961fcb5f3cc2acc3d66089b04ed8796c7431ce7984859a79c41d1f679840083524112a09930fff85e943f4a086506328205c16de0cc90fdb82fb510f21ee905f49a4b452921f2f0bbe82a6568f239c9044d82acc2ce6174b0be5859e414f2db0104618d48368f31edd0fffaffa44a4216ef05a185b34e87e0d3d04a48226c19620ab30be5b6c0310f33055045582acc113639c979b0781e6112a0b950592828943c4a9bb943dcbdee5cf7217af0fdb99bdc3e5df7b999d78259c2fce632d0ef379ee77b4209031267a4e030f731797046b82b5c475e632ccddcc31dc195e66f7043772ee610020d49044a87ffc1a9a0b4d0fa6bc2e41502168104f08378417c20bc9044bbdae412062e8106e385f1c104e0b3b065d87aec3eaa09050b02829ec3ef616bb0b738279dc3720b250f128cebc12ce89190ef3786e6112afab90ef482654675e0967448c9da143bce17e7054c85d645221f6b9844ab0664120a09670b73877a4164a86b99d59beae6112a09930fffa8ae411360c9b054d82acc3d660db30ba585b2c17b6d898d15cc225413261fff1ce4a92e4192a0a154a5c87d0c1686095316d58376c6dc2b918ca5cc25e46242c1d8d25cc7b753c320d3d748c85d2c3e960ab30f598276c19561e5b56ec7c2e72c728338d85cc2bb485765db0c85cc581415ed) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1667052b8375c2e6edc951c0a829ec1af60b3b0f5d8371c134e1ea717408bc7ca519ed958efcbefa35b2b09a506d287adb1b2b08950fff8585c17ae08ef043b83695402a0c6d4b4a8240d532a1ff95b4a85e3b532bf1950521b2a5415ddf1958bc79cbad952aa601191c832cc136617b3113c82acc1b661fb304678596c17b61e9b73f49d6cb6d2b2835050cad4032d2bba950586877e5f52a74cf05777ea57494a32eedd4ac7bbd652a0aef0efca2a55952bd9c9399462a563ffe1e8319776ca562deae295707285e3bc52b08950fff87fe5dc4a0dd114aaa9803b92b0d49044a87ffc3e1284150b1c87fe4164a9b150b0b82f5c101e1f6f0477bb8951f0252e723b39753c73920c6d0f3682bbc1b660ab3048187a6c12160aab06b5823ac16360bdb0f7987fccfe761fb3041485ecc7a720dd1510a87bbc2d9a6db1652285a1c16760dc742c066c561a921fff5cf2ad055b40a52e723b39753c73920c6d0f36836cc156609030b818320c19361e9b0bb98242c2d1608cb059582aac1ad608eb040d82c6c12b60bdb049d87bcc3fe6084b3f9d87acc3f6608290bc582b6c2f663d3906e8a885493ceb61504478783c1a1e725b0f5282a9413ee76e70efb6d85616920d935cd2a1854183a09973463618563ffe8a150482858142d9e162f43fc87d0cd1cd8a15d90aa4854192db215fae2824dd242b16cd710ac2d556c71a21586a482255fc021f952cb3833743f3a0d69252887a242ecaeae905386d05615aa0d17041b8283c2c3eb9450bf761057602a32ef068287ddc15ce09570f278213c189ef01585aab8d93602bb9e506b6abb943edea0158efcbb893802bcfe50f708599c122e16970b8ba85a42c72cbc4e7f2c3524112a1fff56f2858e43ff2b9a55ef2b8f942d9217970592bfe443fe60c0b0559836cc1836089b058d8256c7392a040f1f2f681414260d670fcb835dde789bde5868b85f5c106e161f40126b797f6021df95cd2a17949076c5e504d28290ca7b26838e2f2c795da04985e58f8b828dd1049b9e58b7aa4793b3cb08950ef485e5412ce0a77055b87edc12ee16b77eb26479789cabce57b72834143d6e1f8f0bbb8795c19ce0b8f78126bb962c321ff70507b6393edcb08950fff87fe5b5ca16190bb38315c3fee0a0f6d0285adbb5cbeae505b7a3f13d5cb08010f6eaa8943c320919058c82d9c3ece0857052b82fdc181efce58b87a8d9379cb08950fff835b412ce1797055b831dc3f6e0d050f5b87fe43d0684c130d971396161e0a1f135fac39412edd8e58efcad71331cb8f8153f47a3967dd2dae90f8e82a34772a2664d872c35b56049d0e58536aa89321cb0db32973783967cde08cd0b4387a1c1b0e0b87059d87cec15761ebb06e3877ec2d4e0c07511287d5411aa9d610b4987a4c12c6bee8ddb2c2d24112a098f06128363c10261e09356a9c98c15520971282578d962deac5a4d1b2c24043fba96c4c1b2c23c4e9a9fd658400822543dba1ee904f4857a43bd2169504ca82e55d4ca16d50f6a8345c2fae08370fb78587c1a0208810bee831dc49d23401048582acc1b661ef30be5831ac2cb6175b06e5bec042c721fff05098369534cac70104fa82c8c18da0a6d0638ab385ca320caf0fa182a641746d2e8cd32fc9142fddea65c6d2858e524cac26504eb893a59cf27328c932c2cdc49d2ce793fbb709963ffef06512748582c12160b0b673c82acc1b661fb304258596c13660a9b0fed8e7241646e7e932f38d9ed50ca15e7060287b9b50cb66fd30d98933cbfcdf065840083524146216310f18824c43cce1797050983695df4a16f579227be96146e25df5512829b418daace1046b87ffc4a060a7b059d8269d5b4a93a50f59828ac3cb60d2305918cd142e863ee96784b2b83274b0d930fe587d6c3d0a0d8506cc8328c174633150469883935b4b1e3766d2f77a554318da5d3708cbbca7b291e11a6b920ed0b49a5a5b2a4b16961a0a8144c2d2d7f9c17dac7e8dcd2c3004112a09dd056a827541baa0b170feb830dc11de091f60d2877a56ad1c1a5c452831b5f14a16395752a5a959d4a0c1ed752c35b590a1cea58ff785b3590a208955d5287ffb2d4b08950fffa92943fde0acd6428aea963e125d4f297382c948ece09031ce48320cfe760db305598203419361e9b38f48242c15561ff30f5987ecc3d4a0aa54074828ac2f660aaf06378f4e4b581a4a58fff87a0dc3c2611afc52f62943e12b568ec52c29dcba9e486704819f96c3fdd88a5850983415614b1fff56928240dda4ada0555128e7242e060c83044d82a6c51de0ab306d985e742e9608ab048d8242c1a960bdb0b6e8933d0ac2091d75929643d0649eb25860082d24112a1e410b9487e5ccdfa0da513b7ac2a43c4adda0c192c300413ba9d2504eaba7c33a4b68c740127b4976b8af524d692ec094ba9ee5257a92c2b9c109e09570f27bcf13ca4b0b4937ceb3715d24a16290f8b8359c17da667ef492fc494186e0a777f1287fbbe24b0b494412b049414521f9705f69f6fb824bfe2506bbaf683fc4b0b4905f6bf7141252787ef712c2d241952161705eb823bc3c520d050bc7b681410ee0da5551282bbc17daca250481b8894807daa25d01287ffb944b0bed591282c34e99db2258f779b6c411aac224f112f3714df39a22585b188fa3844b09dd0b438361c16760abb06e385a9db301ac258b1b87fbdc0498c2584738595c101e088f068287ffc3eeeda050b5b8284c1b4a89a1048187a0c3c1e0bed24f4620962c6ee024f812d219d604b16f560b47409612ae1e4f5be278096113e8024d012c5bd43d06c168c012c22543ffe0d055be287e3c3ff28fc565e285fbb1f8b09936ae287ffb6f8b1fff5de285bd582d20903243387a0ce30a1eb6dde2c22543ffe8bc50ffc8313d978b0a137ae262f161426f3c5fae28313db40a167706d2bf714120624cf4bbc7f716df3acdc51267bcba4c1ee0b0d5270737178f0a327939fb7d71616aa8144dae2c5bd5f7d1d5c5e380955ec18d60a6b0559836cc13b60b1b04ad82b742dba) (ReplayFast.packedGroup 6 0xa169799a831b538d1e60d844aa6835541afdf5068285ddc2e4ae364cd06c7ffc1426800cd506c22541426920d0f8482c95a81aa5a4c906e88355aeaadf4d106f8d953669c20df4fa8284da01af0156c06b50343e3e16770b8b833bc2c1e0a377206750363ffe174d5cf2790363ffedc950ba685fbcca920b554d9a760363dba163d06cb822dc16ee0c9f6bc083415ff01d00d8fff828641b4a9ff506cba0037c6cad781064f87a0c57599ff5840083525cfea0a810b4082f242f92e3654d9aa85a3cfebf5f55eba835243ffe9df50b1cbf7d527ea1ed705b78332413920cef12ef85d34cbd593f58fffa6cd42fde174d557ab6b93fbeb1fff0b0785d3504a99df5a638add255beb0d05062787e3df969f5f586a48264c3ffe1fed040e834dc161e0a1f71b287c7c2e9af0c9066e7a7d6112a1fff0f74827a42bd21de90b4a826551dea0b0f050f8267c12ee0a1306d2b8d943e3e174d757aac3231debcaf505fb82dbc3bde1fb70fff8284c1b4ae3650682833bc171e174d757aea89555eb0c6d550c72bd63dba1fff727a831b5e9ea163d0f1e8365c116e0b7719c08242c1b6609b305f68327c2e9a8cf5a90d8aeb3e9eb1eed0fffb67942e9a3ecef27af3dd4142698f5055b8259d23c2dd7552ba663d61b4ab0f550b4a95d41206bd7566ba6c3d610020d490fffbbdd41502168104f082f85c6ca17170ba6b54d3deeba5755eba8977b9eeb1edd04c9858f43c7a0d97045b820f410a60b7719c08782c12161eb306d98316c13661fff050983695c6ca0c9f0ba68aeb44bbe367b1411ab384175dbd7586d2b8d93baeb0d490bcb831dccecdad75d6cab8d939aeb25df72ba931c43ffefd650ba699523caeb6ee704b3695d610021fff64ba87a042f2efd6506d285d35c6ca0a36e4bac20041a921edd0fff820a42c161e0b048582acc3d660db3042585d2c2cb60b730b6582a6d74ea093d06808220418ee0d057eb2836946202174d4d326e9d63ffe8a7556ca931c5faca174d52d2629d610021edd0b1ca89d43c320919045c689d63ffefd650ba6a31d43dba09050b0285b3c2c5ecc75fe9cb6c6318eb0b5544227d1d61802089504ee82b5413aa0dd505ea85f54122e1fd7060785dbc3c3e0b1f783a877a590a1f0758fff877e5834afe3506a682d34183ec851044aa7ed4164a9a90cfdac284c1a0a084f7dda8240c739209ed3fe9bced4154a0aaf0637a2514ab65fbb5857682735e76a0aaf048282b3da1aa160505177ced61b260b6346da82dec2ef608fb059d87cec3d760d47066385e9c2e5af9e10b4e87d4b1b6b0b6342da87a743f2283650bc685d1c19760a46c2dac2d241b266d39055482cec14ba0ad106a3829342e5a1e4704a385a743e760cbb06d382b1d0bc1feb586d2a79537d6b16190bb38239c18ae16570ffb8283c111e0d050fbb82d55656a0a130fffa26841206aab505a68343c13da725ad55ae3095b92a0c6d672085adb656b1fff0f07b5fa43d0689a0d15aff8d50e6a65497e5ac7ffc2e9aed955e72831b4907653d9044a82865416a7a7706829bb9c4a06ace10481829ec131e718f059d83594140e1f070fca87c1417ca42f506c785f95c3e1a0b5844a82a54f4ee0b4906829bb9d59c225035db2830241206098f053d830a4e31ed101059da38641b1d87358fff82bbd7daa174d4c7266cd6112a1fff0b1c87fe411dae334f99af6b943e2e1717051bab093c66b080106a487ffdca6a1ee104f082f84182e09170b4b85c5c2e9a91e55a9ac2865aa6bace14a9af65143bcde5358400835243ffefe354f1a858c412621e6704eb82cdc3e9216c9051b8977c2e9a91e5050ca04d58dc21e36c09ac2c359b49fe358fff87fbc2e9ab9a4cf1ac22543ffed1d547c082c943e2e089f05778284db92a0dd106a682d342e3e7c1905a4822543ffed03504818e72419060a23044d82a6c2d361e9b0559836cc17661fb30ff985f2c1156175b041d8242c17b60bcb0bd98f41559023b0d4a40831542c0a85810b178229de2720b3b06b282dedb40297d50b57740d7c06ac32154d0780d61692b1d50b5782d8d87aaa7d56020899d4761a8581062a8229c16760b7b6d00a5f5615521e9d2c3969f561692a3d50537b8f5411aa0c55356a8204c192608a7059d834edb4020aa90f4e9c9cbc7ab08132dd968f573eb2a9a0e1eac27743ffe0823066a825544fd2ad7905bd87dec11f60b3b065d87aec1a0e0927045387e9c3c0e17a7064985ff42c86097d053e9eca4aa060be304426c757a1aaa9a0e8eac7ffd7daaaed504cb8227c2e9a1e8365806fb563ffe0aef0ba6b5fa51b29aed58fff837450eaaa6d50ba69f86db5ca1ef5426069b563e2e1677050c8284c112a98d57a6a8240c7392355f044d82a6c2d3616af0559836cc17661e2506b282a65c17217cb04558242c17b60bcb0b82b2613e9ab16050b17b6e85ac320a6f6c6a822541acaf021769c87e53b1ab83a10b57663572ef209030b02858bdb742d6196530b4356112a1fff06b2a5b053e320a154d9c87d0d83b2165b0f2d8256c15661eb306d9832cc129609cb0fa587f2c1496f898c3aac22543ffe7c190ba69f86db5ca1ef51b3da92954b4291e50659826cc2f661e25051282acc1b661fb33f018596c17b61e9b73f4b55543c5e0c050f6775556199aa554caaac7ffc2e9ad0e4d2aac7d54120aaa1904db7e556112a1fff05188599c14ae0dd7041b8255c2c6e1ff90ba69f86d31cadae50f7aa1305494a4dc30f12a96833cab0b490fff85bd578aa0d4d05a6a19542e520937632aad8e34cab1e7524e971957c8322e80c32ac2d241b268145060e828743c3a0d5305a985a7c120a160534638360c3f0690990ffaaa26304ab0b6705fbbc71378ab0b4906c987ffc3bf208d57dcaa05142fda0c1d0b0e878742d2e0b370b87827bc2c3e092906948354c3c9edc955852835dc1ba24abf04818e724190609050b028226c15360dcf069782acc1b6609ab0bb58596c10760d6b43ca85a7c1186090d74728248b0f2b0b0d2ae47ee56169209dd06c9828c42e52))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd5cd0fcbad7363bd2a5cceae6c22554b9a1de950e6697361426f9cce2e6c295c2e1ee14cfce6ea7342c6e0d05057682d553ca9a9cde0e6ac735ae1a161f68e66c736103ed1cdf0e6bfb341aede1cdff66a8737ae1a1e76e0e6c227dae1a171eff66c22541a0af5c50f2782c9415da9e550f52908e42c0a090506d7834bd5e820dcee366f6795a81aff4d696682a5c1a6e0a1f1d20825dc1a0a0b1b48728593ba59b080106a4a53342d0209e105f082f242cce169704b385c5d802a0d0505b68339dc6ca1ea54a9a653361426e74d7c6685f5c16de974cfc66c2255a19a1ed70fdb83414171e4767059282acc11563054e866e8334166ef015051b68337b92a167706bbbc053fe9b08010f6e836043c320919058c82d9c10ae0a5705fb82c3df9c9974dee4a831dbce9b0a310b338375c2e6edc950fcb6ed3618020b490f84bf934166217310b948599c14ae0dd70b9b877e43ffe0a196ca683534169a174d049b858dc1b4a0bed0424829ec12f60d7b059d82aec3d760dc704d38361c3d4e56beeca6ff59414260da568a68d35c2c72f3350636be553a29b0bed0682bfad3c29b1fff05a687d35ed1a090eff26c284c1b4a08950fff837441432c44d0bf685a5c166e170f04f78587c3bf253d90b1ca51342e9a089f05f685814feeefeb5069785a54172a24e90b058242c1a160ab306d982ecc1096174b0be5826cc1b960a9b05a58e725f132eb213a3165137faca9b3505f6bfad3889b1fff71b2b4134ca92174d0efc931c41a0a0ce705c78593dfacaaf0ce826c22543dba1fff0b1c87fe56d1a09e90af485a54132a0b9512efa9e34127a1e1705b78287d34ca174d7eb269e3610021edd7f46bce343c32091905b38215c17ee08b915e3893a3e71b080106a487ffd3b1a09e105f082f242e2e174d6264831b56a699d8d8fffbd6342e9a0cef7a7ab93d3eb1b0d4904c987ffdd4ca0865063287b5c3f260cef6264a555418daace10f97bad2415323869129087d84168616b91f0387d6c17462222ff46c2a5c1a6e0b0f0f8fbda34153e09054da48273bed1b0ccd6b866da36112a1fff754682a5c161e0a1f0f8fbd7d42e9a0a950f4ab5323d51b08950fffbf7d5791a0a250f12bf23534ca0caf043785d35fb42dae4fe46f34353669bc8d840083525991a168105e4a6cd3991bb48d067785fbd3669b48d8fff85d343d06dae50636a7c3559c20caf1281829ec16760a070f8387c14112ae519054c831542c0a42f50617821bc2fca17596880afe6411719f0dcd9a87b5ccbd5af0db2a4ac325fbeab7497d80bf2d3ae1b08950fffb0834104a0b95618682a5c1a6e0b0f050f8267c1426e3650f8f85d347482091b0559832ccc236b0c8e186c2255f21a0b6f0ef78284d9a1a1fb70592add239a1b08950fff82865c6cab7490677878942e9aeae5408687cbbf21b08950fffbf8341a3e0d050fc782c943c4a1725063b832bc14329a650ba6a3f15021b0c6d56707f8361002e60d05408365c14261fff71b285c5c2e9a) (ReplayFast.packedGroup 4 0x9d70bfb87dbc2bde0bef2ea785a0db929c6ad8fffafcb41a9a0b4d0f77a2ab57e5a080f0477b1953155b08d55f968203c11de2e5904f6b0893455b08955f9682e94182e09d70af7827a417d2169504ca82e5449d2160b0f058242c15661eb306d98212c2e96165b05b985b2c15360905046785814105e32ef0f6eafcb4182e17f70fb782fbc7392cc74df96c3004112a09dd5696858642e321f19044c85d9c11ce0c570b2b87fdc141e1f0f044782a3c3bf2beb50ef4893a412160db3054d87ffd3a5a174d0bae8783de8323daf068287ddc7392f2a0ce96d9d6d9cf26e38d696c30041692a62d0620829043dc21fe10408822a43cce1f67050b8345c3d2e0b970efc8284d7c5afd656e4a8359c14320da57f1682fb4159aa65506187f8b7366aa2b4df16c7ffc1a9a0b4d0ba68325c3e2ee21517408371c167617bb0faa830c34c5b1fff59168245c186e0c0f0bb78787c123e0b1f0efcae6943e9af474d916c7b741326d3cd0b1e878f42e4608a305298594c1b2e08b7065b8367c3bf20dd1044ab9f343dd215e90ef482654172a24e905bb8582c12160ab306d987bcc109617cb04d9820043ffe0a1306d2b8d94193e174d467a831b414da97cd04819a61559c2094f05d78d9ec7fda16b8cbe6c31b44bf9e7cd8fffbda343d3e0b4d3c9a8240dd79af3cd05bb7af361a0aff81064f82bb52701f3cd86d2877b52ef1d3cddda6877e4112a1fff636683534169a174d0fa6b17359b9ab5cd06bb73736112a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1de906d2821db775bbf2d75d6826942f1debaddf9687a94f87208af5f9685fdc3ede0bef048285814119eaf4104177f6b77e5a0ba5060b8275c2fee080f0fb7857bc17dea2ad439a837457e5ac6ad1977afcb53d5a087705f687ffd7e5a0ba5060b8585c13ae0bd70bfb8203c3ede08ef0af782fbd1c0209030b41a5a533d5b1fff5f9682e94182e) (ReplayFast.packedGroup 0 0x8950fffafcb5af5a1ff9197775eb6112abf2d7ed682095775a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scIncC 3 2 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 5 2 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scIncC 13 4 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 2 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 17 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b88 : f 88 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 128, 136, 145, 177, 193, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 177 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h177 : (2 ^ 177 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h128, h136, h145, h177, h193, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b68 b72 b88 b96 b103 b106 b107 b117 b121 b124

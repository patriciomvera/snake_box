import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 44531361898509)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 100615985488007)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 128104447402121))) (.fork (leaf 128104984289445) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333810761)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)) (.fork (leaf 113813212455051) (.fork (leaf 138430640403998419151503498) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (leaf 130306960629957) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 64327672045651) (leaf 64327135158341))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988)))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (leaf 140203773452495) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107185)) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136905641238745)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4309255) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4325719)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4538783)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4407731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37850546188) (.fork (leaf 38521847846) (leaf 38924746820))))) (.fork (.fork (.fork (leaf 39058980934) (leaf 39730249820)) (.fork (leaf 40267268206) (.fork (leaf 40401535092) (leaf 5046837)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (leaf 46981849669)) (.fork (leaf 47787254343) (.fork (leaf 5915337) (leaf 5997267)))) (.fork (.fork (leaf 6079197) (leaf 6161127)) (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6513241) (leaf 6595163))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2519b8c223446e323811eb8c576c5ae31ddb1ab8c2f6c4ae30bcb1cb8c7f2c52e30c2b18b8c772c42e31dab1f38c7d6c5ce31eab1b38c31ac4ce3176b1d38c27ac54e308091938c7bd444e32db11e38c793458e330711a38c206448e33eb11c38c350450e30c1118e04c1c61802207197d88fec677620d4097d8c30046f630c1113d8c570415113bb186008aec62d0233b1865488ec614223db18ae882a225b630c011ad8c5a344b6316cd1cd8c9ac453630d4118d8cfac443630b2d040c4fac618022eb184908dac62e420b549358c3004756317291558c3044538132b1860088ac61ac235c09e58c76ac596317ab1a58c2f2c49630c2b1c58c5bac5163082b19e04c2c6180220b184d88fcc6198a2f3185a18dcc62d22273190088ecc671c22b3194088ccc67e82233191888f4c64f222d31849e8d4c63d7625318add8e4c61796293186158c4c6195621318ed58f8c612362e3185cd8d8c610762631843d8e8c616f62a31857d8c8c62e56223184f58f0c614b62c3184bd8d0c675a224318b868e0c6111a283185ba8c0c62dea203185128ff463e4a2fd184048df462e4627d184f18ef4614322bd18ff48cf462ca223d18f288f74613022dd18fc08d7462f7225d18bb08e74643a229d1858a8c7463d2a165490e8c5a347da3166d1768c5b346da316031368c5cb412853ad186008ab46136232d1866288b462d1a3cd185a18b3462d2234d19328893463e1a38d185ba8a3462dea30d18404883462e463f5184c08bd463f023751844889d4616aa3b5192a88ad463bca33518b368f54246a30d7d059c4f54658a22d5184f18d546104a0a1892a8c331472a31fb514a8c7b9462a30d1510a8c28647ca315f91728c20946ca3160304f14994618023a5186628a9463e4a3251850c889463fd23c5184e08b1461802345184d8891462d2238519b888a146192a30518404881463f023f9184488be462ec23791868a82d524f231fed1dc8c22745723230119c8c30ec47230a3b1ec8c7f2c5b230c2b1ac8c2aac4b230d1b1cc8c31ec532316fb18c8c5eac43231f7b1f48c79745d2326911b48cea443e1926918aca8dc4275230c011548c26c465230cc51148c2d0c79230a251648c7c94692337111248c3254712308091448c5c8c612316511048c79447e2309e31788c5ee42c053711860089c462d223b118b2a8ac461aaa331186508224246230c011e88c26c45a23168d1a88c2d0c4a232be11c88c7dd4522316551888c355442230ca11f08c25b45c233a111b08cf044127926118b3087bba7423168d1508c7aec64230bcb1108c20ec48c13c118b488b04646023411861d890463f96381185558224250231f5b1808caa8411b520118aed8ff862fb62fe185e58df86145627e1841d8ef863b762ca095f0c26c467c320e111f0c32747bc3230116f0c20ec6bc30c3b12f0c28ec73c30bcb14f0c7f2c63c30c2b10f0c576c7dc30aab1770c5e6c6dc308db1370c5eac75c338e11570ca384101132e1866888b863f7a3ce18b588b386150634e18469893863d260b4a9c70ca884198928e186008c3863f0235609070c30047ec3093d17b0c7aec6ec30bcb13b0c32ac76c30b9b15b0c7d6c66c3083b11b0cd2847ac31f8116b0cc9846ac3168d12b0c5a4472c3089114b0c2d5462c3096d0ef24858616a63e618fec8b9862e2617b29b30cde8413c5266184dc8e9862e6a2a618b2285fd264c3168d1130c5a4478c308911630c2d5468c31ee51230c29742d9938618ba287a9250c3168d1830c355440c316551fd0c7c445f43166d0ef24de862d1a27a1852e8ee862b2a2ba18b668ce862cda165491d0c576c7b431ebb16d0c7c346b43093d12d0c565473431fed14d0c8c0463430c3b10d0c7f2c7d43179b1750c236c6d430d551350c595475431f110ef24aa86179632a18fe588a863d763ca1861d8b2864602093c9a50c26c449430cc51c50c76ac5143083b1850c2024414323011f90c59245e431ef51b90c24f44e431f0d1d90c76ec56430a2b0bed4cc862ec217e89190c576c3e193d21931082d0a5a431e5d0b914d486744216549290c2d0c72430bab1490c7eac62431fcb1090c78ac7c4308db1710c33ec6c4316551310c797474431ff50b914a8862c9232218f7a87c3244430c011e10c26c4584316411a10c2784484315e11c10c5e04504323011810c30ec40431fcb1fe0c5e6c5f8308db1be0c779412a927c184588ef061a260d5295e0c2f8c178533c1860088f063fd23dc1850c8b706138235c184b0835024b831ff9063a4e7061a26087294e0c206463831ec105444870618023ec18b468bb062d2236c18fa489b0611923ac186c08ab06108232c18bb08206245830c011e60c5a3459831fe91a60c28644983172d1c60c2704518316cd1860c3504418315e506b64fd0618022f4184d88dd0613c227418af083552768309b115a0c7ffc66830c4711a0c299c10113d4184d88b506159e35418b23895063cce08089ca0cf90452831e3718a0c585c42833441049b4f9062d1a2e41864e8d906123a26418ecb8e9063e5e16cc9520c200464830bff1120c335c7883166f05404b1062bba0aae9a20c5a3448831e1d1c20c5fb42d99284186628c10617fe20418fff8fe0616b22f818bac8de062f6e2781861b8ee0615322b818f8c8ce0613921f9c91c0c20ec7b030a3b16c0c2f2c6b030c2b12c0c576c730317ab14c0c7dec7c0131818400886063d623e818bff8ba0612ae368184e789a06175e3a818bcf8c202550309351940c2cd4450309630bfa4f20610022c818f588d2063ffe248185cb8e2063e9e288184578c2061ae2208185408fc062da62f01844987c4a6e030a8d1380c7f9476030c651580c5cd466030afd0b2648c062d1a3d018ff68f0025a031ebb1a80c76ec4a030bcb1c80c28ac52031dab1880c2dec420317db1f00c26c45c030b431b00c22344c030c8d1d00c5bd454031ef51900c5c8c44030c0d04044f006123a16cc9600c200468031eb11200c244c70030cd31400c2a046003164f1000c7abc1ae1) (ReplayFast.packedGroup 6 0x1dab113cc5eac78f30bcb163cc30ac68f316eb123cc576c70f3082b143cc7c3460f31f251278481e618023fb986628bee62c9237b99c7089ee62bb63bb98eed8aee617b633b9937888ee617963db98fe58b6e6185635b985fc896e63c4a39b98ee58a6e63d5631b98635886e62ed63eb984f58bae658e236b9860089ae67362168c9d5cc331455730b6d195ccc3a445731f351e5ccba6459730c091a5cc592449731ef51c5cce384517315db185cc776c41730bdb1f9cc7f6c5e730bcb1b9cc7f2c4e730c2b1d9cc78ac56731dcb199cc32ac46731feb1e9cc246c5a73089b1a9cc20ec4a73087b1c9cc2dec52730afb189cc31ac42730cbb1f1cc27ac5c73099b1b1ccf9644c732ae91d1cc300454730cc5191cc5a3444730b431e1cc2ffc587316cd1a1cc22b448730a1d1c1cc5eb450731fad181cc307440730bef1feccbc245fb30b551becc59544fb31e3f1decc311457b31fc519ecc244447b321591eecc35045bb317c11aeccfac44bb31f211cecc5fa453b3388918ecc596443b30a631f6cc5f0c5db317451b6cc7e3c4db317791d6cc598455b32759196cc2a2445b309511e6cc237459b30d191a6cca36449b30d131c6cc354c2d6128d985ff8c3662e6620d98b598fd662f162f598f0c8dd663dba085893acc7ac476b30bff15acc778466b30a1111acc26447ab308f716acc294c6ab33de912acc344c72b30ab114acc334c62b317d106b848566182233289f2cc33145cb3168d1b2cc2d0c4cb30bff1d2cc5a4454b31e79192cc57e444b31ff91e2cc209458b31e251a2ccfa6448b309e31c2cc5c8c50b32ae9182cc5b3440b30a1d1fccc7eb45f330bef1bccc2d544f3316551dccc59845733091119ccc224447330bff1eccc5f045b3316591accc76544b331f5d1cccc2a24533308f718ccc254443333de90b584fa667192168c974cc26c46d330cc5134cc5a3475330b43154cc202465331dab114cc2eac793317ab164cc7eac69330bcb124cc7f2c71330c2b144cc78ac613316eb104cc2b6c7e3315db178cc2aac6e330c7b138cc5bec76330a3b158cc33ec66333e19118cc57e47a331ff9168cc7c946a330825128cc7c34723316f5148cc5c8c623338c904f1484662cc20bee9f0cc5a345c333c191b0ccc8644c3316cd1d0cc5c7454330b1d063a4c8662d1a22198b488a8a27833168d160ccfac4683317e9120cc78b4703316cd140cc287460330c1d063a480661a863fe984898bfa63e2637e9868989fa611263be98f258afa6119633e9854188fa62b7a0bc29ef4c354c5bd317531af4c344c4bd308931cf4c244c53d31e5318f4ca90443d317e104c84fba63da20b389774c56cc6dd308731374c7d642d713ae9851882ac255d30a2d0b464cba6136222e98fad8f3a611b62ce985e58d3a63f9624e98aed8e3a6175628e99c708202261d30c011074c26c47ed30cc517b4c5a346ed30b4313b4c2ffc76d3222915b4c5a0466d3352911b4cc6a47ad3080916b4c76ac6ad30bab12b4c5eac72d31fab14b4c2f2c62d31fcb10b4c30ac7cd31e2b1734c5bac6cd30a1b1334c576c74d316fb1534c28ec64d30cfb1134c5c3478d3088d1634c5bd468d30a251234c349470d317231434c278c60d3177d1034c5eb47f5316cd17d4c5c746f531e2d13d4c2c747753162d15d4c2fbc675317e911d4c78fc7b53166116d4c5ed46b531ec112d4c7be473531f3914d4ccb84121d31a98662886a62d1a3ea98b248baa63dea36a99c7089aa618223aa991c08aaa62bb632a98eed88aa617b63ca98fed8b2a6179634a98fe5892a6185638a98f158a2a616f630a9857d882a618d63f2984f58bca613363729999489ca63f8a3b2997848aca62f5a20c89994c300446532fb11e94c2a245a531ec10bf44d4a6198a25298b468e4a62d2229298f928c4a6111a212991c08f8a62bb62e2985e58d8a61956262985168e8a62d9a2a298fd68c8a611220b549114c3004785309b11614c331468530bff1214ccc24705308091414c592460531ef51014ce3847f93238117e4c576c6f931ddb13e4c2f6c77931fdb15e4c2f2c67931fcb11e4c30ac7b931e2b16e4c772c6b931feb12e4c246c7393089b14e4c2dec63930afb10e4c31ac7d9309eb1764c266c6d930d411364cfac4759336491564c79e4659315f91164c2fe479931ff91664c7e3c6993090f1264ca3243c7d38c98bd68580a5193168d1864cfd2441930a2d0b664fd26151a2f4985ff8dd26115a2749850e8ed2617de2b498b308cd262f6a234985188f5263dfa2d4985588d5261aa6254984698e5261a2629498f498c5261a16214985a58f9262c9a2e498bde82a0a6c930c011324c331474930a8d1524c5a3464930bff1124c5fa478931e2d1624c5b34689308ad1224c2874709317ad1424c7eb460930c1d1024c2fbc7f130b5517c4c59546f131e3f13c4c7c847713166115c4c5ed467131ef911c4cbc247b130c4516c4c7f146b13388912c4c5d1473131f8f14c4c28c463131efd10c4c2ac47d130d531744c234c6d130d131344c7a4c751315b31544c21cc65130d0b1144c2d2c791316b91644c593469130a831244c5ef43eb1388984628a22618f23089866c8822614723f098eca82a225e130cc51b84c2d0c4e131ea51d84c278c56131f850b914cc261802230986628f4262d1a2d0985a18d4263b56250985d58e4262f5629098fd58c426179621098fe58f82618562e098f158d8262dd626098aed8e8262df62a0984158c82614762209867d8f0262e1a2c0984468d0261a8224098b7a8e026144a28098f928c0267d6220098b918ffc62fd22ff184f18dfc63c5a27f18bd685b3277e30c0115f8c26c467e320f111f8c9bc47be338e116f8c20246be31dab12f8c2eac73e317ab14f8c2f2c63e31fcb10f8c30ac7de316eb1778c236c6de3082b127849bc618023af18aed8abc617b632f185e588bc618563cf18ee58b3c63eb634f184f5893c6143238f18ff48a3c67d6230f184e08350241e30c011fb8c26c45ee30cc51bb8c5a344ee30bf91db8c7c9456e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36b585e589ad616563ab58b758aad62bb632b58f5d88ad62c323cb584468b2d6127a34b58ad0892d63e6a38b58f638a2d613ce30b5866b882d6105e3f358b378bcd63cbe3735931a89cd62ec23b358f7c8acd63f6a1e3e999ac7ac4466b1e531e9ac5b4c5c692d358ff0835c26a6b1eb1129ac354c726b1753149ac344c626b0893109ac334c7c6b1e53171ac35c46c6b1fe104c8498d617fe3a358bff8a8d63ffe32358b48888d62ec23c358bf28b0d61a2a343585aa890d6122238358b2c8a0d64faa30358ba9880d611263fd58f298bf5613e637d58baa856424fab08011deac7ac457ab16b119eac2ac447ab17511eeac23445bab0c3118404d756180225d58fad8e75611b629d585e58c7563f9621d58b758fb562f962ed58b0c8db5616420d40936ac278c2e453ad5841882ac255ab17b30fec4cb562d1a22d58f36835a279ab09b1166ac331469ab168d126ac2d0c71ab0bff146ac909461ab0805106ac24147eab0b0517aac5a1c6eab16a713aac269c76ab0c9715aac253c66ab17cf11aac30bc7aab1e2f16aac7dc46aab0c2312aac804472ab281114aaccd9462ab289510aac79e47cab15f9172ac2fe46cab1ff9132ac7c9474ab088f152ac57dc64ab0b2f112ac223478ab0cd1162ac7ef468ab0bb5122acb25470ab2a95142acce5460ab093d102ac96547f2b1ebb17cac8c146f2b0bcb13cac32ac772b083b15cace41448c13395864e88e5646023d95841d8b65617963595856d831d24b2b093d1ccac7aec532b15bb18cac2f2c432b0c2b1f4ac772c5d2b09eb1b4ac5b6c4d2b08191d4accac418e92a9585648ca563fb222958f828f2561aba1fb6964ac5ecc692b1713124ac2d4c712b0a3104584a256642a3095968a882567bca3f1586008bc56127a37158f5d89c562b763b1585e58ac56185633158ee588c5613d63d159478828625a2b0c011a8ac5a344a2b23051c8ac27a4522b093d188ac7aec422b0bcb1f0ac772c5c2b0cab1b0ac20ec4c2b0d411d0ace414542b17290b664c8561802221591f28f056460a2c159ff28d056127a24158f5d8e056179628158ee58c0561a822015852e8fb927fcb0c0117f2c24746fcb230113f2cf39477cb1e3b15f2c350467cb1e2b0b1548f9673ca3de591808b796187635e58fe589796155626909cf2c24f453cb1fe918f2c56ec43cb0c2b04f54fb962d1a2ee59e728db96127a26e58f5d8eb9617962ae586558cb96107622e59c8285b3279cb089d1672c8c0469cb1de91272c20ec71cb0bcb1472c24ac61cb16ab1072c286c7ecb0bbb17b2c35f46ecb0b9513b2c5e5476cb0d3915b2c274417813365866288d963e1a3d658b868b5963e4a35658f9a89596464a396585b68a596193a3165844e88596123a3e6591808b9962e9e366585978999610763a658b308a9963df2326585e5889962d563c6585b58b1961436346585dd891961aba38658fdb8a196454a20649832c33943c41206585468fe961afa2fa5869c8de962bee27a58f828ee963f7a2ba586688ce962d6223a586a98f69616a62da584698d6961a2625a58b898e6963d2629a58ad98c6961a1621a58bd98fa9616962ea585ec8da963fb226a585418ea9611b22aa58fe48ca962dfa164c9152c2b24794b3f251652c8294195134a58518892963dfa38a585588a2961aa630a586898bba2414b0d7d1f744fc961a522f258afb8dc963e0a27258fde8ec9619a22b2590b085ac2664b2e6105a948c9618023d258b468b496127a35258f5d894962b76392585e58a496185631258ee58849619563e25841d8b89613d63625852e898962d9a3a2596128a8961a8232259c828889614323c2584e087fa2584b1e691a12cfac41431242586008e096198a28258b468c09617fe202598588ff16147e2fc58f638df16138e27c584f38ef162bce2bc5866b8cf16105e23c58b378f7163cbe2dc584af8d71617be25c599748e716680a29c591828c716770a21c59c228fb166c8a2ec586a08db16428a26c59c828eb162d9a2ac58b948cb16518a22c58afc8f3163e4a2cc58f868d3162bb624c585e58e31611d60d689462c26c4618b2ae91062cf5147e8b080917a2ce3846e8b15db13a2c2f6c768b0bcb15a2c30ac668b0b9b11a2c27ac62893d458ed58b5161756354585e5895163f9639458b758a5162f363145938285862428b09b11f22c32ac5c8b2ce905554d916136226458ee58e916408a082a9522c2f2c648b0b7b12224891616863c458fd58b1163c563445867d8911616ba17229c22c26c4508b083b1822c28ec408b0bcb1fc2c30ac5f0b15db1bc2c5eac51d1278584968250a770b0c0115c2c26c4670b168d11c2c2d0c7b0b1ef516c2c5bd46b0b080912c2c76ac730b0bab14c2c5eac630b1fab10c2c2f2c7d0b1fcb1742c30ac6d0b1e2b1342c24ac750b16ab1542c5bac650b0aab1142c5e6c790b16fb1642c20ac690b0a3b1242c33ec710b39051442c3504610b17231042c5b347e0b17291782cac146e0b25051382c358466093b0585c987882560b171d1982c5a446a09230586008f4163d422d05845082d526a0b1de5191449416420a16189c82c5a34520b16911882c25b46451210586628f8162d1a2e0585fc8d816104a26058b748e81613a22a0584f18c8163cda22058b668f01616ca2c058bca82f02680b0c011202c26c4700b0b431402ceae4600b3bf11002cb9e47ff31ef517fcc5bd46ff3080913fcc76ac77f30bab15fcc5eac67f31fab11fcc2f2c7bf31fcb16fcc30ac6bf31e2b12fcc5bac73f3085b14fcc2b6c63f308bb10fcc31ec7df316fb177cc20ac6df30cfb137cc5c8c75f32b79157cc350465f320f9117ccd3e479f30819167cc78a411b934f98600893e6198a38f986b08a3e6138230f992e087fa241f30cc51fbcc5ca45ef31fe91bbcc20644ef31ff91dbcc358418e92b7986628cde67d622379850c8f5e62bf22d798ffc8d5e6104a257984f18e5e62c0629798af28c5e618ea21798b2a8f9e63d2a1714973cc30046cf309b1133cc331474f32079153cc202464f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x313d8ee5884f610563e3d8b158b8f61796363d8615898f63c563a3d85968a8f63d76323d8fbd888f63c763c3d8b668b0f6127a343d84ee85c8a487b08011c1ec7ac4507b1791181ec7e44407b0c511feec2cd45fbb0815041a4df76180227dd86628ef762d1a2bdd84648cf762c2e23dd8bac87fa27bbb0a6906a04b776198a35dd8b0b897762eb221c09ceec331453bb0b4318eec76ac43bb1fab1f6ec2f2c5dbb1e2b1b6ec576c4dbb0cfb1d6ec7c3455bb0c130b914cb76100222dd8f588f37678ba2cdd85408d37619ca24dd85888e37661ba28dd8ad88bd7261bb0a8d106ecd0747ebb205d150e4bd761002375d9e2e89d7615023b5d86728ad762c62335d868888d763c423d5d85c98b5762f26355d8fc98957610a6395d86898a5762e26315d84498857615263e5d85298b9763ee6365d8585899766f3a3a5d86058a9762b22325d850a8897617ea37009e2ec350c58bb09131a2ec7c4c48bb3bad1c2ec344c50bb0893182ec23f44e39205d84498fe7619e62f9d8b858beb26f3b1eb113cec350c773b1fff15cec314c673b1e5311cec79cc7b3b08cb16cec56446b3b099112cec2f0c733b081114cec2f8c633b15bd10cec5a147d3b1e83174ec5f146d3b1e4b134ec352c753b0989154ec344c653b0a93114ec5fcc793b0d0b164ec2bcc693b3701050a492761362389d8b758a27613d6309d85e58827618563f1d8ed58bc7617b628e89b8ec272415d1271d8f258ec7611962b1d85e18cc7617c6296c918ec26e47a3b1eb9168ec7b146a3b1f59128ec7ef41905391d86a18a47610e6311d8639884761a263e1d8b898b8763c96361d8fa5898762d063a1d8ef18af02543b0b11190ec2ffc443b1f331e0ec26cc583b084b12564d0763d62241d85468e0761a86281d85ff8c0763ffe201d8f468ffb611ca2fed857e8dfb679da27ed84498efb63ca62bed8b698cfb63e6623ed84d98f7b617162ded84658d7b63d9625ed999a8e7b6132229ed86b88c7b63c3221ed842e8fbb612122eed8f048dbb63f3226ed85cc8ebb62dba2aed8f628cbb6178622ed8ade8568a79db0d431676c5ffc69db0cf31276c202c71db0a8b1476c252c61db0a151076c76b47edb168317b6c2a0c6edb16dd13b6c2f8c76db1dd51d964adb61002336d854688db63e263d6d84998b5b62e16356d8540895b615d2396d85e48593252db15bd0f414c5b63ec6172290b6c246c14f13e6d8fe58b9b63cd60c489b36c59344cdb08930b854e9b610022a6d8f898c9b61466226d86798f1b62e162c6d98368d1b618d2246d85408e1b611ca286d85328285260db0a8d1036c33947f5b086917d6c28546f5b0c650b2649eb6177a164c9dd6c244c575b201919d6c344c475b1de31ed6c792c2d052dad8601829e26b5b39c10b19496b6168639ad8b758a6b613d631ad85e5886b618563ead85bd8bab617b636ad965685c8a4d5b16eb1d56c27ac555b0bcb1956c30ac455b3f2d1e56c2f6c595b16f50f864d2b63dda0ce89256cccd4715b1e191456c2e64615b1f991056c35143db93f2d85a18bcb616f6372d857d89b524e5b0bcb0aed4ecb63c6a2b2d85e18ccb62fea232d8fa58f4b62e26090a9696c30046a5b15a11296c3584725b1ec11496c90b4625b0cc51096c2d0c7c5b20111716c24f46c5b1f0d1316c7aec745b16f51516c2f2c645b083b1116c2dec785b0afb1616c5c8c685b1f451b30490b6198a382d8b468a0b61686302d85ff880b63d8e3fcd866b8bf36105e37cd8b3789f363cbe3bcd85ef8af3617de33cd982688f363e1a3dcd8aed8b7363bb635cd8fed89736179639cd8fe58a7363c5631cd84758873610763ecd85bd8bb3615f636cd8b0d89b363e363acd84cd8ab36769a32cd8b6688b3616ba3ccd84968b3362eba34cd8b91893363e8a38cd8eda8a3363d4a30cd84f188336429a3f4d84228bd3616f2374d8b9c89d363b721f8e9da6c26c4569b0cc519a6c5a34469b0b431ea6c25b45a9b1e6d1aa6c2d544a9b1f891ca6c7a94529b09e318a6c218c2e45214d86628f9362d1a2e4d85a18d9367fea264d8b668e93616ba2a4d84968c9362eba224d8b918f1363e8a2c4d84f18d13665aa244d8f528e1363b72284d8b9c82112609b16f51026c76d47f1b2b7510464be361002378d8f5889e36151a3b8d86a18ae366a6a338d999a88e3615623d8d8b588b6361126358d8510896362ea2398d86798a6362e16318d84a5886361ae23e8d8b268ba363da6368d8bb689a363d263a8d850a8aa361996328d85ea88a3615063c8d8f418b2363efa2bc09a46c2004491b0a811c46c244c511b0d131846c354c4fa9208d84008fc364faa2f0d86a98dc361a26270d84898ec3617262b0d85408cc361622230d86728f6d27a1b0bcb1686c2dec2e45350d840089436151a390d86a18a4362ffe310d93ea8843614623e0d86a98b8361a26360d84898983610e63a0d8bf98a8363c16320d86858883615023c0d8b268b03619ca340d8efe890362e6a380d84dc8a03616c617f49806c2234401b2db50f214ffd610022ff58f588dfd62d1a27f585ff8efd612da2bf58b348cfd616aa23f58fc78f7d62cb22df584888d7d6148a25f59f7a8e7d6156229f58b588c7d6106221f58ba88c2027deb0d53177acd4d46deb0d13137ac5ccc75eb16b3157ac7864173132f5866288bd62d1a3cf585a18b3d62d9a34f5861d893d6147638f58fe58a3d6185630f58675883d62df63f758fbd8bdd62e4637758fa289dd613c63b758ffe835a256eb0cc519bac5a3446eb0b431ebac2ffc5aeb1dc51abac7be44aeb0b791cbac78fc52eb1f8f18bac59a442eb0b451f3acd1d45ceb16cd1b3ac30ec4ceb0a3b1d3ac7f2c54eb0c2b193ac5bec44eb1f7b1e3ac5c8c58eb1ffd04f14d1d61002247585ff8e1d62b2a28758bae8c1d62caa207586aa8fed611ee2fb58fb28ded6122227b5999a8eed611262bb58f898ced63f2623b585408f6d618621e2096dac2f6c6b6b0c2b04bd496d6180239b585ff8a6d62d2231b59aea886d6460a3eb586a08bad63b96) (ReplayFast.packedGroup 6 0x24d384bd8790a71a70bbb1469c59ec5bc530d386158834e14563f538edd8f54a5ea7168d1ba9c2eec4ea717bb1da9c2f2c56a71fcb19a9c20ec46a71e7b15094f54e127a2d53852e8d84a6aa7088d12a9c323472a7080d14a9c7fd462a716f510a9ccb8c2e453e538baa8b94e2e2215909b29c2ffc4ca717ff1d29c7ffc54a70a531929c7bcc44a717550ec84f14e18562c538bd58d14e17b629809229c776c70a70bdb1429c7f2c60a70c2b1029c32ec7f27097b17c9cca4c12853793840089e4e151a3b9384768ae4e2dda33938f3088e4e2c9a3d9386858b64e1116359386898964e3d26399385298a64e2c66319384598864e2d263e938fb48ba4e3d523693854089a4e2fc23a9384c88aa4e13321f189949c5a344527092d066e4f24e13622c9386628d24e1686249385ac8e24e7c26289386158c24e12f6209384a18fc4e62262f138f5d8dc4e3b76271391098ec4e17962b1385158cc4e170a23138bd18f44e3b562d1385bd8d44e2fb6251384048e44e2e4629138606822326227093d1089c59746c253e1385ed8b84e50460c8c9b09c5a344c270a3b1d09c25ec542716cd1909c21b43c85221386628f04e16862c138f5d8d04e2b7624138edd8e04e1796281386158c04e1456201385bd8ff8e12f62fe38f4d8df8e2fb627e384a18ef8e3d4a2be384468cf8e191a23e38f718f78e1746172296f1c2df4128535e385ff8978e138e39e386ae8241a53c70d65058a4c78e2d1a21e385a18fb8e197a2ee384a1834fa6dc7168d1371c767416853ae385e5859ea55c71711062c4cb8e136222e385bd8f38e19f62ce385e58d38e3c5624e38aed8e38e3f5636229471c7bd4101130e385d082a0241c708491fb1c7b8c5ec73b411bb1c27d42e45276384d88ed8e16862b6386318cd8e191223638b918f58e181a3b4096b1c350c6ac70b4312b1c2e7472c7386314b1c24f462c71ebb10b1c76ec7cc70bcb1731c28ac6cc70b7b1331c5f6c74c70c8d1531c23d464c71fa31131c5c8c78c70a631631c2f0c68c71dbd1231c32142b4538638f588a18e15ba306395d18818e110a3fa385628be8e3e0a37a386b889e8e3c323ba38b88821625747168d19d1c350c47470b431ed1c7ffc5b4717c51ad1cf28c4b4716771cd1c25745347165d18d1c351443470bc31f51c76f45d4715a31b51c23d44d470c8d1d51c576c55470bcb1951c20ec6e0522a3851d85b3279471eb11651c5b24444534a38b468928e2d2e38a38fe78a28e125e30a397de8828e15363f238b4d8bc8e3d36372384cd89c8e17963b2386158ac8e145633238f1588c8e10763d23852d8b48e3b7635238fed8948e127a392386468a48e14ba312385ca8848e2d9a3e23863682c525c47094506b84d88e101226238f7a8323274470b7b1511c2f2c3d7532238be28888e2d323c2384a28b4d258471f371a11c7bb43ddd24238f1b8e08e3dda1f2e9411c2f6c6047088d1011c2d0c7f8715bb17e1c7dec558537c38571824f24f870b431de1c772c5787082b19e1c2f2c47870c2b1ee1c576c5b871ebb1ae1c7dec4d8525c385a18e70e2dd629c384f58c70e179621c386158fb0e16f62ec385ed8db0e2b7626c384468eb0e191a2ac39161824f265870c2b12fe48b0e3f462cc29e61c30ac14b52cc3857185c8a698716751261c7b3c71873ffd1461cf80c143130c384008830e151a3f4385e68bd0e2f9237438b2689d0e15023b438f568ad0e195a3343858883162468717a905404f50e151a2d438fb68d50e15da164c92a1c200472871eb114a1c350c62871fff10a1c342c7c87170b1721c344c6c8708931321c35cc748715f31521c232c64872f031121c79d478870d751621c5cdc688717d51221c7f5470871eed1421c2bb460870ac10f324810e6cda08ca9fc1c344c1a152f8384398de0e1a260bb293c1c2a347707176d15c1c33b42c993383840088e0e3d623d8386a18b60e128a358385628960e1a8a3983999a8a60e1ae2318385e18860e16223e838acc8ba0e19ea36838ff089a0e15023a838f8c8aa0e19820b089941c7ac445070d431e41c5f1459070a851a41c5a1449070d711c41c2f0c510717111841c798c410709911f81c2c6410b12f039d0e8350a6e070b7b1381cd7f42e453b038f158ac0e3c7616cc9981c200446070a8d1e81c5db45a070ced1a81c5e844a070c611c81c593452070a811881c222c42071e930b494f80e4806168c9701c27ac6c071deb1301c30ac74071e2b1501c2f6c64071e5b16014880e10b63c038aed8b00e112a340385ca8323248072d011c01c8e045007093d1801c297440070a6d0b664fff62d1a2ffd8b758dff613d627fd99be8eff617962bfd86158cff6107623fd8add8f7f6127a2dfd852e8d7f613ba16cc92fec56ec127939fd849e8a7f63cba31fd8eee85c8a43fb15bb1f7ec31d45dfb0c2b0b6d4dbf62bba26fd8b918ebf62d9a2afd8fbd8cbf618560a3a917ec5d9479fb16110fca4b3f6180234fd8b46893f6168638fd8fa48a3f6119230fd8b4b883f611ae3f7d8aeb8bdf66fba377d9cf289df615c6337c9dbec5f8456fb171104c84cdf61686237d8b758f5f617962d7d85bd8b4826afb168d12bec2d0c72fb1dcb14bec20ac62fb162b10bec2f2c7cfb0c2b173ec78ac6cfb0a5d133ec797454793a7d85408a9f617c20d70993ecbcf41801227d9c3085c8a78fb0c01163ec5a3468fb1f49123ec789c70fb249d1bee4a1f61002307d8f58881f615c23fbd8b70826425f7b09b11bdec33144f7b0b431ddec2414577b0d050f524cef6136223bd8b468f6f616862dbd9c228d6f6101225bd8ed58e6f6175629bd8fd58c6f6179621bd8fe58faf63c562ebd8aed8daf62df626bd867d8eaf63e1a2abd8b7a8caf62e4622bd92308f2f6198a2cbd8ba28d2f6180624bd84ee8278a717b1711145ec2a04617b0ce5105ec58c43c413f3d859485b325e7b16191b9ec28644e7b0d291eee4ecf618022b3d919e8ccf61a520d40919ec2d0c7a7b1dcb169ece4f46a7b0bcb129ec7e8c4641393d8b468a4f61686)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c5b8f398b16e1196345b97818916e183e385b94cd8a16e2e46305b85318816e3bba3f9b8ffa8be6e1786379b844689e6e2d0a3b9b8aed8ae6e2f8a339b85e588e6e128a3d9b84ad8b66e3eb6359b999a8966e2d2a399b84888355253371eb118cdc2dec43370cfb1f4dc2f2c5d371e2b1b4dc576c4d371fab1d4dc223455371df5194dc203445373b411e4dc302459370d711a4dc2514493717111c4dc7f442b11289b84d88c26e2d1a209b85a18fc6e3ffe2f1b9f098dc6e127a271b86158ec6e3c362b1b851d8cc6e2d9a231b8b2e8f46e165a2d1b84968d46e2cee251b91f98e46e6016291b84498c46e3e66211b85598f86e13662e1b8f398d86e1196261b8f658e86e5e062a1b96b18c86e3fee221b860f8f06e3bba2c1b8b918d06e16f6241b867d8e06e1796281b8f158c06e2bb6201b8fd58ffae111a2feb86468dfae101a27eb9da08efae19122beb8f8487ce267d70c0111f5c33147bd7168d16f5c7ffc6bd7169112f5c5d6473d727c314f5cf84c63d725c310f5c30ac7dd7172b1775c28ec6dd7097b1375c5b3475d7165d1575c2cb465d7092d1175c59dc79d716191675c7fa469d709431275c796471d715a11475ccac461d70aa91075c2c847ed7089f17b5c33bc6ed7176113b5c5ed476d70b4115b5c8dac66d72783196e48dae10023d6b86858b5ae2e16356b8445895ae1a26396b84498a5ae3d26316b86a9885ae2d263e6b85588b9ae1502366b8fe0899ae17a233349d35c331454d71fff1935c992c44d70d371e35c5d6458d73e131a35c30ac48d71ef91c35c2de450d708f91835c25ec40d7089f1fd5c7a3c5f57250b0ffb4deae198a27ab8b468eeae3ffe2bab84568ceae3c9a23ab91e58f6ae3e462dab9a158d6ae12ba25ab8b3b8e6ae3cb229ab99558c6ae4c9621ab869b8faae2eb22eab9f098daae127a26ab86158eaae3df22aab9b098227a65570cc51155c7ffc79572ecb1655c7ffc6957272b1255c227c7157354b1455c59ec6157097b1055c2f2c7e570c2b1795c76ac6e570bdb17e549cae14c23b2b9d798acae3dda332b8bda88cae1a863d2b91b98b4ae72e6352b8449894ae3ca6392b84d98a4ae3ce6312b8465884ae5e063e2b85e18b8ae1a8a362b9941898ae2d063a2b8f258a8ae1a96322b8689888ae15263c2b86858b0ae1a662c0a9a15c7ffc48571ebb1c15c76ec50570bcb1815c28ac40571dab1fe5c5f6c5f97088d1be5c32344f9709f51de5ced045797080d060f4cf2e6b6a15ba91e5c2d0c7b971fff16e5c9b2c6b971ebb12e5c76ec73970bcb14e5c28ac63970b7b10e5c5f6c7d97334b0b914bb2e1a6e36cb8bac8e32a4d970b431d65ccb2c559728cb0b914cb2e16f622cb85e58f32e11762ccb86628d32e19ba24cb85ac8e32e7a96093c9465c331461971fff1065c27747e97093d17a5c2d646e970cdd13a5c32ec76971fcb15a5c776c6697088d11a5c7fd4183d3d4b8fff8b52e2bba0c1e9aa5c790c4a9709431ca5c5ff452970b4318a5c768c429717231f25c33745c970b7b1b25c2f2c1175264b8b468e92e16862a4b8fff8c92e2df2224b8fbc8f12e1af22c4b844f8d12e3fee244b8f478e12e7926284b90c58c12e3c9a204b84018fe2e3c862f8b8b3d8de2e3cf6278b84bd8ee2e17962b8b8fe58ce2e1856238b85bd8f62e19762d8b85ed8d62e191a258b94c58e62e3f46172294c5c2d0c631717c3066e4862e13623e8b86628ba2e2d1a368b85a189a2e4a163a8b8b3d8aa2e3cf6328b84bd88a2e17963c8b8fe58b22e1856348b8ed58922e1076388b85bd8a22e2c36308b85ed8822e7c263f0b8b668bc2e111a370b864689c2e124a3b0b84be8ac2e4c16330b8b9188c2e181a3d0b9da08b42e3e12350b859687ce24a17168d1c85c2d0c52171e431885c250c42171ffd1f05c79f45c17097d137e4d82e12fa16cc9305c7e8c16853a0b8b468a82e2cda320b85ca82c524417096d0b664f02e100616cc9605c2a3468170ae91205c33a4701709c91405c26a42c99300b84008802e3e263ff384998bfce2e1637f391b989fce7a863bf385748afce19d233f38f6489bca47e708011ef9c334c5be716d31af9ce5cc4be736731cf9c344c53e7089318f9c7db443e71ec91f79c58cc5de71f131b79c33a44de70ba905404ebce65e62af38449893ca65e709331179c5c2c79e723731679cf50c69e709a90674493ce3ca638f38b698a3ce13e630f39639883ce2e223f738f298bdce3ce6377384f989dce11963b73999a8adce5e06337384a28e2ca46e70a8d1eb9c24cc5ae7170b1ab9cf50c4ae7371d0b264e5ce151a29738b698c5ce6ce6217384498f9ce13922e738b85859326ce70cd31339c5b4c74e70d131539c224c64e716331139c5c2c78e73d4305744b1ce3d62347385ff891ce2ffe38738fff8a1ce1ae230738ff08894a40e70d791fd9c29145f6716a91bd9c33a44f6716331dd9c344c576715b319d9c21cc47671f59055c4f6ce3c362db38fdd8d6ce1afa0d3892d9c5c8c73671ddd042b4a6ce2d6631b38689858ca43670c8d1f59c9acc5d670b951b59c2f94162926b39aa982d0a75671ddd1559c5c8c65670b7b1159ccb8c79670bcb1659c2034696715db0446492ce19420c489c59c7ac451670bff1859c5ffc41671fff1f99c5f145e670a851b99cf94c1ae127338b448ccd276670d3f1599c7bb43fdd3333849e88cce12ba3d338b2e8b4ce3bba36fc9a99cb4d41531253384008e4ce3d62293386a18c4ce17fe21338fff8f8ce68662e3384c88d8ce2d3226338b888e8ce16222a338fce8c8ce3d46223386b88f0ce15022c33856882c22686708011219c7ac470671fe11419c5f84606738bd06b8480ce10023fd38f648bf4e2ed237d3854089f4e16223bd386728af4e417a2a1c99e9c200447a7086118714f74e2dc61ea496e9c7fd46ba71ddd12e9c8c4475a139d391c08a74e14ba21d298e9c20343fb921d38b468fb4e16862ed38b668db4e71a626d385e58eb4e3b562ad385bd8cb4e7c0222d38b918f34e17b62cd38bfe8d34e1856) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269797818805a752f0cc5154bc2d0c652f0c63114bc7e14792f0c8d164bced04692f15db124bc2f2c3b5538978b468a25e111a30978aed8825e17963f1784ad8bc5e3eb63717841d89c5e2d2a3b1790648ac5e2d1a331785d688c5e3f5a16549e8bc33145a2f1fff1a8bc2d644a2f0a3d1c8bc59dc522f300b188bc307c422f08931f0bc232c5c2f2f031b0bce9ec4c2f3a2b1d0bc805c542f088d190bc576c442f0bcb1e0bc32ac582f095b1a0bc7d6c482f16951c0bc3554502f3711180bc24444e65201786a18ff9e16862fe78ffa8df9e2e4627e78f918ef9e2d6a2be785e18cf9e11fa168291f3c5a347bcf1fff16f3c58746bcf0bed12f3c5b3473cf083b14f3c28ec63cf0bcb10f3c30ac7dcf15db1773c5eac6dcf1f7b1373cb31c684d3ae786628ab9e2d1a32e78fff88b9e2e4a3ce78f928b39e3c4a34e790738939e113e38e78b0e8a39e17da30e79db385b3241cf1fff1fb3c240c5ecf25671bb3c34dc4ecf23011db3c20ec56cf0a3b19b3c2f2c46cf0c2b1eb3c576c5acf17ab1ab3c7dec684d25678b468e59e3ffe296785b48c59e12b2216798138f99e3c9a2e6785d68d99e3f5a266792338e99e111a2a678aed8c99e1796226784ad8f19e3eb62c678b4a8d19e2caa0c1e9233c200470cf0d431433c2d0c60cf1fff1033c5a447f4f0c1f17d3c20346f4f1ff513d3c5ad4774f3f2715d3c7c8c674f1fa311d3c25747b4f0c8d16d3c59dc6b4f15db12d3cc02c734f0bcb14d3c224c634f0cab10d3c256c7d4f1f5b1753c794c6d4f08cb1353c5a54754f2f031553c2f0c654f09551153c23f4794f08911653c2444694f16831253c5f04714f09911453c792c614f17e1126d4829e12260a809f93c26c45e4f0b431b93c5c8c4e4f0b7b1d93c23ec564f0cfb1993c2f2c464f0a2b1e93c78ac5a4f17eb1a93c576c4a4f08bb1c93c2fac524f1fab1893c3234424f0cdd1f13ced045c4f08891b13ce89c4c4f09190f4c4e89e15922a279b398c89e15d222278b198f09e1a263dba9613c77441561342784468909e191a3827860f8a09e73f60b429813c5a34404f0a2d1fe3c5a345f8f0a9d1be3c5b344f8f173b1de3c2f2c10752bc785a18cf1e3ffe23c786778f71e718e2dc79a208d71e107625c7851d8e71e179629c786158c71e2bb621c78bd58fb1e3ef62ec796638db1e111a26c786468eb1e658e2ac791a585c8a658f1fff13e548b1e13623cc7907182d0a598f0cc51a63c2924498f16491da04e31e198a28c78fff8c31e648e20c78f3c8fd1e5d762f4785248dd1e2c92274786528ed1e76822b478ed58cd1e2f562347857c8f51e3df22d4785bc8d51e11f2254785e58e51e18562947869b8c51e113e21478f478f91e3fee2e478b758d91e10b626478b3d8e91e10562a4795038942a648f3b071123c3314788f0a491623c5924688f1f251223c3294708f3b411423c76ac608f17ab1023c7eac7f0f0bcb17c3c30ac6f0f1e2b13c3c5bac770f085b15c3c7aec670f167b11c3c20ac7b0f0a3b16c3c33ec6b0f093d12c3c5964730f168d14c3c7ffc630f2c8710c3c5b347d0f0d2d1743c59746d0f092d1343c2254750f16771543c250c650f32b11143c227c790f3af3069b4b21e2d1a348785a18921e3ffe38878f268a21e540e308784ee8821e6c263f07869b8bc1e2e463707844f89c1e12ba395a9d83c3314560f1fff1983cbaec460f17251e83cf84c5a0f0c2b1a83c20ac4a0f1f9b1c83c296c520f0a3b1883c29ec420f097b1f03cc7ec5c0f3ffb060f4d81e179626078aed83232740f2f030f414a81e180232078b468881e65623c07844a8b01e3e2a340784b68901e13ca3807840c8a01e3b820d409803c27941a8120078b59831627ff70b4317fdc57746ff7093d13fdc7aec77f71dbb15fdc2f2c67f70a2b11fdc76ac7bf70b7b16fdc5f6c6bf7088d12fdc323473f7080d14fdc7fd45ec531fb8b46887ee2d9a3efb862e8bbee180236fb8b4689bee3ffe3afb98dd8abee4eb632fb849e88bee2cee3cfb84968b3ee1a5a34fb8f2c893ee4b7638fb9dbd8a3ee19de30fb844a883ee162a3f7b99588bdee2e42377b869b89dee4af60be49dbdc7ffc56f73c7b19bdc34dc46f71fff1ebdc95ec183d2d7b8eda8d5ee19a216b092bdc331472f70b4314bdc7ffc62f71ddd10bdc5c8c7cf73a7b173dc227c6cf71df9133dc780c18853a7b91f98a9ee6016327b94cd889ee11261fd29e3dc331458f70b431a3dc7ffc48f715f91c3dc7fe450f71e8f183dc227c40f717b51fddc307c5f771ddd1bddc5c8c4f770a311dddc2ac457770d5319ddc344c47770cd31eddc2f4c53352dbb978185f126b770d130bf9496ee3ffe39bb8ad08a6ee112a3eba98ddc2d0c43771fff1ae54faee2cc20cee975dc2d0c6d771fff135dcdeac75773a6b155dcb2ec65771ebb115dc76ec7977342b1ce54b2ee3ffe34bb99f5892ee1a6e38bb84ac8a2ee4eb630bb8b3b882ee14c23f3b941d8bcee113e373b9b1d8ccea4e7727851b094ecee11da2b3b8b768593266770b43119dc7ffc7a77293b169dc2f2c6a770b7b129dc5c8c7277245319a54a4ee1176313b8b3d8be4a427708951f1dc2c545c77172105f24d8ee7476263b9305832327477168d151dc576c64770bdb111dc2f2c78770c2b161dc20ec6877097b121dc5b347077167d04a14a0ee1002303b8f58880ee1a863fdb91f98bf6e601637db844989f6e3ca63bdb84d98af6e3ce633db846588f6e5e063ddb946d8b76e5ab635db8f768976e52b639db8f918a76e178631db86a28876e2f8a3edb85428bb6e1ae236db8b8889b6e13223adb8bf08ab6e163232db8b8c88b6e17323cdb85748b36e3d5234db8b198936e150238db86898244a51b7168d186dcf84c41b70c2b1fadc28ec5eb716cd1badc317452b5275b86628ed6e2d1a2b5b85ac8cd6e7c26235b86158f56e2cba22a296adc33146ab71fff12adc2d6472b73af30b3b4a56e198a315b86a18856e16863e5b8fff8b96e5136365b85ac8996e2cee3a5b91f98a96e6016325b84498896e3fa6) (ReplayFast.packedGroup 6 0x1fe9110fc30ac783f3e03160fc786c683f0a3b120fc7eec703f097b140fc2944603f1e51100fc5dc47fdf1e5d17f7ca00c6fdf0b4313f7c7aec77df09bb15f7c76ec67df0bcb11f7c7f2c7bdf0a2b16f7c2dec6bdf1f1b12f7c5f6c73df172314f7c211463df088d10f7c238c7ddf17391777c790c6ddf0a5d06be49bbe3ffe296e9d77c7ffc55df38ef1977c357445df0a1f1e77c247c59df171f1a77c211c49df0c4717374e3be2ffe28ef8fff8c3be1aba1e1e9077c354c7edf08d317b7c344c6edf1e9313b7c342c76df174b15b7c2d2c66df27831aa748dbe3bba169e9eb7c5ffc5adf1dd11ab7c28c44adf08790ec74e5be11aa169e94b7c287c62df091f10b7c5c7c7cdf08471737c319c6cdf0a671337c2e5c74df1f4f1537c22bc64df33af175d489be3ef63c6f8615820aa58df3ad505404d1be16420d689237c2be46f5d386f8f218a1be1006250a9837c7df41785206f8ad182f0a7f5f17fd0b914bebe150a0d709bd7c7ffc4f5f31af1dd7c7cd4575f388f19d7c3354183d23af84008f6be151a2daf8ae48d6be3b9225af85408e6be1752164c94d7cecec151931af8fff886be6d5e3eaf94978227a5d5f1dbd0f414dabe4e5e26af9da78eabe1aa62aaf8fa98cabe1a2622af85498f2be12262caf86858d2be1a6624af86748e2be15d228af84008c2be151a20af84d48fcbe3d522f2f8b268dcbe17920a809397c2a34765f0b6d1597cb4bc665f16ed1197c23b47a5f212f0b264b4be3ffe352f8677894be13aa392f8fda8e31a525f27cf1897cf50c425f0d0b1f17c344c5c5f0d531da74d8be2d460a989317ced3c745f08d31517cd0bc645f1e931117c2f8c785f15bd1617c2d2c3d05342f86a1890be1aa6382f84698a0be1a26302f8f49880be2e963fcf85a58bf3e5e062be69be7c2a4c1a6527cf85468ef3e769e2bcf86a98cf3e3ea623cf84698f73e1a262dcf85498d73e3d2625cf86858e73e2e9629cf86998c73e169621cf97818fb3e19d22ecf8b418db3e3d0626cf84d689eb2759f09b11567c3314659f0b431167c32ac799f095b1667c7d6c699f0b7b1267c5a54719f17231467c7774619f093d1067c35547e9f1dbb17a7c28ac6e9f1e9b152749d3e2db60c749da7c9f54569f1fd105584cd3e1aa6234f991587d4a7a9f0a9316a7c34cc19d1354f978185a0a4a9f0a8d1ca7c792c529f0d4b18a7c344c429f0a931f27c342c5c9f0d3312b94d93e723a09b89327c5c8c749f2d9505bd4a93e3d4a324f8fc48dc42449f0a8d1e27c350c589f16331a27c34cc489f0d131c27c2a4c509f0d0b1827c5d2c409f0d4b1fc7c59345f1f2f031bc7c2f0c4f1f09bd0f414ee3e11962f0295c7c7bf4671f16a911c7c81cc7b1f0ce916c7ccb746b1f1fbd12c7c78cc731f0a6514c7c5b44631f0c3510c7c5c4c3be53e8f85e9856225d1f16c11b47c5c4c2b25268f86628ea3e16862a8f8b918ca3e15c6228f8ba28f23e3e1a2c8f8f528d23e130a15f49247c7a143d49388f8fff8a23e578e308f8bf28823e641e3f0f8f3c8bc3e761e370f9adb89c3e15f20d369d87c5a34561f1fff1987c91dc461f2ebb1e87cb31c5a1f1dab1a87c7be44a1f0b791c87c23e4521f0bcb1887c227c421f1e8f1f07c7fdc5c1f1ebb1b07c59ec4c1f1e431d07c942c541f086d049e4c83e198a220f8fff8f03e60ee2c0f923b8d03e58ee240f8f928e03e598e280f8ed58c03e2f56200f8fd58ffde17962ff786158dfde3c5627f78b758efde3d762bf78b3d8cfde105623f7851d8f7de19f62df7849e8d7de6aee25f7844f8e7de2f6a29f79ebb8c7de1a6e21f78b2c8fbde18022ef78b468dbde3ffe26f79ea58ebde2d9a2af78b2e8cbde165a22f7907b8f3de2cee2cf78b0c8d3de3fd224f793c18e3de164228f791b58c3de16820d40907bc30047eef168d17bbc2cb46eef161913bbc7fa476ef0aa915bbc2c8466ef0d4111bbc2d0465b93d7784ac8b5de3dda25769abbc9cec2d19257785a18e5de3ffe29778bda8c5de5cee21778b918f9de3bba0c1e973bc5a346cef1fff133bc7c8c74ef095d153bc317464ef1677113bc5b3478ef08ad11954b1de3ffe34779e838baea48ef0cc51c3bc329450ef1725175d4c1de3ffe207785b68fede75ce2fb79adb8dede476e0d3693dbc5a34776f161d15dbc2fb42d9933b785e58fcb2476f1fff1edbc8f9c5b6f34b7044f4d6de198a25b791808e6de2eb229b7841d8c6de147621b785e58fade18562eb7854d8dade2bb626b78bd58eade3ef62ab796638cade111a22b786468f2de4ec62cb7916387a92696f0cc5125bc2d0c716f1fff145bc2da4616f0959105bcc8dc7e6f0a25179bcb31c6e6f1dab139bc2eac766f1fab159bc2f2c666f1fcb119bc78ac7a6f15db169bc5bec6a6f0cfb129bc307c726f3e37149bc5c8c626f1ff5109bc7774586d3e3785a18b8de3ffe363784ae898de3f463a378b3b8a8de432e170c991bc7ffc446f3d171e1bca0dc183d2c378b468d0de13c6243785168e0de2f5a3fc6941bc26c4606f0b43101bce25c7faf1df517ebc20346faf1ff513ebcd55c77af172315ebc2dec67af177b11ebc23ec7baf0cfb16ebc2f2c6baf1fcb12ebc28ac73af1e2b14ebc5fac63af15db10ebc22ec7daf0aab176bc236c6daf0beb136bc356c75af1fab156bc323465af1695116bced0479af0889166bc322469af083d126bc5a3471af0a2d146bcff1c61af0cdd106bc22b47eaf1fad17abc25546eaf169113abc246476af089115abc7a6466af17c111abc2b247aaf2b6d16abcd9cc64f535578f588955e198a39578b468a55e3ffe31579d4b8855e732e3e5785e58b95e3b56365784ad8995e3eb63a5785bd8a95e768232578b4a8895e504e3c5786048b15e191a34578fed8915e3c56385784cd8a15e55d230578f528815e7f8e3f9786228be5e175a37978fd689e5e12aa3b9784ae8ae5e122233978b3b88e5e47e63d9798058b65e1ae2359784498965e3fa6389a9ccbc2d0c532f15db18cbc7e8c1919219798058fa5e74562e9784498da5e1196))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15a12de0c5984d7830a1925e0c219ce783089529e0c7c54c7831f2d110550f063ffe7dc1af6097706143e6dc1848f937062e3e75c18f8f95706108e65c18633899ba8b83168d3ce0c2d0cb383094334e0c790c938317a338e0c5cb4a383172330e0c5ff42d9941c18b669fb06778e167aaf60c3004dd83168d2760c5a44ed831ed52b60c7974cd836d412360cb14cf5832d012d60c8e04d58325c32560c9f0ce5833e032960c3574c5830a5d2160c30acf983093d2e60c2864d98333c12660c5b34e983172b2a60c7dacc9830b1b2260cd84cf18315a12c60c2704d18315dd2460c21b4e18317612860c32a4c1830d212060c5b64fe8308392fa0c21e4de83166727a0c7e5cee830a472ba0c327cce830aaf23a0c2bbcf6830ccf2da0c567cd6830b9f25a0c7be4e68317b529a0c263cc6830a4521a0c7bf4fa830a312ea0ca294769d6d418b469350616867541869e95506157a65418b5e915063b8e794185f3965063dae69418b17925061ade714185af945063fbe61418ba69050614467e41a720979062b426e41a3208ef7a9c834c813b20c5964ac8360413320c7fbc8c8322033d20c2f2cb4831dcb3520c76ac94830abb3920cb80ca4830a193120dd10484830a5b3e20c30acb8830bdb3620c56ec98835841049e5d106180254418f8a99106112a44418f509e1061aca0d40ac20c26c4d083088d2420c3234e0830c892820cc74c1011604184d8901061aba7f81857b97e06173a6f81b84093e06179677818ee595e063b566781847591e0612367b81b9c096e0614326b8184f592e061856263eb9c0c3004a70309b131c0c2aa4870376813ec0c3504bb030b4136c0c34a49b030b0f3ac0c23e4ab03518132c0c32248b030c8d3cc0c2f6cb3030c2b34c0c25ec930331e338c0c5ed4677d518184d898606108a418184049fa063e365e818fe59ba063bb64e819e1f82232ed030a692b40c313ccd030b792340c7ad4f5030a312d40c2ac4d5030d532540c2d4ce5030d132940c5c4cc50309132140c2e4cf9030cd32e40c32ccd90334330b4c53206180274818f749520613826481b300912063fde78818b2c962061aba6881857b92206173a6080b840c3574a1037501057b582061002408186009fc06ea025f0185e59bc063b964f01848d9dc061a8257018fdc99c062f82470186279ec0616f25b018f5a9ac0614624b0185589cc061aa6530185a998c061a2643018b899f40612265d0186599b40615024d018bf085a62ea03167b2a80cc78cca031ef92280c5ed4f2033b4f2c80c354cd2030b532480c5d4ce2030d132880c5c4cc20308932080c244cfc030cd32f00c5d2cdc0315d32700c32ccec031e732b00cce0c5b75660184d89180665627a0184b09680679626a018ee5928062f96720185e5948063f966201842d908062bb67c018bcd97006111a6c018646930061912740185ca9500610126401858a91006101a0be4bc00c26c4b003168d3400c2d0c900317ff3800c7ffca0032bdf3000c34f480030cbd1fffc2af45fff16bd1bffc771c4fff17c71dffc2f9c57ff1fe719ffc7b5c47ff162f1effc35bc5bff0b5f1affc7f7c4bff174d1cffc7f0c53ff15df18ffc7c7c43ff1ed51f7fcb0fc5dff377f1b7fc7fbc4dff2f7f1d7fccac455ff0d61197fc772c45ff0bcb1e7fc5aac59ff0a1b1a7fc5c6c49ff15db1c7fc323451ff0d5d187fc322441ff08451fbfc7b442e712f7f9701858626eff0c0113bfc26c476ff169115bfc5f9466ff393f11bfce2fc7aff1fe916bfc2c846aff327f12bfc2f2c72ff0b2b14bfc286c62ff171b10bfc576c7cff0c8d173fc35746cff0c89133fc211474ff1739153fc7b042ec1327f8600889fe3b963c7f84d58b1fe11d6347f848d891fe1a82387f85a08a1fe7f7e307f8f2c881fe1aba0af69fdfc767c5f7f3cbf1bdfc34fc4f7f1ef91ddfc5ed4577f0d5d19dfc2bdc477f08011edfc35a45b7f08791adfc77444b7f0ab11cdfc354c537f175318dfc344c437f08931f5fc244c5d7f174b1b5fc79cc4d7f0a811d5fcbc0c557f0b11195fc5f14457f09451a9a4f2fe601a2cbf84068d2fe126224bf843c835a2717f0c01145fc26c4617f1eeb105fc27ac7e7f1fcb179fc30ac6e7f1eab139fc586c767f1f1b159fc2f6c667f0c8d119fc35747a7f0c89169fc21146a7f1739129fc7b043da1393f84d88a4fe2c32313f8b75884fe13d63e3f85e58b8fe1856363f8ed5898fe17b63a3f84468a8fe191a323f8644888fe10123c3f84068767a587f15a11a1fc5864487f09eb1c1fc77ac507f0c2b181fc78ac407f0bdb1fefc796c5fbf0c8d1befc2e544fbf08951defc59843fdd2bdf8bff8cf7e3ffe23df9d778f77e493e2ddf856f8d77e13be25df8ba38e77e3e8e29df8fb38c77e11ce21df84ab8fb7e139e2edf85d78db7e2f3e26df8f0f8eb7e16ee2adf8f2c8cb7e49be22df84f78f37e6d3e2cdf8f2e8d37e14ba28de926fc5b5471bf357d164f4a37e180230df8b468837e16863f5f8bff8bd7e2d3e375f846a89d7e6afa3b5f9ffe8ad7e3fd2335f8b0c88d7e15523d5f85908b57e1a82355f85a08957e573e395f8b918a57e3bba315f849e8857e3d763e5f8add8b97e1796365f86158997e3fd63a5f848d8a97e1076325f84bd8897e2d9a3c5f8f368b17e2cd2345f8f218917e3b1e385f856c8a17e3bbe305f85bc8817e148a3f9f8bda8be7e46d6379f8f7e89e7e7ade3b9f93c18d93a573f168d19cfc2dec473f1f7b1ecfc2f2c5b3f0c2b1acfc7aec4b3f0a3b1ccfc800c1279299f8bff8c67e3ffa219f8ec78fa7e3d6a2e9f85bc8eba26d3f17ff134fc5684753f1619154fcfff4653f16d5114fc598413dd3c9f8fb18790a593f3ffd1a4fccac42c31249f86008e27e1362289f8fff8c27e423e209f84f08fc7e2bc22f1f86238dc7e3daa271f92e18ec7e7c262b1f8ff48cc7e1856231f851d8f47e2d1a2d1f852e8d47e2d9a251f84b68e47e14da291f94088c47e12aa1646908fc30047c3f09b1170fc5a346c3f26ef130fc7b54743f25c3150fcf84c643f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d18ffa99b462ffa3f2ca368c7ffcf5a344912d68df344d5a364d12568c2b1ce5a316e72968c247cc5a354912168c57743d3d7cd18fff973461a8e6cd185b393346143e74d1aa48953462bba0c9eb268c7ffc89a370d13c68c311cb1a31ed53468c797491a366510b235c346baa250d18fff983469ea240d185cb9fd463daa5f518f2e9bd46cca21f96a7a8c7ffceea36b512ba8d5544cea3171f23a8c7b54f6a31e5d2da8d99442b3d6b518fff92d463e9e73518f6a94d463cba6351b3288333a86a308593ea8c224c13655d518fff9b546174e4d5184579d54658825490aaa8c3004caa309b122a8c7ffcf2a355912ca8d7144d2a30b9124a8c5944e2a31e5128a8c77ecc2a30a6720a8c7b54fca355a12f28cf84cdca30c172728c30aceca30b1b2b28c32d49841665185a1919462bba7a51849e969463d766a518edd929461796725185159494616f662518bed909462e467c518ffa82232b8a31fff3628d514498a308473a28c319c64dd545184d8991462d1a445185a19e1463daa5851aa489a14658a64851aad09c1463cba50518aee9814613ba405184369fe4618da5f9185369be4618564f9186ae9de462e465791858d99e4614b6479185bd9ee4665c65b9185e59ae4616e24b918b8d9ce462bb65391842298e46111a439186469f6462db25d918bc49b646172a4d91853c9d646162a6f40aac8c5a34cb2315a122c8d1a44f3236a912cc8c29b4d3230a6138c85264613aa0ceeb8c8c7ffca3236c9130c8c7b5483232c533f48cfff4bd230c2b3748c28649d23082b3b48c296cad236f613348c5984126d469185309ea461a4e5a91be909e002d5231fff2548d5244e52308472948c319cc5232ebb2148c2754f9230cef2e48c7984d9230d372648de004e9230ac921e0552463daa64919680824f2892317ff3c48c7ffcb1230adf3448c277c912317473848c7d1ca1231f673048c239c812309573f88c273cbe230baf3788c5e7c9e231e1f3b88d0784ae2378013388c5ffc8e2308b73d88c2564b62355e13588c7aec962315bb3988c2f2ca6230c2b3188c772c86231dab3e88c2decba230a5b3688c25ec9a235de13a88c777caa2316f93288da4448a2315a13c88c7984b2236f6104f75a4468222491186ae94442e223092106a0544462ffe61119d7982dda822317ff3f08c7bb4bc237e613708c5ffc9c2356113b08c357416ed5611866299846151a461186a19e84617fe5a118bff9a8463ffe4a1198059c84647e6521192a7988461126421185599f0463ce65c1185c59b04611964c1197819d0462d3e54118be299046802244118f919e0461b0a581185e19a0462c1e481186b19c046794650118441980462f9a1f9ca008c26c4ffc30cc52ff0c350cdfc30b4327f0c5ffcefc317232bf0c298ccfc30bc323f0d0f84f7c33f2d2df0c2834d7c3080925f0c5ad4e7c3098529f0c7a0cc7c31dbd0b0750f862efa7de18b5a85a0abbc30b4336f0c250c9bc31e433af0c5e8c7f5d55e18bff94582cbc316d905be51786198a79e18bff96786139269e18ee49278616ee71e18f428583aa3c316f91d79587863ef61722a0f0c5ffcfdc30ac92f70dad84ddc308b72770c2564edc30a612b70c5ffccdc351612370c3004f5c30b432d70c5ffcd5c31ebb2570c26ece5c315bb2970c2f2cc5c31fcb2170c30acf9c31dcb2e70c20ecd9c30b7b2670c5dace9c30a5b2a70c25ecc9c345c12270c777cf1c316f92c70d3d84d1c309c12470dbd84e1c309ef2870c7bb4c1c317b52070c2ba4fec3224f2fb0c298c5a416f618b6a99d829ec30cc53bb0c22a4aec31e850f9459d8618024761844a9ed863e2a5b6186b28c01ad6c3168d25b0c5ffce6c3165929b0d8a84c6c347a121b0c777cfac369612eb0c27bcdac316d526b0cd5f4eac33ffd2ab0dca84cac332b122b0c2864f2c30a5b2cb0c29b4658569618bf2925862ffe7161af309458672de61618bff90586127a7e618aee85a7abcc31ebb3730c26ec9cc315bb3b30c2f2cacc31fcb3330c30ac8cc31dcb3d30c7d6cb4c3093b3530c2dec94c3176b3930c5caca4c309eb3130c300484c317ff3e30c7be4b8c317b53630c5a7c98c308d53a30c5774a8c370613230c2aa488c31e693c30c3504b0c30b413430c78a490c32b6b05bb5c18618025061866298186168640618b489fe8614325fa19f8a9be8613824fa18bb09de862e4257a186b699e8611c65ba0a3d0c5ffcf743396f39d056e862e466ba18bc292e861b0a0ca8b9d0c5a34a74367c131d0d5684874316cd3ed0c20ecbb430a3b36d0c2f2c9b430c2b3ad0c7deccd4155a18b4699686168645a1a8d09e686128659a18f219a6862f4649a184369c6862ffa77c0a8d0c2d0cc343167b20d0c25ecfd430bcb2f50c30acdd430b7b2750c56eced43093d2b50c218c687966a185a191a863d767aa18b3d96a86127a6aa18f2192a8610c6316cb950ccac4a543744119e058a862b4242a18bff9f286653e5ca18b469b2862ffe4ca19abe9d2867ffa54a1850c992862cc244a184f79e286e88258a1842d9a28614b648a185e59c286185650a1841d982862b762802a050c5ffcfe4316692f90c763cde4317792790c29142f89772185a195c862bba6721849e91c8650227b2186aa96c863d766b218ffa8f43296433b4f3990c5d4ca64308933190c93cc6bc54321866887f62fa430c012e90c26c4da43168d2690c7ffcea430b912a90c5944ca431e512290c77ecf24316272c90c7a9cd2430ba72490c299ce2430b672890c5b9cc24317e72090c7f9cfc431ed52f10cfff4dc431e5d2710cf84cec430c2b2b10c2c6ccc430a5b2310c28ecf4431fbb2d10c25ecd44347c12510d9f04e44316cd2910c22b4c4430ab52110d3084f8430c172e10c250cd8431e3905be53086151a74218f7c95086769e642186a99108611a678218689960863d2668218685920862e96702185a5940862c9a6021978190086177a7fc1864197f062efa6fc18f7e93f0610f20ca6bbe0c5c8caf833a23049e59f06165a168ca3e0c5a34f783) (ReplayFast.packedGroup 6 0x70c98b469432614da7770b064c2d0c81931dcb3fa4c20acbe930bcb37a4c30ac9e931ebb3ba4c7dec5879574985a199d26ca9247498aee9ed26127a5b498f5d9ad263b764b4985e59cd26145653498fad98d261076434985bd9f52615f65d498bed9b5262e464d498ffa9d52613c655499bd087c32ca936b8922a4d2524f2930a612ca4c249cd293165938a45252614c21636b8a4c2984a2930c3730a4c7adc82930a073f24c285cbc9316613724c20049c931eb13b24c2a34ac930d433324c2ffc8c9309373d24c7ed4b49315b73524c7be494931fa13924c7684a4930a813124c244c84931f133e24cf174b8930d133624c224c989316733a24c5a2ca8931e4b3224c2b2c889316d33c24c232cb0931ded3424cbc0c90930bbd3824c2734a09317c53024c320c80930d633d785fe26151a5f8986a19be267a864f8997819de262c9a57898f4199e262d0647898be29ee26137a5b8986b182f0ad713518925c4c5964e7136ff129c4c333c871163898fe682ba287130aaf3ec4c599cbb130a4736c4c35749b131f973ac4c2be4cb115589841682852cb13159f22c4c79dcf3133b4f2cc4c354cd313334f24c4c344ce3130d0b14d7546262cb26189b7f89062615de7e898fda97a26199e6688b744c7ef49d130cd13b44c5ac4ad13332505ec59a26155e5288a344c7ef4f5130cd12d44c20d4d51316b12544c77cce513171305a954a26100262898f5890a26151a7c8986a197226f6126c89b48493226110274898bc8952263f2264898ef391226102e7889857c962263e62688986a99222611a67089aa04942261a2660898f499022611fa7f09868597c262e966f0985a593c26178677098b2695c267a866709978191c2610fa1e82bd84c2004b6130a8d3584c5c04961315c73984c7f1ca6130af93184ca1f486130a533e84c794cba130d133684c224c9a130d0b3a84c5d2caa13094b3284c59348a133d433c84cbc0cb2130bbd0f415a426100249098f589c426151a5109a504984261292410986a49f82615f25e098fb49b8262c664e0986999d8261a26560985499982619a646098fa99e82615625a098b589a8263fa27f70a504c567cc41172098f329482615ea17d4b104c35748413740905cf5f0263ed25c098b4c9b0262fc24c098f5482a02e81351e10f3b550261aa664098469910261a2678098f49960261a1668098ba592026169670099ea18d53aa01315893004c354c80130d1305e95ffc61aba5ff1a8f0829dadfe348f127f8d2bc4efe31eb12bf8c2a34cfe30d4323f8c58dcf7e30c372df8c7adcd7e3092725f8c281ce7e3093729f8c285cc7e31fb521f8c56dcfbe31ef92ef8ced3cdbe30d5326f8c2d4cebe317532af8c234ccbe30d1322f8c5c4cf3e308932cf8c7a4cd3e30cd324f8c342ce3e3174b28f8c5b2cc3e31e7320f8c2d2cfde3164d2f78cbc0cdde30bbd2778c5f14ede30c832b78c7a0ccde308fd2378c2734f5e30bc32d78c568cd5e30cf5171152bc66afa72f1b17894bc6c2e20aeeb178c300485e3168d3e78c937cb9e333c13678ccac499e31e693a78c29b4a9e3096d3278c350489e3093d3c78c7704b1e315bb3478cf30c2e2948f18bf29c3c6bee250f1850b983c6c2e21f96a078c5ac4fee3175106b857dc6f2e26f71861b93dc6c2e20ccebbb8c2d0caee3093d33b8c7aec8ee309bb3db8c56ecb6e30bcb35b8c7f2c96e30c2b39b8c76aca6e30b7b31b8c2bec86e317bb3eb8c5b6cbae3172336b8c26c49ae30cc53ab8c31d4aae317fd32b8c290c8ae361b104f15e5c6e2e25971ab389a5c63d6e4971b0b88567ae2e3092728b8c599cc2e315dd20b8c24f4fce320112f38c7aecdce315bb2738c2f2cece30c2b3338559c6d4e26bb0b338c76ac8ce30b7b3d38c5b6cb4e371d12f585a9c618024a718b469c9c6168652718aee989c613ba427184369f1c614da5c71859b9b1c63fd24c71850c9d1c66afa547184e0991c61a82447186909e1c63cba58718b919a1c616f648718bbd9c1c6179650718fe5981c616d64071868d9fec61aba5fb1853c9bec619524fb184c79dec62db257b18f1c99ec6148a47b185bc9eec614865bb19a5282e7ad763093d25d8c7aece76309bb29d8c56ecc7630bcb21d8c7f2cfb630c2b2ed8c76acdb630b7b26d8c5eeceb6316db2ad8c7974cb630b4322d8c5c8cf36309b12cd8c3314d3630c7524d8c5ff4e3630a4328d8cfcb4c3630b7d20d8c3034fd630985040457ac69da20c74b758c2a349d630d433b58c2d0cad63084d3358c31348d631e9d3d58c2674b563159d3558c570c956308c73958c339ca56351313158c32dc8563357d3e58dccc4b96332b13658c7a7c996315dd3a58c24f4a96320113258ca04489631ebb3c58c26ecb16315bb3458c2f2c91631fcb3858c30aca1631dab3058c23ac8163093b3f98c2decbe630afb3798c5dac9e63172b3b98dc744ae6317233398c7fd48e633cbd3d98cfcb4b6632c253598ccb54966370610ff45ccc618025331850c98cc62c32433185549f4c63cd25d318b349b4c615924d3186a09d4c6171e55318f14994c62cb2453185229e4c62eee59318bcc9a4c6113249318b599c4c61a2608b2a898c2564c2630a612098d80c4fc6315ef2f18c7ed4dc630c3f2718c5be4ec633b4f2b18c5d4ccc6308932318c794cf46309f32d18c7a7cd4630b432518c2ffce46317ff2918c7ffcc46315dd2118c7b94f86317552e18c24f4d86315912618c7aece8631dbb2a18c2444c8630bcb2218c28acf0631dab2c18c7d6cd0630b7b2418c5f6ce06371d12818ce88416a960318b46900c616867fd18f4f97f462bba6fd1849e93f463d7677d18edd95f46179667d1851591f463b567bd18fad96f4616f66bd1857d92f462fb673d1b8e894f462e4663d1a76890f463fea7dd1861f97746797a6dd19f96937462df275d18f7695746171e65d18b369174616aa79d18488967462d5269d186749274653661f98b8e8c26c4a3a30cc530e8c2d0c83a30c633f68c7e14bda31f0d3768c203410114ed185a19db462e46))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8d2cacc2be4d2b33b4f24acc354ce2b31f5328acc344cc2b30a9320acc342cfcb30d332f2cc5934dcb329af272cc33a4ecb30aa92b2cc76a4ccb317b906535196612060c74bd2cc5f94e6515a598b3087cbad4b31fff252cc287ce4b3171f292cc5e5cc4b31f4f212cc32bcd5317c59accc8215ab8b31ff51ea05b16612ca0b14a62ccf84ce8b30c2b2a2cc28ec48c164598fff91166d7327859abcc96166c0b26859bfcc921663daa7059850f941662e3e7918b02cc34f480b30b5f3ecc5fe663ffe5f99a3cc9be66143e4f99868f9de662e3e2ebaabccc56bccf330b6f3ecc51e669fd27b99862f96e66107e6998b5ccc7ffc97331e4f39ccc7d3ca7330bcf31ccc58bc87331ed527f45f6663ffe5d99b4cc9b666195e4d9985379d6662ede55998f6a996663cba4599aa489e6662d5e59999d5982d0ad3331fff24ccda264e333619928ccc7b549321619985a1906663ffe7e99bd4c97a663c466e998f8f93a663fde7699b10c95a66e532669986ae91a66a3c20af6bd4cdaa64b53336e327f45aa663ffe4a99868f8baeae5330c01294ccc78cc533167b214cc25ecf9330d7b2e4cdb464d9330bcb264cc30ace9330a2b2a4cc2e6cc9330bdb224cc596cf1330c8d2c4cc2e54427568998bf292266f23270998f6a942666dc66099a7f490266c4327f19b78c97c66ee324918b78cc23b49e3347193b8cc767cae336d19338cc56d463c547198ecf9ec66da325b1998f19ac662df24b19857e9cc661aba5319857b98c6665e643199d159f46611265d199dc785a0ada33167b268cc25ecea330bcb2a8cc30acca331dab228cc2f6c803179198fff964661a3e69198f8f8c9ba9233168d388cc2d0ca2331ed5308ccdb8c82334fe93f0cc2af4bc336219370cd28649c331e433b0cc59ecac33097b330cc2f2c8c330c2b3d0cc76acb4330bdb350cd00643b3d4a19869f9c8661aba5219a10c82bdac4334c9104db5086676667c198b7c9706646e66c1992a793066112674198f399506611966419bfc4910665e0678198685960662f8a6819868992066128a70198b1994066666a60198ecc8d2b2803309b13ff4c3234bfd3088d37f4c3224dda14fe98b469dfa647022460abf4c26c4cfd3168d23f4c2d0cf7d317ff2df4c7ffcd7d30b7525f4c5dd4e7d31e5729f4c76bcc7d31f9f21f4c597cfbd31f5f2ef4c587cdbd31ed526f4c7c34ebd332110aed557a6136265e98b46917a6168679e98bff967a63ffe69e985a6927a62e9a71e98fa6947a6119a61e98456907a63c9a7ee9b97497ba616ea6ee98bba93ba63f3e76e98b0f95ba63daa66e98f8691ba62fb67ae9851596ba63b766ae9849e92ba62bba0a9eb974c5ffca5d31fff3174d1b4485d31f353e74dc6a4b9d30adf3674c277c99d317473a74c7d1ca9d31f673274c239c89d309573c74c273cb1d30baf3474c5e7c91d31e1f3874c5964a1d30a8d3074c5ffc81d343a93fb4c7974bed3486937b4d71a49ed309ef3bb4c5b54aed33ffd33b4d83248ed362f13db4c22dcb6d30af935b4ced3c96d30d5339b4c7d4ca6d30d1331b4c2a4c86d309133eb4c342cbad30d3336b4c59349ad345e13ab4c7da4aad30aa932b4d65a48ad30bcb3cb4c7aec82c1596984009a5a61802496984d89c5a6168651698bff985a61236416984ed9f9a612765e6985bd9b9a615f64e698b919d9a613ba56698bfe999a613c6466986b69e9a63dca5a6984f29a9a62c1a4a6986a09c9a62f12526985a0989a614f2426985409f1a62f521d8eae34c5f94d8d317ff2634ce5bce8d317ff2a34c5a7cc8d315dd2234c24f4f0d315bb2c34c30acd0d316db043a521a62ffe70698eef941a6cf5260698bf2901a62d3e7fa98aee97ea611aa6fa9849e93ea62b7677a9861595ea62db60a74b3d4c5ffc8f5309ef3dd4c5b54b7533ffd35d4d8324975362f139d4c22dca75317ff31d4d4784ec2143a98bff9f6a6653e55a8aed4c9e0cdb532f0326d4c5ef4eb530cf90f41556a67ffa65a98bff916a614c279a98b30966a6116e69a984f7926a66afa62f0b8d4c7ffca3536aa930d4c311c83531ed53f54c7974bd5316473754c2d0c9d5315dd3b54c24f4ad531ebb3354c2f2c8d531f5b3d54c2decb5533a211fa05aaa63ffe4aa9b5149caa6172252a98efd98aa62c4e42a98f539f2a6174e5ca985339b2a616ce4ca98b739d2a62fce54a98f6a992a67ffa44a98b2c9e2a6ea5258a98f2e9a2a6e1524b28a454c2f2c123570a98bf2942a63cce60a98aee902a6127a7f298f5d97ca62b766f2985e593ca61856772985bd95ca69da2274eb394c2d0c8e531e673d94c5774b653093d3594d6c8461614b2984339cca63f6a5329860b98ca63df243299da79f4a62ea65d2984499b4a649e64d2986ae85c9aea5308012a94c5684ca530a612294c349cf2530a192c94c2aa4d25316692494c329ce2530a452894c5984c2530a312094c7e84fc531da12f14c2de4dc5308672714c2a04ec531fb52b14c2c4ccc530c172314c5c4cf4531efd2d14c31cc13716a298f58928a61a8672298fff948a6f392622984ba908a61aea7c29850f970a63daa6c299ffe930a63cba7429b064950a6f05264298b77910a62cc24828bc14d8bc4b05317373414c2984905347c9064f5c0a695121fd4a814c30c4580160298400900a61a167fc9844597f261a266fc98f4993f261aa677c98b4995f26156267c9861882a028f930b433de4c5774b793093d35e4c7aec97930bcb39e4c2deca7930afb31e4c5c8c87931ff53ee4c278cbb933cbd36e4c5df49b93158f3ae4cba7cab930a3132e4c354c8b9335bb069a5e7262d1a59c985a19a7263ffe49c9a1649c726183e51c98aee9872619aa41c9849e9fb263d765ec98edd9bb2617964ec985159db263b5656c984ad99b263eb646c985bd9eb2615f65ac98bed9ab262d2a4ac9b8e89cb262e4652c98ffa98b26674209e2a164c7b54f9933ffd2e64d4684d9936eb12664c7974e99360c92a64d5d24c9930b692264d8bc4f19370c92c64c2864d19315a12464c5964dfe1) (ReplayFast.packedGroup 6 0x4a458f5d9c9163cd652458bcd98916127a424585719f1163bba5c459c229b1163e1a4c4585ca988e2e88b0c012a22c5a34c88b0b432222d6614f08b79052c22c7d24d08b08c92422c301ce08b08cd2822d5614c08b0a612022cdf74ff0b16172fc2c5bacdf0b09eb27c2c77acef0b337d2bc2cb3f4cf0b39e523c2c2f2cf70b0c2b2dc2c78acd70b1ddd25c2c5b8ce70b3c7d29c2c59acc70b0b9b21c2c2f6cfb0b1e5b2ec2c7c34db0b0b9526c2d88e4eb0b16610ecb55616198a6585852491616161a798585308f1f2b30b0c0134c2c5a34930b17a538c2c7e94a30b0b8730c2c2dbc830b1e5d3f42dd414bd0b093d3742c2e749d0b6a853b42ddde4ad0b1dab3342c59848d0b0bcb3d42c7cbcb50b085b0b8a5aa16c90a4a858b829ca168a0a5285866298a1616864285842d9f21614b65c8585e59b21618564c8585bd9d2162d3654859ee985c8ac90b08012242c350cf10b0b432c42c5984d10b1fa12442c7684e10b1f2f2842c2a04c10b1fb52042c5c54fe0b09132f82c7c4cde0b08ef2782c216cee0b0a5b2b82c344cce0b08932382c2f2cf60b0c2b2d82c2b2cd60b08cb2582c2dece60b0bdb2982cbc0cc60b17232182c298cfa0b0ae32e82c2f0cda0b1f0d2682c56f4e20975058add9541618566505852d914162e2a5a58bc82cfff4b20b166120825a416198a4905a47c82d0ae20b08f50ad15441610766105a61c85b32820b168d3f02dbae4bc0b6a053702c2f1c9c0b17ef3b02d35e4ac0b0a613302c7adc8c0b357d3d02c2974b40b62f10b665a8162d1a4a05affc9c8163f0e5205a6bc98816f6f24205bbbc9f016d8725c05850c9b0163cba4c0594019d016198a540585a1990163d7644058edd9e0161796580585159a01616f648058f4d9c0162e4650058f52980163e8a40058b719ffe63dc634a0affcc7ed4dff34e7927fcd5fe4eff30a610b0355fe62d1a67f9a6bc91fe6f6f27bf9bbbc96fe648c26bf9840092fe61a8673f985ff94fe6115a63f9853090fe62b6e7df9a77c977e63f426df98ed0937e63df275f98f91957e6150265f99e2e917e6122679f98f89967e61a2669f98449927e62d1671f98f25947e6119661f98ef6907e65e067ef985e197be6177a6ef9847e8320a9df308013b7cc3314adf30b43337cc2ffc8df315b73d7cc7e84b5f31da1357cc7be495f30a81397ccf174a5f30913317cc7c4c85f30d133e7cc224cb9f3168b367cc792c99f308cb3a7cc77b4a9f32f03327cc2ef489f30c833c7cc7bf4b1f30837347cd7de491f31ebb387cc76eca1f30bcb307cc28ac81f30b7b3fbcc7a6c44f95f79849e9bde62bba0b36a7bcc33d41ae1777984d895de6198a6779852491de62c920808bdbcc5a34b6f30b4335bcc76ac96f31fab39bcc2f2ca6f31e2b31bcc7aec86f30cfb3ebcc24f4baf30a5d36bcc79744e054d7986629d5e616865579841d995e61476457985e59e5e618565979854d9a5e63d7649798fbd9c5e6127a51798f2e985e62e4641798b719f9e615c65e798f529b9e614923844a73cc3314ecf3168d2b3cc2da4ccf3357d233cc2864f4f350792d3cc7974d4f362f1253cc2974e4f316cd293cd71e4c4f30a49213cc2c3470897c799e61856eab8f30cc5363cc5a3498f30b433a3ccae7ca8f316cd323cc5c8c88f3083b3c3cc2f2cb0f30a9b343cc7aec90f31ea5383cc5b8c127950798400981e63d62407985469fee61a865fb985a19bee617fe4fb99af19dee6104e57b98f2e99ee614ba47b98fd09eee63b425bb98f7c9aee6573e4bb985409cee678ba53b98b9198ee6122643b98f899f6e614c65db986899b6e611264db98b399d6e62d1655b98f25996e6159645b98b699e6e6119659b997819a6e6178649b98ade9c6e62d0a51b98641986e62f8a41b9857e9fae63bda5eb984e696bc2dd730c01275cc26c4ed730cc52b5cc5a34cd730b43235cc5c14f5730d252d5cc7f14d57355e9255cd6ce4e5731e81295cc5e04c5730af1215cc7974f9730a5d2e5cc5b34d973083b265cc30ece9730a3b2a5cc2984c9730bcb225cc7f2cf1730c2b2c5cc581cd1730b6b245cc7aece17315ab285cc33acc1730d1b205cc7decfe730a192f9cc5864de73093d279cc3574ee7309312b9cc5c8cce730ca9239cc7d8cf6730839125f56ce63cba4b38b59cc77b415054b3986009cce62d1a533985a198ce674224339849e9f4e61aba5d39852e9b4e62d9a4d39841d9d4e618765539851d994e6179645398fe59e4e6185659398b8d9a4e610b649398aed9c4e63cd651398bcd984e63ef641398b919f8e63bba5e3985719b8e6708a4e399c709d8e63e1a56398422998e6172a4639b11c9e8e6d8725a39850c9a8e62c324a399d9e9c8e611425239855083122c4730c01211cc5c54f8730be52e1cc5a8449656c398530824da987367c10b0c5d0e61002543986a1990e617fe44398fd09e0e63b4258398f7c9a0e6150248399e2e9c0e6122650398f89980e61a26403984499ff662d165fd98f259bf6611964fd98ef69df665e0657d985e199f6615fa47d98ade8320af7b31ea106a056f6610026bd9860092f66136273d98fff94f663c8263d984a090f662ca27dd98f28977663d4e6dd985339376616ce75d98b73957663dce65d98bf3917663fce79d984c0967663f0269d98bb89276619e271d99ffe947662cb261d9b46c907662b427ed9853097b662cc26ed98fd093b663b4276d9869395b6610ce66d9854091b662c327ad98fda96b6612266ad98f8992b66159272d9860b94b661a2662d9844990b663df27cd98459973662ce66cd98b6993366119674d99781953662f8a64d98f58913661aba78d985ce9636644461726b46cc5a3491b30b43386cde964a1b30867306cd6d6481b3093d3facc218cbeb30a5d37acc5b349eb30a3b3bacc30acaeb317ab33acc7dec8eb317233dacc77747a815b598b469ad662d224b598f5d9cd662b76535985e598d6618564359848d9f56610765d598b959b5662d9a4d598f669d566f2b25559869399566cf8245598bb085862f2b3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d3fcac5964bf2b172337caccf4c9f2b32e33bcac244caf2b1f1333cac5a4c8f2b16893dcac344cb72b089335cac7a4c972b08b339cac5b4ca72b088b31cac35c4872b164d3ecac2a14bb2b1fe136cac27242d314d95b64a83312eb2b1eb12acac3314cb2b0d4322cac2da4f32b72e52ccadca54d32b0c0524cac2814e32b1e0528cac2d3cc32b6cc520cac7c94e9297e95860097a562d1a6e958bd293a56170e76958f9795a56112a6695842d91a5614b67a9585e596a5618566a958ed592a56eef22c52b94ac3314a52b6895314ac581c852b16173e4ac24dcb92b7495364ac3494992b1f252aa25d2563cba54959f09992569fd2449586159e256c1925895852d99d82d12b0cc5244adc054e12b0a49284ac5924c12b0d25204ac7c94fe2b4f152f8ac301cde2b2cfd1e3e53c56136277159ffe95c562c326715850c91c5615527b15b58a96c56ca8a0808b58ac2004962b0c01398ac5a34a62b0b43318ac2f1c862b1e813e8acd78cba2b1e5d368ac29749a2b1fa13a8ac7684aa2b0d19328ac79648a2b2b9f3c8ac2a04b22b1723348ac2c4c922b0c93388ac5c4ca22b0a93308ac31cc822b1db33f0ad5054bc2b0ca9370ac5b649c2b1f593b0add054ac2b0827330ad88548c2b0bcb3d0ac20ecb42b16cd350ac59a4942b6c15390ac7c1ca42b0a31065c58856168642158f5d9f0562cf65c159e4f824f2d82b1669260ac29143e0d74158481941e2a82b168d320ac2dac882b176b3c0ac2f2cb02b1fcb340ac20ec902b09bb1ccf5c056180250158662980562d1a40159f099ff964b865fe586159bf9610564fe58fb59df9614b657e5851d99f96d3ca47e5a6f29ef963d025be58fc39af9614ba4be58f8a9cf962d9a53e584b698f96143243e5840c9f79617f25de59af19b7961a320ca8a6f2c2004ebcb1fa12af2c7684cbcb0a8122f2c5a4cf3cb1e932cf2c222cc3c969e58600927962d1a71e58fa49479611920818b0f2c331483cb0a8d3f72d3fa4bdcb3e033772c22b49dcb2a073b72c2864adcb17ef3372c7fe48dcb0bf93d72c5934b5cb081f3572c5fdc95cb17bd3d325cb96198a52e586a398b962cae42e58ad79f3962e6e5ce58b779b3967ffa4ce59abe9d396d1ca54e58f92993967c2644e5a7f49e396185658e5852d8a81ad1cb0cc52472c5a34e1cb34c32872d8bc4c1cb0a5d2072c3494fecb4d790b6657d9666066f65978193d96775a77658f4195d96151a676586a191d962b7a7b6585de94d92b6cb0a8d35b2c350c96cb5da939b2c76f4a6cb306f0b2658d96198a43658f9a9f596cd8a5d658f3c9b596824a4d6585b49d59617f255658ffc995962bf24565a0b29e5962cc259658f589a596c74a49658ed89c5963f62516584fb98596ecca1f0ea0b2c7ac4fccb0bb12f32c21c4dccb158f2732c303ceccb1fa12b32c7684cccb73a51600519963f7a7a658400969963d626a658546929961a86726585ff949962ffe62658fff909963f427c658ed09719619a26c65854093196122674658f89951961a266465844991196176678658af996196141668658b45921963c9670658465941965e0660658641901963d067fa5855697e963bda6fa58ee693e96179a77a5861a95e963fb267a584d191e961a120af4bdd2c7e84b74b1da135d2c2a04974b091339d2c3344a74b0a3113e058e96100243a585469f6961a865da585ff9b6963f424da58ed09d696150255a5848999696162645a58f899e696192659a586899a6962e2649a584499c696152651a586a998696176641a58b399fa962d165ea58f259ba9615964ea586399da962da656a5846599a963b6646a5a2929ea96a54a5aa5859e9aa962e7a4aa58ac69ca962f1a6b38a952c3574c54b0b9d2152cbc0cf94b64a52e52d3c94d94b1e592652c76dce94b0bb72a52c7bf44a3964a5856291296e14a78a58f7b962963eb268a58f7e92296146216b8b852c350ca14b1fbd3052c3214814b1f053f92c320cbe4b0bc33792c57f4176d4f258be29dc961a865725b59299c962b7a47258fde9ec9617865b258f2287bdad64b1eb12592c2a34e64b0d432992c2ffcc64b0c832192c7a0cfa4b0aad2e92c358cda4b1ded2692c2f0cea4b0bcd2a92c568cca4b492527bc51496149e79258b8796496146269258668822c2924b17c53892c5914a24b08d93092c77643ded412584009f896198a5e2585469b896b98a4e2585309d8962e6e56258f5b998962cc24625b61c9e8968f8a5a258fda9a8962b6e4a258fd09c8963b425225847e988963bc6422585409f096775a5c2584899b09616264c2586499d0962d2654258689990962e26442585499e0963d2658258f259a09618e648258ed99c096111650258641980963f7a402585de9ff163fae5fc58fac9bf162c9a4fc584fc9df163d5a57c5841b99f163c8a0ab8a3e2c2004f78b0cc52de2c2a34d78b6c3925e2c7ed4e78b15b729e2c7e84c78b1da121e2dd0e4fb8b0a812ee2c2ef4db8b091326e2c7c4ceb8b0c932ae2cf174cb8b0d1322e2c224cf38b0a932ce2c2f34d38b0bb324e2c792ce38b08cb28e2c76ccc38b2f0320e2c320cfd8b1efd2f62c2364dd8b08372762c27e4ed8b1fd72b62c33442fb166c58f5891b161a867ac5ada296b16180a6ac5850292b163c0a72c5854394b16152e62c58f2790b167ffa7cc5b6629731614c20c36b662c5864998b0a193a62c2b24a98b0aa93262c7974898b70c53c62c7aecb18b6f453462c2f2c918b1dab3bbc5c316127a50c586ae9831615ba40c585ce9fd162f6e5f458f2c964c2de8b0cc527a2c5a34ee8b1ebb2ba2dd014ce8b0bcb23a2c7f14f68b55e9288256d16968a6b458b2c9d112968b0cc539a2c351ca68b165731a2c56bc868b3ffd3ea2c2984ba8b173736a2c79749a8b45453aa2c3494aa8b777932a2d35e4f6f1454586629e5162d1a594585a19a516143249459abe9c5162cc251458b779851614ba4145b1789f916573e5e458b669b916b8f24e458b919d91610765645861d999163f8a464585e59e9163f965a45842d9a9162bb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8d99719d6362d12558d864f996368e82458da8c69e636169e598d8bf79a636103e498d853b9c636daea168ea8c6c333cc31b0b9f20c6c2004fd1b17b52f46c79dcdd1b098f2746c7c14ed1b1fbd2b46c3344cd1b2d7b2346cb254f51b0d532d46cd4d4d51b1fd92546c344ce51b0b112946c5f24414d628dbb8690a36b61a7c8d85c3972363cba6c8dba4693236eef24598ba46c2d0ca91b1dab3246c7eac891b0bcb3c46c78acb11b1ebb3446c33ec911b093d3846c5c8ca11b1ddd0b575823610b6408d852d9fc3617965f0d86159bc363b564f0dbbbc8f84aee1b0c012b86c5a34ce1b1f492386c301cf61b6e551bee56c3618026b0d84d892c362d1a730d85a194c367ffa630d9abe90c36f01a7d0d8f2e974367c266d0d8615934363ed6750d858d9543614b6650d851d9143612f6790dba0696436a922690da7f492436540e710d9f0194436b332610d9abb9043613ba7e0d8436978361aba6e0d8f26938361432760d8ff4958362e46660d84e09183616f67a0d9971968361a826a0d8654928361796720d8690948362db2620d8aed90836111a7c0d842497036f9a26c0d853c93036baa24740ba06c5a34a81b0a5d3206d23442d99440dbb3a893caf01b0c012c06c3314d01b168d2406c2d0ce01b0a492806c5924c01b0a252006c3494ffeb4d952ffacd78cdfeb0a8727fac361cefeb0d472bfac2f1ccfeb1e8123fac5e04f7eb0d192dfac7964d7eb1e5d25fad31d4e7eb667529fac7e1cc7eb0a5d21fad7bd4fbeb16cd2efac20ecdbeb0c3b26fac28ecebeb0bcb2afac7f2ccbeb0c2b22fac216cf3eb15db2cfac7aecd3eb179b24fac7dece3eb093d28fac5c8cc3eb1ddd20fac2b8cfdeb2eb30b8657bd62d1a6ef585a193bd6caea76f58ff495bd6beea66f5849e91bd613ba7af5843696bd62e466af585bd92bd62ef672f58fbd94bd6179662f58fe590bd618567cf58b55973d616d66cf5850d933d6177674f5868d953d6103664f59ea9913d6195278f58413963d63df268f59279923d6414a70f58449943d6176a60f5856c903d62ea67f759613829e2beeb0b4337bac7aec9eeb15bb3bbac2f2caeeb0c2b33bac26ac8eeb091b3dbac2decb6eb097b35bac5c8c96eb093139bacb6b4a6eb1f0731bac2de486eb6d753ebac209cbaeb17fd0f215b5d649e64d7584da9d5d6112655758ba98ba7acaeb168d22bac59a4f2eb0a6d2cbac79b4d2eb1f0724bac24f4e2eb0b7928bac56ecc2eb0c2b20bac25ecfceb1e432f3ac209cdceb24f3273ac26d4eceb3b4f2b3ac224c2ea566758b48919d62fca7a758bb0969d614326a75af54929d62d1a72759508949d616866275849e909d614ba7c7595cf971d62e466c758eee8591a98eb168d3a3ac2d0ca8eb0b2b323ac5cac88eb0bcb3c3ac30acb0eb083b343ac2dec90eb15bb383acf7f42e4550758fe2957a2c0eb0801203ac2a34ff6b15a12fdad9ad4df6b09a527dac5694ef6b1da52bdac2e94cf6b0d8723dac2e9cf76b09972ddacfff4d76b4d9525dad4ed4e76b74953ada54ed63e6a63b5a4a490ed66afa7db5bcda976d614326db58f2e936d6ab6a75b58b3085cbaab6b0cc532dac5a348b6b614505a15e6d6198a59b58ffc9a6d62bf249b585fc9c6d63ede51b58647986d63bee41b58fde9fad619a25eb58f7e9bad614624eb5841a9dad6166a56b59add857cacd6b0c01235ac26c4f56b0cc52d5ad2354d56b1e41255ac2504e56b0a51295ac7944c56b1ea7215ac2d9cf96b17e72e5ac2604d96b3ffd265ad28d4e96b1f352a5ad82d4c96b0b69225ad02d4f16b1e792c5ac7fe4d16b0bf9245ac305ce16b1f27285ac59848cc960b585308349a816b16193f9ac2864be6b0801379ac33149e6b16613b9ac7e84ae6b1da1339ac219c8e6b0a813d9ac7ed4b66b0913359ac7c4c966b1693399ac305ca66b0d13319ac224c866b1e933e9ac7be4ba6b1e4b369ac232c9a6b088b3a9acbc0caa6b5935329adf8d48a6b17053c9ac7f14b7b1593585469a4d6115a49358b349c4d62c9a51358653984d6177a41358f7e8320afc6b168d2f1ac3574dc6b0a5d271ac7974ec6b16cd2b1ad5054cc6b083b231ac32a4f46b0bcb2d1ac286cd46b0bbb11a8528d6198a72358b46948d616866235b5ea908d61a4a7c358f92970d614c26c358b30930d61a4e74358433950d62c326435850c910d6afaa783586ae960d614ba68358f2e920d62d9a703595cf940d6a82a60358b91900d610767fd5865497f5617966fd5850d93f56177677d5b10a88d42afab168d33eac25b48fab0a6d3deac7c54b7ab7c79049e5af5610024bd586629cf56151a53d58b4698f561a8643d585a19f7563cba5dd59f099b75618564dd5852d9d756147655d58530997562cc245d58fd09e7563b4259d586939a75610ce49d585409c756440651d58f8a98756112a41d584899fb563e265ed58b499bb5617964ed584b29db561a2656d5844999b563d2646d585bd9eb562d9a5ad586a99ab5611964ad584459cb562e4652d5845698b5612da42d585319f3562c9a5cd5850c9b35617864cd58f3c9d3563ff254d58afc9935617f244d5855a9e35610fa58d5a2929a356f4ca1f26a46ac3004e1ab6365286ad8554c1ab1e79206adf554feab0a412faac5904deab3ffd27aac5a34eeab0a612baac7be4ceab0b7923aac23e4f6ab16072daac209cd6ab1f0725aac2c1ce6ab0a1929aac2974c6ab386f21aac59a483817d55b72a9755682aa6d55baaa93556fcaa4d94baaad5244aaab166132aac29848aab59553caada7942c2d59558b469a5569fd24955ba4a9c55614da5155850c824dac2ab0ab53b2a505562cc27e94bf2ada794bcab0a610b0b5b9562dd64e55b4628970aecab16612b2adfa54ccab5a55232ac2a1cf4ab0d47392a56956a4aa6a55854b929562cae725585309ca52a4ab1eb1312ac2a3484ab0b433e2acfff4b8ab7595362ad365498ab1e5d3a2ad5244a8ab4fe9322add25488ab0d5d3c2ac22b4b0ab09dd342ac2d3c90ab17ef382ac5bbca0ab0937302ac29dc80ab) (ReplayFast.packedGroup 6 0x4a9d85bd9ca762e46529d8fb198a76a3c2429dab8e82f5af93b0c012e4ec5a34d93b17a5264ec7e941629749d8b4695276f9da0b42b24ec3004893b168d3c4ec5a44b13b0941344ec2604913b1f81384ed6cb4a13b1e4d304ec3574813b17273f8ed4784be3b0c17378ed5c749e3b0b613b8ec59b43e29571d866299c762ff263eca38ec3004f63b09b12d8ed7474d63b651d258ec7904e63b0941298ec5dc4c63b0cf1218edede4fa3b551d1ea05747618026d1d8520934762c82751d8b2395476cca2714cb28ed52448a3b59993c8ec3574b23b0a5d348ec567c923b0c9f388edf874a23b09a5308ec265c823b2c4127f45f876199e5e1d86629b8762d5e4e1db90e9d8763b2e561d853b99876126e461da7f49e8763cb25a1dbff89a876103e4a1d8bfc9cfb2e43b09b1290ec5a34c43b0b43210edefb4f83b08572e0ed3fa4d83b086d260ec2774e83b0a6d2a0ec5964c83b1723220ec2decf03b32e32c0ec2f2cd03b15db240ec2234e03b0c8d280ec5e24c03b08f5200ed5fb4ffdb0b372ff6c2e7cdfdb1eed27f6c263cefdb15b515c755fb6198a67ed84fc91fb619b21678bdf6c3314b7db17f935f6dcfb497db085727f45cfb62d1a53ed843698fb616fa0c42a1f6db7b4fbdb0b872ef6c5e9cd9196dedaf76937b6180e75ed8f13957b68bda65edbe2c952428bdb0b433cf6ddde4b3db1dab34f6c7eac93db0bcb38f6c78aca3db1ebb30f6c33ec83db25b3049e5fbb61aba0916af76c5a34dddb0b432776d31d4eddb4dad2b76c22b4cddb4f4d2376d39b4f5db17e52d76d9db4d5db50ed2576cf84ce5db0c2b2976c296cc5db64ed2176d5244f9db0c6d2e76c2774d9db0b152676c5c8ce9db0b952a76cd81c16f564ed8543913b61b0e78ed86a3963b6178e68ed8b03923b6104e70edabb68e78aa1db4d953076c2a1c81db0d873fb6c351cbedb0bc737b6c581c9edb08273bb6cd78caedb095928f059db61802476d84d89edb6198a5b6d8b289adb63ca24b6d8f539cdb6174e536d85b398db62fce436d84c09f5b63f025d6d86939b5b6182e4d6d8b7c9d5b6cada556d851294d32cadb168d22b6c5a44f2db3e132cb6c30acd2db0b1b24b6c296ce2db0b6128b6c2ed4c2db1f1520b6d5f54fcdb3b4f2f36c59b4dcdb5f4d2a04539b61686766db036959b62e46666d85bd919b619f67a6d85e5969b63c566a6d854d929b62bb6726d8f5d949b63f56626d849e909b62bba7c6d8b23971b63cce6c6d84d8931b6198a746da436951b665c6646d8446911b61092786d8f52961b6f9a2686d8b829c34290db0cc53836c2924a0db16491ea0581b6198a406d84ee9feb6127a5fad8f5d9beb617964fad8ed59deb615f657adb9d699eb6975a47ad85249eeb62c925bada6ca9aeb6dd523d40a5d6d23445a0173ad84d894eb6198a63ad8bb890eb619e27dadbcd6976b67a826dad8512999429b5b168d3ad6dd1648d5955ad8b26996b6535e45ad8ed4833a2f35b1ea72cd6c2e9cd35b0b6724d6c5f9ce35b0d2728d6c305cc35b086720d6c5be4fd5b17b52f56c799cdd5b1ff52756c7774ed5b09e32b56c5df4cd5b54091da751ab6198a7aad85a196ab62f566aad8add92ab63ef672ad9f0994ab6127a62ad8b9190ab614927cad8b249ed62b95b0c013656c5a34995b0b433a56c5a44a95b5b2d3256c30ac895b17ab3c56c2f6cb15b15bb3456c7dec915b3e133856c24f4a15b17233056c2b8c815b0a5d3f96c5c34be5b16cd3796c2e549e5b083b3b96c2f2cae5b085b3396c2c548e5b08953d96c5c84aa595b2d86009acb62d1a4b2d8b489ccb614b6532d851d98cb6f6f2432d8b669f4b612ca5d2db62c9b4b6112a4d2d8b909d4b6e29a552d85b0994b63d02452d84c09dde2f25b0c012c96c26c4d25b0b692496d4534e25b1e412896c2504c25b0a512096c5944fc5b1e512f16c7a9cdc5b0ba72716c2d9cec5b17e72b16c2604cc5b1f812316cfff4f45b168d2d16c7974d45b55cd2516db734e45b742d2916c9184c45b0b432116c20ecf85b0a3b2e16c2f2cd85b0c2b2616d8854c3c1742d8662950b62d1a642d85a1910b614ba782d8b66960b61076682d861d920b61476702d85e5940b63f96602d8615900b616d67fcd850d97f363d766fcd85dd93f3619d677cd868d95f363ef667cd9f0991f36127a7bcd86ae96f361afa6bcd8b9192f36144a73cd869294f363ec663cd859c90f3610f27dcd8654977361ad21fe8b6e6c33149b9b168d3ae6c7c9498b155cd8662997362d1a45cd84569e7363c9a59cdbb669a7363cf249cd8ffc9c7362bf251cd85fc98736182e41cd86539fb363e4e5ecd85da9bb36769e4ecd8fde99132ed9b0cc52b66d3d34cd9b0c172366c7be4f59b534d2d66c7f14d59b0a252566cf84ce59b0c2b2966c786cc59b0b1b2166c7eecf99b0d7d2e66c2ed4d99b3b4f2666c2ce4e99b0d532a66c234cc99b1f272266c344cf19b1e932c66c7ef4d19b0d0b2466c5d2ce19b0b4b2866cbc0cc19b59352066c320cfe9b177d2fa6c7bf4de9b0c79065353d361686774da5a695d362e46674d85bd91d363ef67b4d85e596d3618566b4d8f5d8f54a969b09dd39a6c5ff4f299534d85a198d36aa9a434d8b919f53613ba5d4d849e9b5363d764d4d85e59d53612365650aaa6c5decca9b1fcb22a6c346caca1794d849e9653667961e42b4a6c7774929b1ff518585c53698b2168ca8a6c3314c29b628d20a6c79e4fc9b1f252f26c7fe4dc9b15f92726c2fe4ec9b25c32b26c7974cc9b3e132326c30acf49b082b2d26c5cacd49b0a5b2526d8134e49b0a872926c351cc49b0bc72126c209cf89b1f072e26c2c1cd89b0bb52626c7ef4e89b0cd12a26c5ac4c89b1efd2226c354cf09b08d32c26c344cd09b1e932426c5d2ce09b0b4b2826cbc0c1905604daa4890136b3327f8d86ae97e362d5e6f8dbbc693e36155e538cbbc6c2a5caf1b165733c6c275c8f1b21c13dc6c245cb71b0bd735c6c7c5c971b17e539c6c7964dae9538d85a198e369fd2438d84ee9f636540e5d8d8b2c9b6362e46)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f0385a193c0e2bb677038f5d95c0e6f861f0cb381c5a348e073211056d5ec0e43fa093cad81c2f2cd607166b062452c0e3d62730386a194c0e16866303a88190c0e12ea7d0386ba9740e1a8e6d038b2b9340eea7a75038b919540e92066503864f9140e198a79038ffa9640eeffa69038fa2922f29207177d3881c7ff49b91510385a19840ecc0641038ecb9f80eea7a5e038b919b80e15de4e038b469d80e3bba56039508824f2cc070cc52301c2d0cf40767fd2d01c79e4d40708252501c5fe4e4071ff92901c5e0cc40774032101c5c8cf807753d2e01c275cd80716172601c2564bcf97403bbfe9500e166e640384ac9100e2b3e780384079600e769e680386a99200e3ea6700386899400e1526600384899000e1a167ffd869997ff6535e6ffd867493ff6475e0ae8bbfec7774affb1ff530ae59ff6198a47fd85469eff61a865bfd85a19aff62ffe4bfda77e9cff62e7a53fd8f9e98ff6178e43fd84eb9f7f619865dfdba9e9b7f62e464dfd8acf9d7f63bba55fd8ffa997f6917a45fd8b449e7f63e8a59fdb0ae9a7f63ffa49fd84279c7f6146251fd974f987f61aa641fd86899fbf62fe65efd8f059bbf62fea0d34a77ec2d0cedfb6f7d2b7ec24f4cdfb1ebb237ec76ecf5fb0bcb2d7ec28acd5fb1dab257ec2e6ce5fb1f5b297ec20ecc5fb0b7b217ec5f6cf9fb17232e7ec5a34d9fb58fd1230533f6180274fd84d8953f613c264fd8af0913f62f0278fd9be08591ab1fb0c01347ec301c91fb0841387eddde4a1fb1de5307ec215c81fb1ff53fbec7c34befb15950b2a5bdf618024f7d86629ddf62d1a577d85a199df62d22477da53e9edf63e925b7d84649adf619924b7d86039cdf61082537d8b2c98df6bcfa437d8b0b9f5f66fba5d7d967e9b5f62dd64d7d99be9d5f6493a557d85e5995f63bba457d8fb19e5f62dc6597d85249a5f61956497d84d59c5f62cd6517d848d985f61922417d8fdc9f9f616620c48af3ec2be4dcfb3b4f273ec354cecfb1f532b3ec344cccfb0a93233ec244cf4fb0d0b2d3ec34ccd4fb29af1257529f61686727dba9e949f67ffa627d8b91909f614c67c7d8eee971f63ec66c7d8b71931f615c6747d8b2c951f62c8e647d84d8911f62d1a787da6ca961f6917a687d8b44921f616e2707d852e941f62d9a607d841d901f618767fbd8f1d97ef69af26fbd85e593ef63f9677bd8f1595ef62e0a67bd8b8d91ef62bb67bbd8b3d96ef619d66bbd868d92ef62c5673bd8f8694ef61aba63bd852190ef611ea7dbd85ce976f6108a6dbd8f5e936f63c7275bd861c956f63cee65bdbcde916f6eb120b36bcdec3004b37b1eb134dec350c937b161938dec7fa4a37b0b2130dec35a4837b0d413f5ec21e4bd7b0b41375ec77449d7b74bd3b5ec2f14ad7b42bd335ec7cc48d7b17513d5ec35c4b57b0cd3355ec7b4c957b0d13395ec7a4ca57b0acb315ec332c40dd42bd84009f2f61aa65cbd9a9a9b2f61a264cbd85888829ae97b27d52a5ecd234c97b0b111a9a512f6100278bd8f89962f63f2668bd8f1082a02917b168d385ece11448c150bd8600982f6136240bd85a19fcf63c825f3d84a09bcf614a24f3d8f289dcf613e2573d8f5399cf6174e473d85b39ecf62fce5b3d8fc09acf62ee24b3d86789ccf610ce533da63a98cf67ffa433db1ee9f4f6ca7a5d3dba9e9b4f62e464d3d8eee8799aea7b168d2a9edd1643ef5653d8662914f62d1a793d85a1964f6127a693d8f5d924f62b76713d8edd944f61796613d8615904f614567e3d8655978f63b566e3d85cd938f63eb6763d841d958f610f6663d85bd918f615f67a3d8b6d968f63d366a3d8bed928f62d9a723d8b91948f63d9a623da61e908f6104a7c3d863a970f62f066c3dae2c98572987b0a8d3a1edef74a87b67dd321eda574887b16593c1ec31d4b07b1ffd341ec329c907b2e9f381ec2de4a07b0d53301ec7d4c807b0d133feec2a4cbfbb1e6737eecb74c9fbb0d0b3beec34ccafbb55ad069359f76198a47ddbf2e87a92f7bb0b432deec5a44d7bb1ee325eec2244e7bb1de529eec2d543ccd63dd8b4690f7616867ddd8f269777685ba6ddda8ae93776127a75dd8f5d957762b7665dd85e591776185679dd85bd9677615f669dd8b6d9277612f671dd8b9194776a5ba61ddaf6e9077619c67edd8521831d2bdbb1e67376ed9ca49dbb4ed13b6ec7fd4adbb0d27336ec305c8dbb3cbd3d6ec278cb5bb16f9356ec329c95bb177d396ed50245d3d52dd866298b76104a50a8a16ed5374f9bb515d2e6ec24f4d9bb09bb266ec7f2ce9bb17bb06be55376168664dd842191376130678dda8ae96376127a68dd8f5d92376137670dd85e5943763f9660dd85bd9037615f67f5d8b0d97d762f766f5d8b9193d7616fa775db3ae95d763dc650a8b3aec33148ebb615d3daecf2f4b6bb1fc535aec329c96bb093939aec2de4a6bb2e9f31aec2b2486bb16593eaec354cbabb1f5336aec344c9abb0a933aaec799caabb30b132aec342c8abb0d333caec349cb2bb29af05745a576198a495d85129c576161a615ca8aec57743ccd615d849e9057654463f2cbf2ed14d419895e5dbc969b9763cba4e5d86629d97687da565d8f3c999763e4a465d84129e9767c265a5d86159a9762e564a5d840d9c9761636525d8fcd9897614b6425d851d9f1763f765c5d84bd9b1768e3a4c5d8bf29d176f93a545db9ce9917612b2445dbdce9e176a0ba585dae569a176132e485d8b2b9c17613ae519ca82ec5a34c0bb08cd202ed9e74ff3b4f9d2fcec351cdf3b0bc73ece53e76e33a779d85b395e762fce649cb3cec361c8f3b0ba738ce5ee76150e5b9d8f539ae76152e4b9db8ce9ae62e73b0d2729cec581cc73b161721cedc6749fd17d9d8600976762d1a6d9d8b489367612b2759da8ce95676119a659d8f2691676933a799d8f40966762f02699db78e993b2933b649d38cedd274a921519d8600986762d1a419d85a19fa76b95a5e9d86039ba763c4e4e9d84209da761a9a569daa4899a761aba469d90d99ea76122e5a9d8aed9aa761796) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4913856295a22e2270a8d2889c350cc2273b4f2089c354cfc270b532f09c234cdc270d132709c5c4cec271e932b09c56cccc270d0b2309c5d2cf42717b32d09c2d2cd427164d2509cbc0ce42754132909c7bf4c42708fd2109c2364f8271ef72e09c2f0cd8271fbd2609c3344e8270c8505ec5504e151a64138b419104e2b9a0c82bc09c2d0cb02715dd3409c24f4902720113809c7aeca02715bb3009c2f2c80270c2b3ff1c2decbfc70a5b37f1d1f8c5a414fe384009df8e151a57e38ad299f8e174a7922a3f1c7fd4f7c71ee52df1d990cd7c73e790f8652f8e3d6273e386a194f8e3cea63e386ba90f8e11be7de38ac79778e181e6de3974f9378e19a275e38fde9c0a2abc70a8d32f1c350c8bc7173d3cf1c22f4b3c7084f34f1dfe0c769d49e38ef082642e3c7168d28f1c7974c3c750bd20f1dcc8cfdc71f4d2f71c2334ddc708ad2771c7934edc760c92b71cfff4cdc774a32371d068cf5c752e3057756b8e198a6ae38afc829e295c717c13971c2344150152e3866790b8ac5c71ee334d150b8e2cb27ce38b239738e9b2a6ce3864f9338e2b3e74e38b469538e168664e3b8b19138e3cf278e3aab19638e2e4668e385bd9238e2ef670e395cf9438e179660e38fe59038e3d767f6385dd97d8e2cf66f63868d93d8e127a776386ae95d8e10da67638f7c91d8e18027b6385cf96d8e9b126b63852192d8e166e736385be94d8e143263638ff490d8e16f27d6384e09758e2c726d6384c79358e1a8275638690831e2aac709dd32b1c24f48ac715bb3cb1c30acb2c7097b34b1d318c92c70af9059b5c58ecb465163a2319858e13ba41638bfe9f98e127a5e638add9b98e18564e6384bd9d98ea4c656639da79998e1aa646638fa99e98e1a265a6385499a98e12264a6386859c98e1a665c62a931c3314c4c708252131c7fe4f8c717f93a015718e98c66c63b53e82cda98c70cc53a31c2da4a8c774053231c7f14bee1446384009e18e1802586386629a18e151a486385a19c18e2e46506395cf9818e1aba4063a2c49fe8e3cee5fa3859b9be8e769e4fa38ffc9de8e1aa657a385a999e8e143247a38ff49ee8e1a265ba38b899ae8e15924ba384e09ce8e122653a3868598e8e2b2643a386a09f68e2c9a5da38be09b68e18ca4da385409d68e2fc255a3846885b02cb470b4322d1d668c4c9d79a3bbb285a0ab34709dd3d815a68e3e8a28e8a4d1c33a4e3470ae928d1c7aa4c3471ec905405068e13627ea3866297a8e16866ea3b75493a8e2bba76a3849e95a8e3d7666a38add91a8e3b767aa385e596a8e18566aa3851592a8e3b5672a385bd94a8e2db662a38bed90a8e2e467ca38ffa9728e71c26ca384049328e3e8a5eb0ba51c26c4a9470cc53251c2d0c89470d873c51d3654b1470aaf3451c57749147093d3851c7aeca1471dbb3051c2f2c81470a2b3f91c76acbe471f5b3791c20ec9e470b7b3b91c5f6cae4717233391c7fd48e471f0d3d91ce384b64708093591c7d14964737a13bfe5cc8e10025323854698c8e16864323bb119f48e134a5d238ed29b48e174a4d2386c39d48e132e5523ba9e9948ece064523b49185c8af2471f6f2c91d1a243bed692385579248e8a0671238bbe9448e18ea61238ffe9048e191e7e23974f9788e14626e2386a99388e6b760b34bb11c3004ac47168d3311c2d0c8c4772433d11c5e94b4471fa53511c219494470b873911c793ca44715af3111c2dbc84470b813e11c3104b8471f2f3611d250c9847337d3a11c5c8ca8470b7b3211c5dec88470cfb3c11c2f2cb0471fcb3411c78ac90470b2b3811c2d6ca0471ebb3011c2aac804708db3fe1c5aecbf871fab37e1c24f49f870d5d3be1c2b74af870b9d33e1c31dc8f871e5926e15ef0e56fa0d70ade1c334cd78716d325e1c7b4ce7870d1329e1c224cc7871e9321e1c792cfb87170b2ee1c332cdb8727831d035370e2d2275c38bb09570e998665c39da79170e1aa679c385a99670e2ea669c386899270e2e2671c384499470e2d5e61c384899070e19a67ec385e997b0e2e966ec38ae993b0e196676c399c195b0ed58666c38b4491b0e101a7ac39a9a96b0e12221e54b561c7ac4958709b13961c5a44a58708913161c202485871e553e61c3024b9871df53661c926c1ae14cc38f589d30e136254c38f3c9930e2d8a44c384e29e30e15f258c38f1b9a30e143248c38b0c9c30e155250c385649830e3fba40c3a5a19fd0e10125f4386049bd0e3dea4f438fca9dd0e3bc257438b4c99d0e1166474386899ed0e19a65b438b599ad0e55c60d70a5a1c5a24e687080d29a1c7954c687091121a1c3164fa8733352ea1c5accda871eb326a1c224cea870d132aa1c5c4cca871f1322a1c7e4cf2870a532ca1c2b4cd287343304c85250ecc8616aeb8a1c26c4a2870cc530a1c24f48287615d3f21c7aecbc8769053721c30349c870bcb3b21c2614ac871dab04045990e3bba46438ffa9e90e127a5a438b2a9a90e3d764a4385e587d6ae4871eb12921c350cc4870b432121d2e0cf8870a052e21c5814d8870a872621c2a5ce887753d2a21d9c0cc88717232221d1964f0870d2f2c21d9e0cd0870ccf2421d140ce087177d2821c7ff4c0871f0f2021cba7cff070a312fc1c354cdf0739c10b5c53e0e18627783846895e0e1a262c00b3c1c2de48f071f0f3dc1c7ff4b707450306675ae0e3bba0ccea5c1c3004e7070cc529c1c5a34c7070b4321c1d2c0cfb0748832ec1ccdf4db07172326c1c2deceb07177b2ac1dd4f4cb070bcb22c1c7f2cf30708c92cc1c3324d307165724c1c275ce3071d9728c1c2f5cc3070b2b20c1c346cfd072ddd2f41c3574dd0709592741c5be4ed071eed2b41c2e74cd0709172341c8fccf507300b2d41c224cd5073a2b2541c794ce5070ab32941c26ccc5071e732141c232cf9072f032e41c5a0cd907177d2641cca0ce9070c452a41c2b14c9070a452241cf28cf1071f172c41c2c5cd10709f90fdc5220ea10670838eee9ec0aa10708573041d9c0c18e940839ea78352afe07300b2f81c224c6669) (ReplayFast.packedGroup 6 0x740b9da79502e2ea6640b84499102e49e6207ebc05c26c4b01765f33405c3574901746993805c26dca01763f33005c223480170c8d3ff9c7bd4bfe747f337f9c20249fe708493bf9d57ccafe70a9b33f9df7cc2d3547f38ed59efce2f565bf385e59afce18564bf38b759cfce10b653f384159ca82c7e715db21f9c2f6cfbe70bcb2ef9c30acdbe71dcb26f9c27acebe70a5b3950557ce91e60cc4b2f9c26c48be70cc53cf9c34fcb3e7729934f9cc78c93e7300d38f9c59eca3e7097b30f9c2f2c83e70c2b3f79c76acbde7169b3779c2f6c9de71ea53b79c3234ade70849147159bce136246f386629ebce194a5af38b929abce2eb24af385ac9cbce136e52f3857b98bcea3c242f3869f9f3ce3f6a5cf398069b3ce14864cf38b3d9d3ce12f654f385e5993ce185644f38ed59e3ce17b658f386469a3ce3dea223ea479c7a94e1e71705322c543ce1aba60f39d7982bda81e70ca526ca5fdce14325f738f2e956d2dee708ad284953dce2d1a77738b6695dce115a4dd2b3b9c25942d9947739d79829daf6e717e1064c56dce3d626b7386a192dce3cea737384ba94dce1aea63738f2390dce10be7d7386af975ce17626d738438915ca9ae70a8d3ab9c244caae70d0b32b9daf4c2c99457385469e5cedf66597385de9a5cec56649738b269c5ce7a865173b639985ce1a2641738bf9999cafce75e5d2f39cd104dce70a3b2739c8e04ece70c2b2b39c5eaceef166738546919ce15fa7a73869a969ce18626a738f1a929ce580272738ad6949ce11a262738674909ce2d627c738699971ce15261f52b639c200498e70a8d3a39c354ca8e716333239c5ac488e70ce93c39c2344b0e709ad3439c56b490e70ba93839c2a04a0e70b133039c5c4c80e71ff30f1a5fece3e725fb386158786adf671fff27d9d0eccef670aed2bd9cf50ccf671eed23d9c342cf7670d132dd9c354cd7670d7325d9c57cce76716b129d9c5f54c76708d10f3250ecea3667db3a559976ce15d26db38b19936ce3c6675b38699956ce1a2665b38b89916ce152679b38ef9966ce3ea669b38fea926ce156271b38468940a2a3670a8d30d9d5acc83670d133f59c5fccbd670afd3759c78d49d677dd33b59c56b4810556b3854699ace2c6646b38f259eace19d25ab384d69f74ad56771e32f2e52ace151a72b3b65994ace2c9a62b3868590acec0527cb38689972ce11a238d8b659c2a349967082d3a59c2f24a96717d53259c57cc89671df33c59c344cb16717133459cb00491670b533859c30c4156150b38546982ce9b2640b3a6e99fcce3ede5f338adb9bcce127e4f339da79dcce1aa6573385a999cce2ea647338fa99ecce1a265b338b899acce11264b3385499ccce12265333866998cce1a1643338ac99f4ce3be65d338b059b4ce3ce64d3386999d4ce2c9a5533a5e9994ce495e453384009e4ce151a593386a19a4ce2ffe49338fff9c4ce179a51338ee6984ce3ed241338f549f8ce8c665e3385409b8ce11a24e338b609d8ce186a563385f0998ce15460af4a319c2004f4671eb12d19c350cd46717ff2519c7ffce4671ea92919c2a04c46708d12119c5b04f8670c352e19c2424d8670d712619c2bd4e86709452de9550ce100264338f58910ce151a783386a1960ce2ffe68338fff920ced7a6703385e6940ce3b9a60338fb4900ce2b527fd3854097f4e11a26fd38b6093f4e186a77d3848495f4e1ae267d3857a91f4e2c8a7bd3855196f4e134617c4b5e9d4f4c10014bd385469cf4e2b9a6388a9e9c33a4c7a70ae921e9c56a46e5d7dd386419774e15066dd392a18f50a9ba71eb13ae9c2a34aba70d4332e9c2ffc8ba717ff3ce9c7ffcb3a75cd334e9c293493a70b3d38e9c7cf4a3a7158d30e9c7d0c83a73b4f3f69c2d4cbda717533769c5c4c9da708933b69c2dccada71df33369c582c8da71e533d69c27ccb5a752d33569c7f5495a70af53969c242444a552d38bff98b4e3ffe42d38ba89f34e11a27208ae69c2004d9a70a8d2669d4e4ce9a715a52a69c7694c9a70ba52269c7804f1a70b012c69d3f8cd1a740d32469c5d4ce1a708932869c93ccc1a70d5d043b5034e3d627f53866297d4e1a866f5385ff93d4e2ffe77538fff95d4e5d3e6753855891d4e2d627b53864796d4e3ba26b538fe892d4e2ea2735384fc94d4e5802635386b890d4e1a267d5385699754e3da66d5385299354e2ce675538f799554e2be6655385059154e3c9679538b899654e3d2669538ff99254e1996715397819454ee4a661538ade9054e17867e53847e9794e3c6a6e5385579394e2eaa76538efa9594e2bba66538f729194e2b227a53849e9694e12226a538f5d9294e94860b54b929c3314a4a7168d3129c350c84a717ff3e29c7ffcb8a70c833629c5f5498a7177d3a29c2bd4a8a71f233229c268c88a717c53c29c3114b0a76a293429da41490a71ea53829c24f4a0a70a9b3029c29b480a70bcb10b65fe4e769e5f9386a99be4e11a64f93aa049de4e1a2657938f4999e4e1a1647938ba59ee4e16965b939ea19ae4e5e067764a5c9c3314e72709f9124754e4e769e63938ba990e4e99267d9384499764e49e66d9386ae85f5a9b271eb13ac9c2a34ab270d4332c9c5ffc8b271fff3cc9c593cb3270a2f34c9c76c493271fb138c9c230ca3270c3730c9c34bc83274c933f49c2ac4bd2716b13749c30c49d2708d13b49d80a4ad272c013349c59348d273d433d49c344cb5270bbd3549c58cc952715f33949c282ca5271e4b3149c2a0c85270ae93e49c2bd4b9270a353649c20b42fa94c9386a99d24e3ea6549386899924e1526449384899e24e1a16589386999a24e7a8624aea449c28ace1271e9b0f525424e3d62609386629024e1a867f139abe97c4e65626f13b17893c4e3cf2771385fc95c4e2bf26713a5f191c4e9fc67b13bc0996c4eba266b13850292c4e2c0a73138f8794c4e1a5e6313974f90c4e14627d138f7e97e0aba274d133689dc44c173d4d1385469d44e1a865513859e9944e117a451386879e44eabc659139da79a44e19a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73eb854d94fae3d3663eb85e590fae14567deb841d977ae3b766deb849e937ae14ba75eb8b66957ae2bba0aceb2f5dbaac8bd71daf3cf5c5964b3d71ef924f55a7ae2bba3710a4f5c2004e3d71eb128f5c26c4c3d70cc520f5c5a34fdd70b432f75c5ed4ddd76ab32775c59d4edd70b752b75c5dd4cdd71f752375c795cf5d709af2d75c23c4d5d71ef12575c208ce5d70a9f2975c3574c5d70d772175d5eacf9d71f372e75cc2c4d9d715dd2675d5fa4e9d70d252a75c2974c9d716cd2275c20ecf1d70c3b2c75c78ecd1d70bcb2475c7f2ce1d71e2b2875c7cacc1d716eb2075c286cfed7159b2fb5c2d6cded70bbb27b5c2aaceed708db2bb5c58acced7696b23b5c283cf6d71f052db5dd9acd6d72f0325b5c5d2ce6d708cb29b5c332cc6d70d1321b5c224cfad71e932eb5c354cdad71f1326b5c7b4cead716b12ab5c2ac4cad71f5122b5c2d44f2d70a812cb5c2f441ae1696b8600925ae2d22716bb0b5945ae2d0222fcb0b5c300482d70d413f35c34a4bcd716193735c35f49cd71ec10f9c5d9ae1802566b8f58999ae2d22466bb8359e9ae2d025a6b85a09a9ae11224a6b91b59c9ae3caa526b93c1989ae3eca426bb2359f1ae11265c6b8b699b1ae3ce64c6b8be29d1ae128a546ba15e903c2c8d717532235c33ccf0d7094b2c35c5ac4d0d70a152435c2f543d05706b8b4888bf2a0d717650fca581ae2d22406b84489feae3bca1e54afd5c3004df570a6927d5c2864ef570d21053c55eae3dda67ab91f991eae60167bab844996eae3ca66bab855992eae136673ab8f3994eae119663ab978190eae3d627dab86a1976ae74566dab8b41936ae3d0675ab9941956ae158a65ab84a2916ae1a8a79ab86b8966ae666a69ab85e1926ae3fc271ab8acc8d8baa3571f2d0b66586aeed5641ab8f779faae3bde5eab8ba79baaed5664eab8f9a97972ed571eb12b55c350ccd5778ab2355c59d4f5571e752d55c25d4d5570d752555c595ce5571ecf2955c7abcc55715af2155c317cf9570bb12e55c21c4d9575e5d2655db72ce9571f352a55c5cdcc95716592255c2be48ae578ab8b2c962ae3df268abab95922ae2d2e70ab84cb942ae3cae60ab846b902aebcba7f2b8f9a97cae769e6f2b8ba993cae1126772b92799fbb2ae575d2b3395c26948e570d4f3d95c76bcb6570a6f3595d797496571f353995ced3ca65717533195c224c86570d5d3e95c93cc18ed5d2bace59b4aeca564d2b84a79d4ae135e552b84379b72aca5709b12295c2d0cf2575bcb2c95c2414d2570d052495c2c14e2571fcf2895c308cc2574e2b2095c7cd4fc573b4f2f15c5d4cdc5708932425538ae8f96762b849e958ae14ba522ab315c20ec8c571e3b3d15c2f2cb4571e2b3515c5bac9457085b3915c58ace541522b8400988ae2d1a422b85da9f0ae90965c2b84499b0ae3e264c2b8ba99d0ae2d62542b8558990ae12a2442b86689e0ae11a2582b8ee89a0ae2bee482b85409c0ae9496502b8418980ae3f96402b84479ff2e3dd65fcb868d9bf2e18b64fcb843c9df2ee54257cb843699f2e7606162aa3e5c7aecf7977df30add56f2e13626bcb85a192f2e6dc673cbb6e594f2e16ea63cb8bba90f2ebb967dcbb1f985c32bb971f3528255b72e9b2a4dcb9ffe9d72e49be55cb9abe9972e678245cb8f2e9e72e3dd255b4ace5d7d2cd39752cb24e5d072ce39761cb28e5cdb8cf59561cbada587cda839709b13f65c2d0cbd9709053765c34149d970b053b65c308cad9734a33365c28dc8d971f352ea55eb2ebcba5acb8f9a94e4ad5973b4f2565df64c2ea572cb927985f5aa5970a8d3165c253c859709af3e65c21bcb9971f8d3665d797499971f353a65d632ca9971ebb3265c2f2c8997083b3c65c29749ee558cb85a19a32e127a48cb852e9c32e3cba50cba6e99832eea7a40cb8b919fd2e3bba0aaeafa5c3314de970a2527a5c3494ee975c4b2ba5cdb8cce97584b23a5d112cf6974b4b2da5c3574d6973af306bb52d2e1362734b85a194d2ebcba634b858290d2e18467d4b85da9752e10026d4b8f589352ebf26754b8b589552e1562654b84a89152e11a2794b8ba89652e19a2694b8ee89252e2bee714ba5259452e3f96614b868d9052e1aba7e4b8fdb9792e47e66e4b91b59392e1ae2764b9ea19592e2fa2664b85e89192e111e7a4b85409692e10f26a4b8bbe8eeb29497168d3925c586ca49717bb3125c24e484970b393e25c5cb41af95c4b8f9a9b12ea8964c4b84379d12eff260ab6aa25d612cc8977f932225c253cf09709af26ca5612e146e684b8f9b9365290970d5d3825c93cc3f6d504b9da79812e2ea6404b84499fe2e1aba5f8b9279835dadf170cc527c5c5a34ef170b432bc5c2ffccf170ccd23c5c2b34f7170cbd2dc5c2af4d717092325c5c348ce71717c729c5c7f9cc717162f21c5c2d7cfb17174d2ec5c58fcdb171fef26c5d9bcceb174e8b2ac5c7c94cb17777922c5c76acf3170bcb2cc5c59ecd3170d5d24c5c290ce3170af728c5c34fcc3171ef920c5dba2cfd1747f32f45c7cd488196e8ba879826da9d170c013b45c26c4ad17420b3345c79e48d17508b3d45c34fcb5171fb53545c310c9517167b3945c25eca5170d7b3145c2f2c85170c2b3e45c28acb9171dab3645c2e6c99170bdb3a45c596ca917088d3245c323489171ef53c45c2e54b11708093445c225491170b153845c20345c75508b84009822e3d62408b86629fc2e176a5f0bb1859bc2e136e4f0bafc99dc2e2d62570b855899c2e11a2470b8ba89ec2e19a25b0b85879ac2e13f24b0b86279cc2e2fa2530b84188c202c6170cc52185c2da4fa170bf92e85c57e4da170b0f2685c3574ea170af72a85c2e74ca171f052285c2ed4f2170cd12c85c7ef4d21716b12485c354ce2170b532885c5d4cc2171f532085c234cfc170d132f05c5c4cdc1708932705c2a4cec171e932b05c334ccc1715b32305c5d2cf41717b32d05c5b2cd4171e732505c262ce4170b4b2905cbc0cc4176b250be25082ef0167c0b8f9a9702e3f6a6c0b869f9302e3df2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66fb8f5d91bee17967afb8ee596bee19566afb86a092bee168272fba17d94bee2e9e62fb9958956ea85f70acf3e7dce414b9f71df52ded5b3ee18024cfb8b489d3eeabd654fb849e993ee502244fb9cf29e3ee3d7658fb8add9a3ee159248fb85e59c3ee185650fb8ee5983ee3b5640fb848d9fdee2e565f7b84f59bdee67824f7b850c9ddee9db6577b8ba799dee2ec2477b86909edee12425b7b8b909adee2f724b7b84479cdee148a537b9ea098dee16aa437b8efa9f5ee3d6a5d7baded9b5ee5d3e4d7b8bf09d5ee16a6557b8532995ee11a22e8ea2bdc5a34f2f716912cbdc5684d2f7166124bdc5d3ce2f777bb28bdc79a4c2f709e520bdc2864fcf716eb2f3dc27acdcf70bcb273dc30acecf70d2b2b3dc32acccf709ab233dc246cf4f715bb2d3dc24f4d4f715dd253dc21b4e4f70a91293dc7ee4c4f70d3104d0509ee13627c7b85a1971ee2ffe6c7baf9d931ee16ea747b8bba951ee3eea647b84a3911ee1ace787b852b961ee2d9e687b8fcf921ee14be707bb75d941ee2b42607b9308901eeef767fbb8f3497eee14326fbb84f593eee18565cbabbddc3004af77168d33ddd56ec8f770a193dddc5bacb77709eb35ddc77ac97770bcb39ddc30aca7771e2b31ddc772c877715bb3eddc796cbb770d4136ddc24f49b770d653addc31b42e2955bb8600996ee2d1a45bb85369e6ee12da59bb849e9a6ee3d7649bb8add9c6ee179651bb8615986ee3b9641bb852d9faee1a825ebb86b285c52dd7746bb275dc7bbced7766bb2b5dc7ed4fb9566bbb4cd8337a8d77168d3d5dc5f94b5775cbb355dc30ac957709eb395ddb2eca5770a6d315dc25b4857728113e5dc5954153d5cbb8add9aba2d9770c01265dc5a44e9770a192a5dd3b6cc97748bb225dc3504f17717612c5dc772cd1770bcb0595522ee180270bb8b90942ee124260bba574902ee50227f3b85aa82a7abe770cc5379dd83249e774c753b9dcfff4ae7762f1339dddb6c8e77523b3d9dc2894b6775a3b359dc7fa496770a19399dc2b24a67715a1319dd24ec8677553b3e9dc5ffcba770957369ddd0149a77093d3a9dc57743f2d553b8bff994eeac76453b8fb39e4eee80a593b849e9a4ee2bba1666a49dc2004e2771eb1289dc2b84c2771ee1209dc781cfc771e592f1dca1f4dc770c99271dc594cec7717130659558eefbb6663bb755918eee80a7a3ba168824f2b477168d351dc29b49477093d391ddd01495b5523b8662988ee2ffe423b8f529f0ee9b2a5c3b8ba39b0ee3ece4c3b84ab9d0ee139e543b85d7990ee2f3e443b85bb9e0ee13de583b8f2c9a0ee2cc2483b86009c0ee2d1a503b8bff980eefbb6403b8b349ff6e14da5fdb8f369bf6e3cd24fdb8ec79df6ec2ba57db86a099f6e148a47db8efa9ef6e16825bdb8f5a9af6e5d3e4bdb85189cf6e1aa653dba15e98f6e1a2643db8b888fa3afbb70c012eedc2d0cdbb717ff26edc5a44ebb70a192aedd3b6ccbb7176122edc5c84f3b7169f2cedc5774d3b7093d24edca044e3b71ebb28edd056cc3b70bcb20edc24ecfdb70b7b2f6dc35b4ddb708e30b9153b6e444a0c00bb6dc2d0cadb70a9b336dc7a6c8db70bcb3d6dc28acb5b70b7b356dc76ec58794adb86009cb6e198a52db851298b6eeab642db86a09f36ea1b65cdb91129b36e13624cdb86629d36e2d1a54db85a19936e573e44db85369e36e2e4658db849e9a36e3e8a48db8f5d9c36e492e0808a86dc26c4c1b717ff206dc2dc4feb70c112fadc5a7cdeb70b4327adc5a44eeb715dd2badc24f4ceb7281123adc7aecf6b709bb2dadc2f2cd6b71fcb25adc32ace6b70b7b29adc31acc6b7172321adc7b8cfab708912eadc3554dab7390526adc56546651755b85a19556e2ffe655b8f349156e1432795b8b4f9656e2bba695b849e9256e5022715b9f589456e3d76615b8f718f43282b717ff3f2dc79a4bcb70a19372dc5a7c9cb715dd1f585d96eea7a705aab2dcfac4ccb72305050c5196e3dda7a5b8b549696e695a6a5b8b199296e1a66725b91279496e1a26625b85499096e2dfa745abe2dc34841a815c5b96bd8583ad8b70d13262dc2a4ce8b7174b2a2dc352c6a9d645b84249116e3f120b54bc2dc3004b0b71de5342dc5c8490b71ea1050c5c16e2d1a505bab019816e1686405b8b718b482ff371eb12fcdda66cdf37097127cdc2014ef370a972bcdc793ccf3716cf23cdc2f3cf7374d952dcddbaacd7375e5d25cdc5f94e7376dcb29cdc7cd4c737165921cdc7be4fb37759b2ecdc5a34db3708ad26cdc7934a165759b85a19566eea7a659b8f2e9166e2e46799bb5c19666eac06168cb4cdc7ac493370a8d38cdc350ca3370bff30cdc5ffc83371fff3f4ddf26cbd370a4d374dc2cf49d371f3d3b4dc5b0cad371e2f334dc5d7c8d37083f3d4dc5634b5371f43354ddbaac95375e5d394dc5f94a5371f35314dc596485371ef920e95f26ec3565c9b8bf29b26e6dc6549aa64dc20346d41749b849082552a93709b1324dc2d0c893765eb3c4dc2414b1370d05344dc2c1491371697384dc253ca1370d4f304dc7b3c81371f713f8dc5bc4be370c23378dc5964e6354f1b8b469dc6e64220a9aab8dc3314ce370acf238dc5774f637093d2d8dcf354d6371dbb258dc2c349125731badf594c6e3df2631b8bda90c6e159e7d1bbb0d9746e2bba6d1b849e9346e3d76751b8add9546e1796651b86159146e1356791b848d9646e13d6691baa259246e8236711b84479446e3dfa611b90778ba7a82370c013f0dc59a4bc3717b9370dc28649c370d2104985d86ef436561baea5828dacc375fab230dc24c410f17a1ba60d9686e2bee6a1b8fde9286e5af6721b86a99486e11a6621b86899086e3d267c1b86859706e2e966c1b85a59b70a98370a5d3a0dc5a34a83716cd320dc20ec88370bcb3c0dc5aacb0370a1b340dc2eec90370d7d23f55c06e3e0a501b8fde9806e5af6401bade19ffae1aa65feb85a99bfae2ea64feb86899dfae2e2657eb844999fae12265e00a3f5c8294f7d70d29069c56fae198a6beb8b4692fae3d4a) (ReplayFast.packedGroup 6 0x6f678b4293d9e9ace7767b9b395d9ed90e67678fb491d9e15627b67849996d9e11266b6784f992d9e3fa22c72b9b3c2004a6cf1ea931b3c2a0486cf17e13eb3c5a64bacf0cb336b3dca24769d4d6784009d59e2ca655678f299959e2e26456784499e59e1966596784999f022d2cf168d24b3c2d0ce2cf17ff28b3c3574c2cf0a5d20b3c7974fccf0b772f33c5b34dccf083b2733c28ececcf0bcb2b33c30accccf1ebb2333c7decf4cf74672d33c5c8cd4cf5c672533c8dbc1279726784009499e5816626786749099e11167c678f5493a1ab8cf17ff3633c7c7498cf3af30eef5d19e198a5467a2a382d0ac8cf17ff2233d3e9cec21786784009619e19a668678b699219eb28e706786899419e112660678b199019e2e167fa794d797e9e56da6fa78b10833a29f4f08013bd3c2a34af4f742733d3d869c8f4f0ae93dd3ca6bcb74f0d0b35d3c2c2c974f170b39d3c222ca74f0d1331d3c5c4c874f08933ed3c7a4cbb4f0a5336d3c59cc9b4f1eb33ad3c7e2cab4f16d332d3c5a4c8b4f08013cd3c7ac4b34f62c734d3cde4c934f0a8138d3c2a14a34f17e13de15869e151a41a78b199fa9e3c665ea784999ba9e1a264ea78b899da9e112656a7848999a9e19a671c6a353c5f84ef8d7aa78bff96a9e115a6aa7ae5392a9e17da72a78bf694a9e3bbe62a784f790a9eaf567ca78bff9d842b94f17ff3653d281c994f4e273a53c5f94a94f76113253c2004894f3b4f3c53c354cb14f17533453db21c914f0d133853c224ca14f1ea93053c244c814f0cd33f93c794cbe4f09f33793cb1cc9e4f3b7d05405dc9e17fe57278bff99c9e3ffe4727a1939ec9e3ed25b2784999ac9e11264b278f299cc9e13e653279f298b1cac64f0bd10f1050c9e10027d2785469749e19a66d278b699349e1a26752784499549e14a665278b199149e116679278f899649e2e16692785749249e3ed271278b269449e139a61278f549049e15027e278bf09789ef6e66e2784cc826429c4f17ff3b13c27bcac4f0d5d3313c2ddc8c4f4c473d13c2004b44f0cc53513c2a34944f17ff3913da31ca44f4ec73113c2a94844f17253e13dda1cb84f57ab3613c777c984f57c73a13c2724a84f1ec93213c5934884f0d0b3c13c2c2cb04f170b3413c222c904f0d133813c5c4ca04f08933013c7a4c804f0a533fe3c59ccbf8f1eb337e3c7e2c9f8f16933be3d8b1c150157c78bff99f1eeb8e47c785749ef1e3ed25bc79bc99af1e15524bc78b549cf1e3e0a53c78ec798f1e2c1e43c784019f71e70de5dc786b69b71e2cf64dc785e5824eaeb8f0a8d2ae3c58cccb8f1e3322e3c24ccf38f0d132ce3c5c4cd38f089324e3c244ce38f16b328e3c342cc38f178b20e3c564cfd8f1e532f63c79ccdd8f76c70b2653b1ee50e7086bb63c2004ad8f1eb13363d8b1c8d8f0a813d63c5f84b58f16653563c5b04958f09913963c5c44a58f0ad106b858b1e1a8642c785ff9f31e3d525cc7950e9b31e16224cc784a29d31e132254c7862c9931e173244c7858c9e31e3dba58c78b3185f12d18f0cc52463c5a34e18f0b432863c5ffcc18f166d2063dd91cfe8f1ddf2fa3c284cde8f670727a3c5c94ee8f1e432ba3c59ecce8f0bcb23a3c2decf68f1e5d2da3c5c8cd68f0a6325a3da11ce68f080129a3c2a34c68f624721a3c2724fa8f1ec92ea3c5934da8f088b26a3c7a4cea8f16932aa3c2a04ca8f1ea93cc35151e102679478bf185c8ab28f0a8d34a3c334c928f16d338a3c344ca28f089330a3c58cc828f1f733f23c5c2cbc8f164d3723ca6bc9c8f558905745d91e1a8656478f769991e6016464792a79e91e11265a4784659a91e5e064a478b419c91e3d065247847e88fa2c48f0d432123c2ba4f88f29af2e23cde4cd88f72070b855311e198a74478bff9511e950e644785ac9111e16ee7847acc49611eed0e6b86b423c2a34908f0d433823c58cca08f1e333023c344c808f17133fc3c342cbf0f174b37c3c322c9f0f164d3bc3ca6bcaf0f0bc333c3c27248f0f0c653dc3c21f4b70f179d06165ae1e2d624b8785589ce1e100253878f5898e1e151a438784689f61e2ea25d8791b59b61e1ae24d878b269d61e535e558785e89961e139245879a6d82ba2f30f0ce92cc3c7da4d30f29af24c3c2c2ce30f170b28c3c222cc30f171320c3c224cfd0f1e932f43c5e4cdd0f1693101953a1e42060a80bb43c334cad0f16d33343c344c8d0f08933d43c58ccb50f170b3543ca6bc58154a87ba349ca1e198a52878bff98a1e142642878eef9f21e1aba5c87abd582ddad90f0a8d2643c354ce90f1f532a43c344cc90f0a932243c342cf10f0d332c43c5934d10f0ce92443c2f343ed170878bff9421e2fca6087ba349021ea60e7f07b38397c1e3bbe6f0786ae93c1e2ffe770785bb95c1e2d6a57aab383c33148e0f17ff3d83d641cba0d5b0786629ac1e3d4a4b0784629cc1ec8b609b0a983c5ffcc60f1e792183c5be4fa0f1ddf2e83c79749e996d078ef19341e19fa1682ba83c3314aa0f17053283c78948a0f0d25283a5e41e535e0ce8ac83c5fe4d20f1df92483c583ce20f1d8f2883dd81c5af561078b589041e15627e0785a89781e3ea26e078be89381e10623180bb03c354cac0f1f533303c344c8c0f0a933d03c342cb40f0d333503ca6bc9ae54a078bff9f982e40f08932903c5a14c40f08cb05e15081e16867c07842d9701e14b66c0785e59301e1856740785bd9501e2b762c3cb203c2984140d44078530832daf00f1f352c03c7ed4d00f08172403c2be4e00f5f930f985401e1362600786629001e16867ffba6ca97fee2e466ffbb17187a929ff715dd3bfdc24f4aff71ebb33fdc2f2c8ff70cab3dfdc7d6c6e215bfb8f9a8ed3ad7f7699b059752fee180273fb84d894fee2d1a63fb85a190fee84f67dfb8ff8977ee100a6dfb8682937ee160a75fb8643957ee2d4e65fb864b917ee129e79fb8f67967ee3ee269fb8b78927ee2cb271fb8fdb947ee8af661fbb67d907ee2cd27efb853697bee3cd26efb844793bee127a76fb940895bee148a)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4177aecb9f9de7ffa5e77a5db9b9de13de4e778f7c9d9ded76e56779d79999de116e46779abe9e9de49be5a7799e09a9dec5e24a7795cf9c9de2d9a5277bb2d989de2e464277841d9f1de18765c778b1d9b1decc564c7785e59d1de3f9654778515991de3e6a44778f5d9e1de19d65877868d9a1de18364877849e9c1de3ec650779279981de112640778f899fede2ea65fb785589bede2d624fb78ee89dede95c657b7860099ede1a8247b786b49eede1a525bb7866c821e2d76f65a92eeb52ede2d1a73b78bff94edeedae63b78bff90ede115a7db7ba83976de97f66db7845b936de3cc27086badbc56d4bec955b78662996de142645b7b15b9e6de2b4259b78bff9a6de453e49b78bff9c6de2daa51b78f8e986defd6e41b78530822dafd6f0cc52f5bc5a34dd6f17ff275bc5d64ed6f1ff92b5bcd5f4cd6f3ffd235bc2974f56f0a192d5bd8bc4d56f2b9f26eb52ade100272b7863094ade2f420a80b15bc5ffc856f41373e5bc2db4b96f0bed365bc7c74996f089d3a5bc27bca96f08b7325bc2564896f0a8d3c5bdd4dcb16f1e8d345bc2be4916f09a9385bc33a4a16f1633305bc78cc816f09333f9bc344cbe6f1713379bc224c9e6f09133b9bc2e4cae6f0cd3339bc32cc8e6f1d8b3d9bc794cb66f1e73359bc2004966f17ff399bc3574a66f0b77319bda25c866f0a813e9bc2c44ba6f0ae5369bc78849a6f1631199a5d4de15f255378bff994de2d3e4537846a9c85af26f17112c9bc2c4474f969378400924de2c2a71378f0a944de10426137846082a02826f0cc53f1bc5ffcbc6f4837371bc79e49c6f6a373b1bc5d64ac6f396f331bc29748c6f5dd73d1bdd41cc72d5a37a76d83502d46f17ff251bc2be4116d72378600948de2d22623786a0908de11227c378ef2970de18226c3784aa930de2b2a0a88ba1bc3314a86f75070f52590de1002443784899e0de2d66583799a182a02d06f0a7d061a520de198a70378bff940ded5ae603784f7900de2daa7fd7baeb97f5e2e4a6fd78efc93f5e2ff277d78ffc95f5e3b1e67d78b0791f5e116e7bd784ac96f5e2ffe6bd786ae92f5e14ba73d785bb94f5e2d9263d7aeeb90f5e115a7dd78b549dc9abbaf168d36ebc5ffcedad4dd7b36b85b32ebaf17ff2aebdc75ccbaf08b722ebc2564f3af69d72cebc2ad4f54d69d7855a9275ef7ce7ee6b8ebc3314a3af168d30ebc5ffc83af17593f6bcd5f4bdaf3ffd376bc29749daf62f13b6bc5b34adaf753d336bc20ec8daf0bcb3d6bc7aecb5af57170b4f5ab5e2fca4ad78b2c9cb5e2ffe52d7a52b98b5e116e42d7a0ab9f35ea6ae5cd79cb79b35e198a4cd78bff9d35ece0654d7ba9e9935ebeae44d78efc9e35e2ff258d78ec79a35e2c1e48d796bd9c35e3ea650d7bb039835e152640d784769fd5e3b522d4eafabc5ffcdeaf169f27abc5a34eeaf57172babc7aecceaf0bcb23abc20ecf6af16cd2dabc7b34d6af087525abd285ce6af08ed2f4b54d5e198a63578bff90d5e2e4a7d5785ac9755e16ee6d57acc49355eed0e75578b4f9555e11aa6557b8ab9155e3e6a7957bf739655e11da695784d49255ec12e7b16b8abc5a34a2af6d9712305855e2cfa1722a0abc3314fcaf17ff2f2bc22b4dcaf5a57272bc2d64ecaf0b772b2bdda1cccaf169f232bc2354f4af67172e535695e2ffe6a579cb79c21a94af09b1392bc3314a4af168d312bc5ffc84af17593e2bc7fe4b8af5d97362bcfff498af169f3a2bd4e5ca8af7507322bc577488af093d3c2bca044b0af1ebb342bc56ec90af1dbb382bc2f2ca0af0c2b302bc28ac80af089b3fcbc276cbf2f097b37cbc7a6c9f2f64693bcbd2d34af2f1e4333cbc79b48f2f08033dcbc59b4b72f1fe935cbd6c1c972f3f1539cbc76243c195397ba9e9065ac72f0b9d21cbc3574fb2f1e5d2f9d5765e2ffe396eb6cbc2d0c9b2f17ff3acbc20ecab2f0a3b32cbc2f2c8b2f0c2b3ccbc59ecb32f1f7b34cbc790c932f094338cbca67ca32f172330cbc79f4b8b541978b469fa5e54225716af4bc5a34dd2f7697274bd485c48c17697840095a5e198a66978bff91a5e16b27a9785bb96a5e13526a97bd8b92a5eed0e72978b1994a5e3c666297849990a5e1a267c978b899725e11266c9784899325e1726749786599525e3b1664978f299125e3ce67897b44b9625eb02e0a80b44bc7ac4912f0d43384bc2ffca12f1fff310b5825e2c66409784999fc5e1a265f1784499bc5e12264f1785c99dc5e3ca66816ab8bce7f416856717b48b91c5ed62e7b17b93396c5e3d920ae8b58bc2a34962f1633398bc78cca62f0933318bc344c862f17133e8bc224cba2f0913368bc5acc9a2f0d0b3a8bc5e2caa2f1593328bc794c8a2f1e733c8bc5934b22f09c93b635a45e1002491794d79c45e182a511786859845e161641178b859f85e11165e1786899b85e2e264e1784499d85e3d26561785299985e2ce646178f599e85e3f165a178b499a85e8d4e1d90a50bd9c1ce42f08b53f735485e3cba622cb10bc7b24842f17e13e0bc2644b82f1711360bc35c4982f0a853a0bc5a64a82f1f19320bc7e74882f0ca33c0bc56642f89581785889a50ad02f0801240bdff9ce02f0a81280bc2b94c02f0b11200bd8c9c66697fe78f5897f9e2fc26fe784c893f9e2e2277e78b5895f9e1aa20d70b3f3c7a241ae147e78fa885ac2f7cf17ff2df3c5f94d7cf761125f3c26a4e7cf63e729f3d979c3ed163e785ff90f9e2ffe7de78fff9779e2c666de784999379e1a2675e784499579e19a64b26b2f3c2a348bcf1ec93cf3ced3cb3cf0d5334f3ccd3c93cf42bd38f3c344ca3cf0cad30f3c5c4483cf094510035fb9e198a5ee78bff9bb9ec8ce4ee784f79db9ed2ce56e785ac99b9ea5ce0b76a373c2ffcf5cf16332d73c5a2cd5cf1f692573c33a4e5cf09c904f654b9e2d1a62e785a190b9e173a7ce7852e9739e3cba6ce78b669339e147674e786159539e3ef664e78b919139e14c678e79f179639e151a68e786a19239e122670e786699439e1a1660e78ba59039e2c9a7f6785e197d9e1392) (ReplayFast.packedGroup 6 0xbb53a37dc6bca8df0bf93237c57e488df160f3c37c763cb0df61073437c354c90df08d33837c344ca0df1e933037c342c80df174b3fd7c2d2cbf5f2f0337d7d5ebc9f5f164d3bd7c2ab44a3957af8f7e9504acf5f53f723d7dd19cf75f1f7b2dd7c30acd75f0a3b25d7db6bce75f5d9729d7d0ebcc75f0bb52cd750ebe2ffe7daf8f76976be829e08b6b6d7c5ffc9b5f0bb53ad7ce5bcab5f17ff32d7d66bc8b5f58af3cd7da03c116d59af8bff9a6be13de49afab279c6be2ffe51af845b986bef54e6966a0d7c3314fd5f0aa52f57c5c94a7ed6eaf86a193abec20e76af86a995abe2ea666af846991abe1a267aaf844996abe3d266aaf8ba592abe3ce672af85a594abe5e0662afb68390abe2f8a7caf864282f0ab95f168d3657c216c995f0bcb3a57c20eca95f0a5d3257c7974895f42070b665e2bee25e17c4ac57c3314d15f17ff2457d4fdce15f15e32857c5894c15f0b252057dd19cfe5f0b7b2f97c5decde5f1f7b2797c2f2cee5f1fcb2b97c30acce5f16eb2397c286cf65f0d1b2d97c34ecd65f082b2597c206ce65f0a3b2997ce5bcc65f17ff2197d593cfa5f09ef2e97c5ffcda5f17b52697c5a7cea5f76112a97c5ffcca5f562f2297dc06c2c1d792f8600964be1432692fa76d924bef8b617b8b897c59cca25f1e733097c344c825f08933f17c342cbc5f174b3717c252c9c5f1e833b17d6d942d05562fb217998bee99e462fb3e79e8be2e965a2f86659a8be1a264a2f8f499c8be14a6522f86a9988be3c96422f8f699f0be9c1e5c2f8b589b0be3d064c2fa3a79d0be12a2542f8f5e87ce2c85f09132217c344cf05f0d532c17c792cd05f16b12417c2ac4e05f1e832817c5a0cc05f09512017c7744ff9f1ebd2fe7c5df4df9f1f3927e7c2ce4ef9f734f2be7d6b8c15b167cf840091f3e18027bcfba6796f3ee39e6bcf8b0c92f3e3fd273cf859094f3e1a8263cf85a090f3e3d827dcf85409773e3e726dcf85889373e3d7a75cf8f419573e129665cf85a59173e112679cf8f499673e666a69cf84699273e17a20ab0b8e7c3004a39f168d30e7c34a4839f0b293f67d1d3cbd9f0d413767c5b349d9f15e53b67c5774ad9f0d6d3367c5df48d9f16833d67ce474b59f1e4b3567c252c959f0b4b3967c344ca59f08933167c7a4c859f0cd33e67c5accb99f15b33667c794c999f08d32a875d33e2ce654cf8f399933e12e644cf86899e33e112658cf85499a33e19a648cf8ba99c33e129650cf84a99833e2d6240cf8f419fd3e9c1e5f4f84a89bd3e3d7a4f4f8f9c9dd3e1672574f8f7499d3e64fa0ad8a3a7c3004f69f168d2da7c5ffcd69f4a0f25a7d8c3c2d99734f8b4694d3e2ffe634f848990d3e3e267d4f8b499753e1a266d4f84499353e3d26754f8b399553e3c96654f84659153e1116794fa5079653e3d06694f8b419253e2d9a714fadb29453e1652160eb0a7c5ffc653d414f8bff9f93eef1e5e4f99819b93e13de4e4f8b6a9d93ef49e564fa9fb9993ed49e464f91379d19af49f17ff2d27d313cec216a4fa9fb9293ee8ce724f85bd9493e3ef6624f85e59093e18567c4f8b759713e10b66c4f851d9b03a989f08013a27c3314a89f17ff3227c2fe4889f15f93c27c583cb09f1d8f3427c7c14909f0a453827c7e84a09f1da13027c2a04809f09133fc7c7c4cbf1f0d1337c7c224c9f1f16732ac75de3e2ffe578f9cb799e3e198a478f8bff9ee3e951e5b8fb7bb9ae3e17f24b8f8afc9ce3e2c1e538f8ec798e3e148a438f86ae9f63e16ee5d8f8f829b63ecb1e4d8f84499d63e3ce6558f84658b6eacb1f080122c7c7c4cf31f17532cc7c7eccd31f0a7324c7dba3ce31f16b128c7c5cc4c31f170320c7c20c4fd1f1fd92f47c5f2415016e8f840093a3e16a2768f8fa895a3e1502668fb70391a3e2f527a8f855896a3e160609b8b547c5ed4a2354a8f86629ca3e2ffe528f8af198a3e114a428fba339f23e16f65c8f8fbd9b23e17964c8f86159d23e2dd6548f842d9923e1056448f851d9e23ed81e588f84f79a23e4f06488f86859c23e1616508f8b859823e3e16408f84459fc3e1a265f0f8b899bc3e11264f0f85499dc3e3d26570f852999c3e1aa6470f8b399ec3e3d665b0f86399ac3e2da64b0f84659cc3e3b66530f8b499543ac61f17292187c2ca4fa1f0d412e87c583cda1f0a692687c7c14ea1f4f210ec75543e2d1a650f8bff9143e1aba790f852e9643e16ee690f8b669243e9c1e710f85549443e8142610f8b349043e158a7e0f8f829783e3b1e6e0f994188eca9c1f08013b07c3004ac1f1eb13307d3b6c8c1f0d413d07c5f04b41f17b53507d7f9c15014a0f86009c83e2ffe520fa0509883e3cd2420f8f829f03e1a825c0f86948583ad81f0c012607c5a34e81f32b12a07ccf04c81f0a5d2207c5b34f01f1e692c07c25b4fd75680f8bff9203ed7ee700f8f669403eec22600fbd8b9003e60167ff791f997fde2c666ff7844993fde1a2677f78f2995fde156667f78f3991fde17167bf7846596fde1a1678f6b5fbc5a3497ef16cd39fbc5ed4f54d53f7840098fde3d6243f786629f7de151a5df78bff9b7dedeee4df7852c9d7de2eb255f785ac997de116e45f785bb9e7de2df259f785309a7dea3c249f798059c7de47e651f78f76987de112641f7bd8b9fbde3ca65ef785599bbde13664ef78f399dbde171656f7842599bde119646f78b199ebde5e065af786899abde12264af786859cbdef1ee52f78f4698bde139242f7b1639f3de15025cf78bf09b3de13224cf78b889d3de1ae254f78542993de2f8a44f78acc87c62f1ef0a8d2c7bc350cd1ef6897247bc5934e1ef7777287bc26a4c1ef0ac5207bc5a14feef64372fbbc5b7417856f778b2c93dde14ba4576bbbbc2004aeef7b1733bbcc02c8eef23f33dbbc58ccb6ef089335bbc344c96ef1e5339bbc2acca6ef1e7331bbc2e2c86ef08cb3ebbda25cbaef091336bbcbc0c9aef0a813abbc5f14aaef0b1132bbc2514fe05457784009e5de2d1a597785a19a5de2ffe497785ce9c5de1aba51778f2e985de16ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93139df52efe2d227c5eb9dfc246ca77f087b31dfc280c18f143bfaf5f9f6fe2d125dbf86ae9b6fe122e4dbf84009d6fe3d6255bf8f7c996fe933e45bfbd8f9e6fe156259bf8b589a6fe11a249bf8ba89c6fe150251bf86b8986fe3f8241bf97c69fafe177a5bc2af5fce114dd7f249d275fccba4ed7f21452b5fc20f4cd7f3711235fc5654f57f4abf2d5fc3574d57f795f26cf52afe165672bf8b9594afe179662bf861590afe3b567cbf85ed972feeef21f0cb65fd62fc997f09a73a5fcce54a97f7c9b325fc3314897f1e793c5fc57e4e23558bf86629a2fee3c648bf91809c2fe107650bf851d982fe179640bf86159fcfe3ef65f3f841e9bcfe7a424f3f9e6a9dcfe149223a0ab9fc3004ce7f09b1239fc2904f67f0bf12d9fdc78cd67f1fed259fc20f44441733f856794cfe153e633fb8f190cfe16da7d3f8400974fe3d626d3f8f7c934fe933e753fbd8f954fe1562653f8b58914fe11a2793f8ba8964fe1502693f8510924fe17a2713f86b8944fe19a6613fade1904fe1a267e3f85ea978fe3ee60a14b71fc26f417854e3f8f7c898baec7f0cc52b1fc2d0ccc7f0b37231fc5d64f47f357d2d1fcfff4d47f5caf251fd3654e47f7c9b291fdaaccc47f1e79211fc2094f87f17e52e1fccac4d87f1659261fdbdcce87f753d2a1fd5f7cc87f0bcb221fc7aecf07f093d2c1fc2974d07f1e5d241fd6a7ce07f1723281fc30ecc07f0ae3201fdbc0cffbf1fcb2fefd22f4dfbf0b9527efc79acefbf179b311c55f7e107667df852e96a7a8fbf0cc53defc2d64e5955bdf86629af7edce64bdfa2ef9cf7e16f653df867d98f7e179643df8f159f77e2bb65ddf8fd59b77eeef24ddf93599d77ec4be55dfaf2e9977e2eb20b36a2efc3314f3bf16592cefd737cd3bf5e5d24efc3574e3bf0ca528efc5d64c3bf161720efc5f5cfdbf1ef92f6fc7974ddbf168d276fc2d0cedbf17232b6fc2974cdbf16cd236fdb9d4f5bf17b52d6fc2cdcd5bf26b3256fc7fd4e5bf15db296fc2f2cc5bf0afb216fcf2f4f9bf511b041b5737e16866cdf85b69337e1aba74df852e9537e3cba64df8f1e9137e107a78dfa6cf9637e2e4668dfaf2f9237e58a670df86159437e2e5660df84f59037ec4be7f5f8b4697d7e3fea6f5f935993d7e2bb6775f85e595d7e15f6675fb1af91d7e68827b5f918096d7e2d9a6b5f849b92d7e797a735f841b94d7e2ef26a8eb1afc300486bf168d3eafc7d24babf08c936afc36049abf08413aafc2334aabf161732afce5048abf0c9d3cafc2004b2bf0cc534afc5a4492bf176138afc7be4a2bf17b530afc5fa482bf0bf93f2fc57e4d8bd5e5f86629b97eeef24e5f85249d97e3b56565f85d59997e1796465f8fe59e97e2bb65a5f85559a97e11b64a5fb12f9c97e3fea525f934885c32c4bf0b37212fc215c46017c5f85959717e2dd63320b62fc2c5c98bf1f173a2fc7c14a8bf0a45322fde2bc88bf2f033c2fc5d2cb0bf08cb342fc344c90bf0893382fc354ca0bf1f13302fd1f9c58dd405f84009fe7e17fe5f9fbc579be7e5e064f9f8ef19de7e2e96579f8fa599e7e1196479f86899ee7e2e265b9f84499ae7e14a64b9f8f599ce7e3f16539f8f8998e7e1322439f8f6e9f67e2fc25d9f91a183162db3f17090b085367e2fae759f848b88c02ab3f1ebb32cfda3145a01459fbd8f9e67ec13e599f86749a67eed3e499f84899c67e3e26519f8b499867e1a26419f84499fa7e3d265e9f8f259ba7e11964e9f844590c7aed3f08012b4fc5ac4cd3f0ab1234fc2344f53f0c21054056a7e2d1a6a9f8b6692a7edee64f72b94fc5ffca53f0adf314fc277c853f17473e4fc7d9cb93f0957364fc273c993f0baf3a4fc5ebca93f179f324fd56dc893f1ddf3c4fd747cb13f1ef9344fc2ed4913f1659384fd387ca13f0b6d13175827e2c66409f86999fc7e1a265f1f85499bc7e1a164f1f8ba59dc7e1a96431eab8fc7ac4ce3f6029238fc7f44afcd7b1f86a996c7e11a66b1f868992c7e3d26731f868594c7e2e96631f85a590c7e5e0679a2be8fc334c1ae15d1f8f7c9b47eea3e4d1f8b2c9387aea3f17ff2a8fd06dcca3f17ff228fc3274f23f09ef2c8fd2adcd23f0913248fc7c4ce23f1693288fc344cc23f0893208fc7a4cfc3f1e4b2f0fc232cdc3f088b3adb5387e835e761fa1779587eefde661fb0a79187e2cc27a1f8bff9687e13de6a1fb90f9287eac9e41b6b90fc5ffca43f41b7310fc2004843f0cc53e0fc350cb83f17ff360fc2da4983f0bf93a0fc57e4a83f160f320fc763c883f0bb53c0fc7e84b03f1da1340fc2a04903f0913380fc7c4ca03f0d13300fc224c803f1e4b3ff7c232cbfdf6d0737f7c2f0c9fdf1dbd3d325dfbe100257ef866299fbe151a47ef86a19efbe17fe5bef8bff9afbe66064bef84f79cfbe2daa53efa97798fbe116e43efab279f7be17f25def8afc9b7be2c1e4def8ec79d7be176a55ef8fd0997be3b4245ef85409e7be122659ef85899a7be3e2649ef86899c7be2e2651ef8449987be2ce641ef8b459fbbe18e65eef84659bbbe5e064eefbd329dbbe2f7a56ef8ede99bbe1a0646ef8ef69ebbe17865aef8f569abbe3c8a4aef855c9cbbe3db217c4a977cf50cc5df310319e950bbe2ffe7cefb3d7973be72de6cef8bff933bebcde74efbc77953be13de64ef85da913be86de71aebc77c56d4b1df17ff3477d0dbc91df08b73877d919ca1df40ef3077c26a4695940ef86629fdbe2ffe5f6f8b199bdbe1a664f6f86899ddbe1526576f868599dbe2e96476f86a59edbe5e065b6f8f419adbe2d064b6f8b7e9cdbeb6ca536f8ec798dbe13f2160ea1b7c3314fadf0d432eb7c5ffcdadf0bf926b7c57e4eadf160f2ab7c763ccadf6eaf22b7d841cf2df1ec52cb7c7914d2df0d5324b7c234ce2df0d1328b7c7a4cc2df174b20b7c2d2cfcdf2eaf05e1579be198a6e6f8bff939be84de766f8f76959be4f06666f845b919be1a167a6f85fc969be2bf26a6f8689929be2c1e726f8ec7949be1aa6626f8bda9841a84df0cc53e37c2a34b8df17ff3637c27bc98df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e4106a96b5062cb2cd418b46a350650faf5418529ad5061a26d5418685a5507f482e5418456891834a830cc562a0c2d0d0a83fe417ca0c56dd728316176ca0c9edd32830c3b74a0c28ed52836e7364a0c7f2d12830c2b78a0c360d628316fb68a0c7ded22831e5d70a0c5c8d42831ff560a0ce11502831f4504f17f9062d1abe41844eb79063fda9e41848ebb90617aeae418b66b3907090266fec720c344dec8317f35b20c782dac830d0b4b20fe905cc8308e55320c2cd58c8309354320c27f42fe9fa418546ae9062d1ada418b26a69063d9aea418b66aa9063cba4c62e520c331514830b6d7920c24f5648315bb6920c30ad2483097b7120f3e05448390416120fb1050483c4817e20c249d788308176e20c7fe53883166171c07b1061002ac418f58b31062dc28c418f70bd1062cc2b4418b2cb5106151a944185ffb910650faa4418529b11063ca684418689be1061126b8418b59b61063d16984186aeba107e082a8418af6b21063d5a8841865687e63e0830a8d5820c2f35a08309cd249d6410612b2e04194d7a81063cc2c0418685a01061a26ff818529afe061aa6df81f7c0a7e0650fac480f7c0c20055f03a0810f5873e063cf28f818ee2bde062d8ab7818b30b5e0615f297818400b9e063d62a7818546b1e07c7028781e240bee062dc2bb818f70b6e0612029b81943ebae0614a6ab818689b2e0618668b818b59bce0616f2b381842cb4e06173293818656831a3c703080151c0c7ac587030a8d41c0c2ffdfb0317915ec0c7e45bb030c514ec0c205ddb031f3156c0c354d9b030b5346c0c7d4deb030d135ac0c5c4dab030a934ac0c5fcdcb031df352c0c262d8b03a98142c0c5df5f3030aad5cc0c290db30315ed4cc0c7af5d3031dcd041a6a606151ac98185ffa2606166af181921eac60611cad1818ae6857b32303090370c0e620543031ff560c0f0a054d01818186a1bfa062d06be818f41b7a0611fa6e3ecf40c2bf5dd03287d5740c294d9d031e534740c344ded0308935b40c5d2dad03094b1aa765a061686e6819ebe85ceb4d030b436340c79750d0317237d40c2ded75030cfb6d40c2f2d35031e2b7540c2b6d550315db6540c7ead150377797940c31d44d65b2818546b4a061a8692818adeb8a06177aa281902182f0b85030c014140c26c5f9030b435e40c3385b90309e14e40c5785d9030bfb5640f12059903b4814640c7f2de903177b16906d2062d1ad4818bcda520611b6e481a67ea92063f5a0954e240d81d4d56584819180be2061476b8818615b62063ef63d20cc40efc05d103093d5440c7aed910315bb4440c2f2de1030c2b5840c7d6da10316db4840cfd05c1030c752acf682062f22c0818fc8832c3010309277f80c281cdd55bf018662b7c062d1a9f0185a1bbc0616daaf01b6ffb3c06152a8f018f2ebdc0697feb701bbffb5c06bffe9701c980b9c061796a7018aedb1c0614ba87018acabec06153abb018f86b6c062f5a9b018512bac06eef2ab0185d5b2c063f568b018fe5bcc063c56b3018b7db4c0619f626d4c980c2005c6030d435180c2d0d86030cab4180c76adfa031feb5e80c7d6dba030b7b4e80c2bedda0377795680c5c8d9a030a634680ef805ea030c615a80c5e85aa031e614a80c249dca030a075280c2a058a0309134280c7c4df20316935c80c344db20308934c80c7a4dd2031e4b5480c232d9203088b4480cbc0de2030bc35880d7d95a2030cc54880c5de5c20308375080c5d15820309e34080c5df5fc0315bd0f816f8061802de0184d8a7806198aee018b46ab806fffece018456a38063c9af6018fd6ad8062f5ad6019e5ea580616aae6019f96a980615b2c6018488a1806188afa018fe2ae806104ada018fa2a68062b2aea018404aa8066432ca018f86a28061812f2018be0ac8062d02d2018eeda480617b6e20186aea88063f96c2018615a08062cb2fc018bb5af0063e52dc01d000a70079802ec018503ab00700021706e600e9005180317d77a00c20dd680317796a00cf6cd28031fd77200c7c1480bda4018400b10063ffe84018b7cbe00656dab8019127b6006112698018574ba00618a6a8018f29b20063ce688018465bc0061322b0019781b40063e8290018408b80062e3217c4d000c249d800308a74000c5be48cb57fff852e82a72bfff168d37ffc35349fff08cd054e5dffe2e7657ff8f9d99ffe179647ff86159effe3b565bff85ed9affeeef25dfea5ffd8ffce7ff0bcb29ffdf7fcd5fd63ff841d90ffe46027dff8b309ebfabbff15950f865b7fe2cc24dff86009d7fe136255ffbf7f997fe148245ff86709e7fe17f659ff85789a7fe616249ff8b039c7fe12b251ff8b7c987fe1aba41ffabd58241afdff168d2f7fd2bfcddff1fed277fc2474edff7aff2b7fc5b34cdff083b237fc2f2cd5fd7aff8ffd96bfe144e58feb57fd3cfc19894affa27f9cbfe168652ff852e98bfe3cba42ff8b919f3fe16f65cff8bbd9b3fe17964cff8fe59d3fe2e7654ff846d993fe562e0a9ca27fc2d0cf1ff17c3247f563fe16d268ffb4bf96f7a91ff0a5d387fd0dfca1ff577f307fc2f2c81ff38e13fbfc7d6cbeff0bdb37bfcac5c9eff0c2b3bbfc7cec1539577f84d899dfe198a477fa1bf9edfe17965b7f8ed59adfe17364b7f8fad9cdfe1012537f8fa298dfe50c23f2ca1bfc3314faff168d2ebfc5cecdaff0a9d26bfc2334eaff2b172abfc336ccaff32e922bfc28acf2ff1f452cbfc27ec586d697f8662925fe16d2717f8bac945fee67e617f8b2c905fedcfe7e7f86a7979fe3b5e633eb73fc26c49cff0cc53b3fc2d0cacff5c7f333fc5dd48cff0b233d3fc2d1cb4ff1767353fc795c94ff1ef1393fcc2c4a4ff15dd313fdf1fc84ff1f252bf45f1fe107a7f9aae3fc3004d8ff0cc5263fc5a34e8ff573f2a3fdb2fcc8ff1f49223fc2324f0ff0cc92c3fc789cd0ff1697243fc3604e0ff0841283fc2334c0ff71e3203fc2db4ff7f43bf2fdfc2034df7f1ff527dfc7be4ef7f511b2bdfc7c5ccf7f15f923dfd2efcf77f0bcb2ddfc26acd77f) (ReplayFast.packedGroup 6 0xc16184a2a05863b323334ff30c5f957cc34fe36f30c35753cc308777730c7ac55cc30cc56730c2ffd1cc317ff7b30c7ffd6cc324f36b30db5d52cc308937330c323d4cc317536330c24cd0cc309f97d30c2ac574c316b16d30dfe6d34c31fd17530c5d4554c30b6d6530c35c514c32c017930c2ba564c30ce96930c7b4d24c30d137130c7a4d44c30a536130c59cd04c31ef37e30cd94d78c30ccb6e30c5d5538c317197630cbc0d58c3ca210ac8731863d628c61f430bd18780c2b4618b38b51863ce294618463b91862b8ea461cc30b11863f6a84618fe3be186f612b861857cb61863eda9e80cc30f60842f0de8618400aa1863d62c8618bc8a21863f22f0618638ac18614e2d0618673a41863bcee061bc03a8187b0421fa6e030c2a3500c30d437fd0e66857f430b6d6fd0c24f53f434d9577d0c7aed5f430bcb67d0c20ed1f43f3a17bd0f46856f431e9d6bd0c26752f43159d73d0c270d4f4315c363d0c2be50f433b4f7dd0c354d77430d136dd0c5acd37430d5d75d0c5ddd5743fe2165d0c5c4517430945042c7ce87a742b3a186aea8e83a743c48149d0c30fdc7431eed0af768e86151ac3a186a1a0e862fcafda1fa90af6870b42dda18f4ea7686133aeda18aceab6862b86cda1857ca3686769ef5a18bbbad687fc42d5a186a9a56862e22e5a184a2a96861a26c5a18b59821630b43168d7cd0c2be573435d9b123076686c0523d42ccd0f6485d343d1a150d06a686151ac9a186a1a2686167af1a18b9eac6863d86cea0e8d0c7ed52343c48170d0fbb044f6da1a1fa90b0686151a81a186a1bfa861ababea1857cb7a872d429ea1db50bba86167aaea18b9eb3a86127e8ea18541bda8669c23b4edb50e7b05ad43262f0b7b65a863d62e6a18517a9a863b62c6a18fd8a1a862f6efaa199a7aea86f62edaa18558a6a862d62eaa1a7c1858cb55430d5d6550c200515431eb17950c2a3565430d436950c2ffd2543d8a17150c301545430a056150c781505430a2f7e50c7ec579430ac36e50c5edd39437b177650f5c855943fa216650c58cd19431e8d7a50c2725694308936a50c344d29430ab37250c212d494309136250c7c6509431edd7c50c5f8571434c09321b76286100298a18546ba2861a86a8a1e690b2286167a88a18b9ebc2862b1ab0a18bc6b4286127e90a1867bb82861506a0a1fd10b02863c9680a18449bfc861a26bf218f29b7c862da69f218559bbc861366af218f39b3c8617168f218425bdc861226b721b44b9df1bae431eb14b90c350dce430bff5390c7ffd8e43cd214390c3015f6430a055d90c7815b6431db14d90c230dd64317b75590fe88596437b174590c224de64316335990c2acda64309b34990c2e2dc6430d135190c7e75864309134190c342dfa430a995e90c2265ba4317e14e90ca2bdda432c015690c2c441731cd21ec10a34868ee6081efa90c350d6a431dc372107548668829521848ab94861076a521861db1486179685218fe5be4872382b921846d85953b2430a8d4c90c350dd2431e9d5490c26759243159d4490c270de24315c35890c2be5a2430d5d4890c5dddc243ce215090e0485824308937d10604878c421eb0ff10c7ac57c430d536f10c5d4d3c430d137710c224d5c430cd3431073887f4428e2184a2bd8862e224350db10c7775ac4315dd4b10c2d0dcc431e5d5310dd4f42e45c6218b69a18865f5e9a20fd10c200574431f136d10c24cc93459a218f58ba8862da6aa2185598d4cb94431d990be2628861002f2218f58ac886151ad22184a4a48861a92e22185a4a88862ff6c2218613a0886112efc21862baf0863c2edc218474a70862c66ec218f19ab0861a26cc218b89a308619a6f4218659ad0861ae2d4218ff0a5086150a1f18f210c237d484316f92db9710863cc26c38c210c21543e19f82184d8ae0862d226d9eec10c3005304309b17410e46055043ca416410e030510430b697810c256560431e616810ebf0520430a417010c3385404309e16010c578500430bfb7fe0c209d7f83c4816fe0c9edd3f830c3b77e0c7f2d6901afc1e760b3f07c3828fc185ebbdf063f8eb7c1840bb5f0615f297c18f58b9f061362a7c185a1b1f061aba87c18b7bbef078b82bbc18527b6f07db829bc18406baf063feaabc1cb40b2f0614ba8bc1854ebcf06115ab3c1bc33b4f063cba93c18b91b8f0619f6a3c18f15b0f063f5683c18404bf7061812bdc186b8b77063fa29dc199a782ac3db830cc556e0c2d0d9b831e5d46e0d2bfdeb8385c15ae0c2f2dab830b7b4ae0c2bedcb83172352e0c5d14586dc5c1b86b8fa7b0b830cc57ce0c2d0d738391c16ce0c28953383777974e0c2ead53831fab64e0c7f2d13831e2b78e0c5bed63830cfb68e0cb0dc2e4591c18aed977fbc383eec150e0c9edd83831ffb40e0c289dfd830d5d5f60c245dbd830af94f60ccd3c769deec18662abb0732820b42e760c2a351d83093d7b60c7aed6d830bcb6b60c20ed2d83093b7360f2d054d830af96360f33050d83c4817d60c7fed7583287d6d60c294d35831e537560c344d558308936560c342d158317537960c24cd65830cf36960de41d25832e9f7160c2aa5458317076160ca02d0583168d7e60c7b3579830c656e60c5b3539830a157660c200d59831f6506b67330610028cc18f58bd306151ab4c18bc8b53063f2294c18628b9307df02a4c186a9b130616a684c18fa9be3061a26b8c18b89b6306152698c18bf9ba3061a16a8c18ef9b23061a6688c1bc83bc307c182b0c18b26b430697a690c18632820d3c1830a8d5060c2395818309ad059a603077e82ff418b30b3d037e830ce16fa0c2fed3e83082777a0c581d5e83089d624073d074a828f41849ebdd070102b7418f5db5d062b769741aacfb9d061796a7418615b1d063b568741841dbed062e56bb4184f5b6d0612f69b41bbbcbad065bbaab41f9a0b2d063f8e8b41840bb1203e683080159a0c7ac5a6830cc549a0c5ffdc6831ff951a0eb5058683c48141a0c5e45fa831f915ea0c3145ba8317b14ea0c7cc5da83)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e9f5528c7f4594a3d2514528c5d0de4a317f55928c2ff43c69d251853ebae4324a31eb17128e094544a308936128c5d4cf41182518f58bf14617febc518fffb71463ba69c518fe9bb1461566ac518f39b314617168c518465bd1479f22b451f828b51461ae294518ff0b91462ea2a4518b58b11461612845185a9be14619eab8518b89b61463f3a98518ef9ba1461496a8518b4cb2146106a88518b64829f3e0a30d435828c5c45a0a309454828c7f45c0a317c55028c2ac580a315894028c2d4dff230bf55fc8c5c4dbf230bc34fc8c77cddf2308a357c8c2a8c2fa9cf918f58a3e461a86f7918562ade46150ad7918b42a5e461ae2e79185e1a9e462e22c7918fe8b4e430f231eb17dc8c285577231f736dc8dd82415e59b91abd594783d7231eb155c8c5ffd97231fff45c8c20d5e72317d559c8c582415e9d39185fa856232723080171c8c2a3547231e8d61c8c239507230a157ec8c29957b230a816ec8c30a53b23086912997b6476c42ad91db88b364743228d91b203bd646880eb591ae62b5647c3229591fcc8b96471422a591e210b16462e6eb4e0c2c8c5984d871f99185a1ae6472322d991b03aa66466882e991851daa6461856c9918bd5a26463ef6f191bbbcac6463cbad1919d10b548323230a6104937864614c20a16d0c8f7a458323be9140c8e1845fd2316610acb6fa462cc215eeef48c20053d231eb17748c33155d2317e56748c7ed51d230c9d7b48c24f56d233ffd6b48cd5f52d231ebb7348c2f2d4d23083b6348f54450d231e797d48c2fe5752315f96d48e424535238c917548c3205552317916548c7e4515230c517948c31c565230a716948c339d25231de77148c3405452308176148c229d05231efd7e48c22c579230d536e48dec7d39230d137648c5dcd592317f36648fbb8416698c918400bd246151ab491e248b5246109a94918463b92463c1ea491bdd282e3b89231eb14248d81d5f12316715c48c79c5b12315c74c48c7f1dd12317075448c341d91231efd4448c28c5e1231fbd5848c3345a123444d0458642461002e0918546a82461292c09186a4a02462e92ff118eebafc461a2edf118b8ba7c463f7aef118668abc463dfacf118518a3c462fb2f71197c187ae36e2308016b88c33152e230a8d7388f18454e2309496388c35250e2317497d88c5fed76230c276d88c225d36230c577588c58055623d6116588c8045162328117988e544566231fb56988c327526231dd77188c24f546233ffd6188cd5f506231ef97e88c7aed7a230bcb6e88c20ed3a23d5117688c2fe55a2315f96688c345d1a2317177a88dba256a230ac5318975446f40a168cca88e5d85ca23093d5288d36558a233ffd4288cd5f5f2231ebb5c88c56edb2231dbb4c88c2f2dd2230c2b5488c28ad92231dab4488c2dede22316db5888c7a6da2230c754888c3005c2230cc55088c7fe582233d214088c7975fc2330b15f08d596dbc2338e14f08d401ddc2316895708c35059c2317054708d3b6dec236f455b08c7ba45a59d6118f58a5846142ee61184ac9f8234c237e090f58718462cb2a210c308c2005f4231eb15d08e2845b423d7614d08c7c05d42316715508c79c5942315c74c30628461002f2118f58ac8461902d2118638a484614e2e2118ef3a8183442308016108c300504230cc57e08c2a3578230d436e08e9d853823f5e17608c21355823099d6608c5675182309c37a08c570d682308c76a08c339d28230cb77208ca04548239be16208e5d850823093d7c08d365570233ffd6c08cd5f530231ebb7408c2f2d50230b7b6408dec0d10231ff97808f3f8560233b4f6808c354d20230d137008c244d402316b36008cf4850023565b7ff0c35057fc30b416ff0d3b6d3fc30a8177f0c2aa55fc30b110fcc73f8616868fe1847cbdf8616f2b7e18f07b5f86171e97e19310b9f86198aa7e185a1b1f863cba87e19858bef862e46bbe185a2b6f863ffa7142cdf0c2005d7c31eb155f0c2ffd97c317ff45f0c7ffde7c317e559f0c7ed5a7c30c3f49f0c7be5c7c33b4f51f0c354d87c3175341f0c344dfbc308935ef0c244dbbc30cd34ef0c794ddbc309f356f0c5d559bc31d9146f0de4dc2b21f5e18400ad7863d62d5e1e770a5787f9c2e5e18640a97862f22c5e18fc8a178618a2f9e18638ae78614e2d9e18ef3a67861a02e9e18bd8aa78740c2c9e18fdaa2786102ef1e186a1ac7862ffed1e18bf2a47863df2e1e18b58a87861aa6c1e1bd8fa07861a26fee18bb9afb862fe6dee18f05a7b865502eee18546abb862d5a16e4e770c20051dc31eb17b70c33156dc31f016b70c59c52dc31e717370c571d4dc30a076370e61850dc30c9d7d70cd5f575c332b16d70c7ed535c33ffd7570c7f1d55c31ef96570ca1f515c31e537970c224d65c317536970cba7d25c316b17170c5c1d45c30cd16170c57e505c3327d06837f387a342bce1f670b73862e6e9ce1861bab383d9c3f0e16bb06b38749c2cce1da70a3387e1c2f4e18f7c856db69c3c4816a70f5d8529c3a5417270c58ddb1c1a4e1c070b1387d1c284e1e240be387aec2b8e1d2a0b63863d6e98e1c8c0824dbd1c317e55470fc38591c31eb74470dab2c2b6df0e18b46ac386193ad0e1849ea43869b2ae0e19ffea83863d76c0e1b7b98c84301c308017fb0c33157ec30a8d6fb0c56953ec30ba577b0c58dd5ec31f6f67b0f5d851ec30c9d7bb0db72d6ec30bf92c9175d8789029761c240b9d86cdfe2300d3b0c20058ec30a8d43b0c2da5f6c3cc615db0c5695b6c31da54db0c7a1dd6c315a755b0c593d96c31eaf45b0c7ebde6c3096f59b0c7805a6c30b0149b0c7635c6c3d1a151b0c7dbd86c316f941b0ff985fac3c4815eb0c5cbdbac30b6d4eb0c2855dac31f7356b0c23cd9ac30cf346b0c2bcdeac316f35ab0c344daac317134ab0c224dcac30a9352b0c7a4d8ac30cd342b0c5acdf2c3174b5cb0c20cdb2c31e534cb0c79cdd2c30d4b54b0c2ccd92c32f0344b0cd2b5e2c30ae958b0c5a0da2c31e8348b0e8585c2c31fbd0514685866506) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac718b89b31c611268c718489bd1c619a6b4718b59b51c62f1694718659b91c63b16a4718f29b11c63ce6b720c238c2005f0e31eb15c38ec1c5b0e30c814c38c5e45d0e309275438c7e9d90e30b274438c2be5e0e359890b586c1c63d62d071f3d8a41c63c8ee0718f57a81c61762c0718438a01c62e6effb184bbafec62ddedfb1857ca7ec69cfaefb18558abec62d62cfb18618a3ec611a2f7b1b014adec65802d7b194d7a5ec663662c0af3d8e1ec54f630c3d71d871ec63da21f38c3d8c2005f7631f015dd8c281db76317874dd8c781dd7630af955d8ca1f597630a5345d8c794de7630d1359d8c224da7630d0b49d8c24ccd50de3b1c958a8ec614eec3b18beba0ec610ee5e7cfed8c9e0d7b630d0b6ed8c5c2d3b630d1376d8c224d5b630d5366d8c5b4d1b630ab17ad8d5c7c2d61b5b18400b56c63d6295b18560b96c61aa2a5b1850ab16c61ae285b18b1abe6c63da6b9b18b41b66c63d2699b186658bc0bd363080154d8c7ac59363091344d8c334de36357e705406c6c6151ad1b186a9a46c611a6e1b19a17a86c61a26c1b18f49a06c617c6feb18685afac62e96deb185a5a7ac70302164cf758c2bf55d633b4f6758c234d1d63342f7b58c7a4d6d630be36b58c2d2c2d0596b18fb9b9ac6d8b60af2d358c20058d631eb14358c2be5f56376875d58d6625b5630ab14d58c5ac5d5631fd15558c30c59563571f4558c35c5e56329af5958c3545a56334db3d8b64ac7e2a2e2b1fca8a8ac6126ec2b1f658a0ac63df2fcb1be9faf2c6769edcb193c1a72c67f060d52f658c200559630c016658c56dd196392d17a58cfa7d69633b4f6a58c20dd29630bc57258c5b15496309c56258c23e509631fd77c58e1cc5716316896c58c5c4531631fd17458c7cc5516309516458c234511638f317858c224d61631f136858c2a05216317c17058fbcc54163bed16058f00c501631f7b7f98eaf457e630c116f98c30ad3e63082b06a07bcc61a1aaf319974b3cc6428a2690c798c794dee631fd35b98c2645ae6315894b98c7785ce631df55398f00c58e631ef519de61cc63d62fb318546aecc62d1adb31fbe8a6cc61ae2eb318669aacc62da6cb318f69a2cc61a26f3318449accc63d26d33184c9a4cc614a6e3318fb9a8cc62be6c3318505a0cc61896fd318565af4c63e26dd318b85a74c61996ed31eb18ab4c6115acd318f46a34c611caf531d718ad4c61682d5318532a54c62fc2e5318468a94c61322c5318f98a14c62d82f9318488ae4c63ba2d9318564a64c7bc62e9318f91aa4c71262c931aa9eafb4312630b437898c7bd562630d0d6898ebd45226333bd7098c5c8d42630c496098c7ff502630d6b7f18c278d7c631e2b0afd778c62ffe9e318fffbb8c615ea6836d718c20059c630a814718c2c45ec630c315b18c21a48979d6318400a58c61802e6318546a98c61a86c63185a1a18c62d22fa318b26ae8c618cada31cfe8a68c63bc2ea318bf0aa8c61502ca318be0a28c61622f2318618ac8c619cad2318f98a48c6897ae231850aa88c612a2c2318554a08c616dafc318ae6af0c6139adc31e018a70c611eaec318b7aab0c61a1acc318ad1a30c61786f4318531ad0c62e46d43185bda50c62ef6e4318fbda90c61796c4318fe5a10c61856f8318495ae0c61656d8318b3da60c61a36e831846daa0c61056c831851da20c63ec2f03186a0ac0c66f42d03185caa40c61782e0318521a80c62c721fb8e018efb4500630b7b7fe8eaf457fa30bcb6fe8c21ac15119fd18400bbf461322afd18588b3f4615028fd18468b8f43efa30c095be8c7f85afa317514be8c7cc5cfa31dd153e8c30c58fa3add143e8f8f45f7a308935de8c774db7a30b094de8c23d5d7a3bed155e8c26c597a30b7b45e8c33ede7a30bcb59e8c78ada7a315db49e8c7eacbda1e3d18400a8f46151ac3d18f89a0f463b26fdd18b85af7461502ddd18b26a774614caedd1841485b035ba3080166e8c2d0d1ba308ad7ae8c23956ba38ed16ae8c224d2ba31f1372e8c764d4ba30cf362e8c2fcd0ba30a817ce8c2d0573a30a656ce8c5b0533a30a1574e8c2b2553a30b6d64e8ebd4513a3bed178e8c23d563a316f568e8c343523a30c3570e8c5c8d43a31ebd60e8c7ff503a30a437f68ceb8c7e59bed185a1b7b463cba9ed18b91bbb463feaaed18ffeb3b470aa21f0cc768c26c5eda30d435b68c774dada308cb4b68c572dcda333355368c2c258da309114368c23d5f5a30cf55d68c2f0db5a30a634d68c5b75d5a309fd5568c5d8d95a31df54568c7c35e5a339dd5968c576da5a35b03040464b463d62e2d18546a8b461a86c2d185a1a0b461aa6fcd185a9af3462ea6dcd18689a73462e26ecd18449ab3461226ccd185c9a334619a6f4d185e9ad3461a16d4d18ba5a53462b26e4d18ae9a93461966c4d18f29a13466706f8d1e7c8ae3470ea2d8d1a15ea63461ae2e8d185a0aa34614cac8d18bf0a23461aa2f0d18604ac3461612d0d18b60a434619eae0d18564a83462f92c0d18414a03461786ff518febafd462c9adf518531a7d46115aef519690abd462d1acf5185bda3d463ef6f75185e5add461856d7518b55a5d461436e751851da9d463da2c7519b0587ce30ea308017da8c2a3576a3168d6da8c350d36a3169175a8c5a2556a3171165a8c7f4516a3099179a8c562566a317e169a8cd0cd26a31df571a8c2fd546a30a8161a8c21a506a338457ea8ccba57aa321456ea8c2f0d3aa317c176a8c5ea55aa3164d66a8c7c8d1aa308917aa8c20dd6aa31ecd6aa8ccef52aa30b5572a8c5b354aa338e162a8c59b50aa333b70aed7e54617feb9518bffb65463ffe9951857cba546769ea95186a9b25462ea68951acc49379be2a3080158a8c2a35a2a30d4348a8c5ffdc2a315a550a8c769582a30ba540a8c7635fca31f8d5f28c58ddbca3172f4f28c2be5dca387915728c7bb59ca392514728c334deca30ad35b28c344daca317134b28c354dcca315f35328c282d8ca30c4b4328c7fcdf4a3090b5d28c592db4a30ab14d28cb5edd4a3) (ReplayFast.packedGroup 6 0x9049852db8126111aa0498646b0126185680498f7abfe262d36bf898404b7e2610921ea4cfc4c3315df131e7957c4c7fe59f130bf947c4c34fdef130b0f5bc4c7ef5af130bb53d3265e26198ae7898b46a9e27c712c789b739a1e2658a6fb898b92aee261856db898415a6e2614b6eb89fac4aae263ff6cb898466a2e26728266b4f9c4c331567130ce169c4c581d27131759468478e261802a3898b46b0e26dce683899629bf6261856bd898415b762613d69d89852dbb627eb12ad898fa4b3626119a8d899ca08df73eb13168d5ac4cd105e211d5898600a56261362e5898662a962617fec5898fffa16263c82f98984a0ae6262be2d9898ef8a66263bf6e9898533aa62616cec9898f73a26262bcef1898bf3ac6263fced1898693a46262eb2e189864ea86265c066bd4e0c4c26c503130cc57f44c2ffd7d131fff6f44c5a953d130a257744c7c955d130ca56744c29251d13ba897b44c57c56d131df16b44c77ed2d130a677344c7b9d4d1315e76344c7f9d0d130d277d44c3274cd69ba898b46b6a2617fe9a898fffbaa276912aa898b0fb2a261a3e8a89858fbca263e3eb2898623b4a262f2e92898467b8a26195ea289869bb0a26598e82899adbbf2262f56bc899e58b7226c11a9c89b72abb2261856ac89abeab3226112a8c898b0cbd226147651aada44c2ffda913d8894a44c353dc9131daf5244c29bd89131e6f4244c5dbdf1131e375c44c3274fd29d88985ffa62279e12e889c444aa2263d8ec88984afbac23111309b17844e422561130ce16844c5fc51a11908984d8b82261686a089f784b022616ea80898bbabfc263caebf098f9bb7c262e1a9f09864e98fcbde13bd095784c7fed2a11cf0984d8a3c262d1af70985a1adc2617fed7098582a5c262d0ee7098b4ba9c263f9ec7098617a1c26125efb09851baec26193adb09b315a6c268af62460f584c5a3556130bff6584ef4251613163f7984c271d66130ad76984c5f7d261316b77184ddde546136e736184d1fcd0613171d7e84c28742d99bd09c684b74272a129d09846bbb4262baead098b0bb3426193a770cc684c5b1dea1317c75a84c581daa130c9d246a65426eef2e5098bd5a94261856c509851da14266dc6f909cc84ae426136ed909864e91fcb3213344126ca7a426198aa90985ffb24262c2689098f09878fbe21308955884d9d84cee5d109840ea44261a3a16ccf084c296d42130ca51e297042617fe81098fffbf82613aabe09856a82c7bbc130a8d4f04e06046601ee098400ab826198ace098546a3827db22f609852cad826194ad6098612a5826124ae6098b92a98262eb2c60985aca182796e2fa098bf2ae8263f6ada09c904a68261292ea0986a4aa8262ff6ca098613a2826112ef209862bac826142ed209f0c8a9843241308017104c7ac544138c096104c3205041317917e04c7e4578130c716e04c29c538130ce77604c779d581309276604e4644f00d8c098400bd0263d62b4098546b50261a86940985a1b902617fea4098bffb10263ffe8409f778be0262b4ab8098ed2b6026174a98098f43ba0262c9ea8098f57b20263f5e880984b7bc0263c02b0098580b40262c6e9009a4a4b802610eea0098fb7b002615f280099279bffc61126bff18ba9b7fc617e69ff18405bbfc61562aff18b58b3fc63ba28ff18fe8bdfc612a2b7f18ba8b5fc6580297f186b8b9fc61a26a7f18569b1fc63da687f18529befc63de6bbf19b29b6fc62e269bf18f49bafc62eaaabf18ef0b2fc612168bf18665bcfc62b22b3f18488b4fc71be293f185e1b8fc62feaa3f18f91b0fc62b7a83f18f1abf7c62faabdf18bbeb77c611ea9df1c018bb7c62e46adf18eeeb37c63feaced0c6f8c26c5ebe30a635af8c23f5abe31e354af8c77d5cbe3c1f152f8e27c58be31f0d42f8c576df3e31ddb5cf8c2f2db3e31fcb4cf8c59add3e30c6b54f8c312593e30a890404627c61362f1f185a1ac7c62dead1f18f7aa47c62e46e1f18404a87c67cda177ae0f8c2d0d03e31fab7f78ce7757de31e2b6f78c5bd53de30cfb0b917bbc769e2aef1b203b3bc6880e8ef1ae62bdbc614c2b6f18400b5bc63d6296f186a1b9bc62e6ea6f18f5bb1bc62fae86f18adbbebc63f42baf18ed0b6bc63df29af18540babc61226aaf18589b2bc63e268af18689bcbc62e26b2f18449b4bc613a692f18b39b8bc62fa6a2f18b69b0bc6119682f1e7c8bf3c65e06bcf18be2b73c6128a9cf186a2bb3c61ae2acf185e1b33c63fc28cf18ba8bd3c619ea0b08da78f63c5a9e317374a78c7addc9e30c375278c32dd89e30a074278c56ddf1e31ef95c78dd9d48fbdd8f18f58a63c7ea42e8f1e078aa3c62ce2c8f18463a23c62b8ef0f18fe3ac3c6f612d0f1857ca43c63edae0f184d4a83c6c13e0ce8e078e3dc501e31dcf7fb8c28bd7ee30af96fb8c34bd3ee34c9377b8c5ac55ee396a167b8c2345b3418f71ddb8bddc615f2b771d3b8b5dc619ee97718b7bb9dc699263b4ed3b8c2a358ee3f95143b8c5635f6e3178d41386edc6151adb7186a1a6dc63d3aeb7184ceaadc62b3acda0e5b8c2a3516e30d4379b8e164566e3ed7169b8c213526e30c4d71b8c7a7546e3099d61b8c567506e309c37eb8c570d7ae308c76eb8c339d3ae3cda1065b7b5c61002ad718546b35c70ae28d7184a4bd5c61a92b5718bfdb55c6184e9571844bb95c618aea571d3088285b8ae309451941615c63d62f97186a1ae5c734e2d9718602a65c6140ae9718f02aa5c6110ec9718553a25c62c9ef1718517ac5c61186d171861ba45c6169ee1718bdba85c615f2c171a73ea05c61562fe71f738af9c6535ede719bc9a79c63d926028f738c20055ce3fa216738dec5d1ce308937b38c58cd6ce30ab36b38c26cd2ce30b8b7338c344d4ce328416338c244d0ce317e17d38c2a0574e30b116d38c308417319a718546ba9c61a86aa71c238b29c6149a8a718b61bc9c62b8eb2718ef3b49c62b1a92718bc6b89c63d6ea271867bb09c615f282719da7bf1c61002bc7186a9b71c616a69c718ba9bb1c61a26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7a9869cb5ea62e7297a98fe2b9ea612a2a7a9843cb1ea63ba208b0c3d4c3315f7530c795dd4c7ee5b7531dd14dd4c7f15d75308b155d4c25441671cba98546a2ea63dfaf3a98518acea6a826d3a98f5ca4ea63d5a164cf1d4c28654753327d61d4c2aa507530c4f7ed4c7bf5a051bda984dbb76a6156e9da98f1bbb6a62c0ef9a8d6d4c20059b530b6d46d4c3275eb5317375ad4c7addab530a074ad4c56ddcb531fa152d4c76858b531ef942d4d267c1501f9a98662ae6a7e352d9a98f9ba66a6146ee9a98503aa6a6cd6ac9a9852ca26a616b2b6f0f8d4c33156353175968d4f06a523531ffb70d4c5a5d43531e57335a706a6136281a98662bfaa62d1abea985a1b7aa785529ea9fc54bbaa62ceaaea984a3b3aa62ebe8ea98478bdaa61046b6a9866fb5aa614ba96a98f7cb9aa68ccaa6a98507b1aa617f286a9d154beaa61a4abaa9a03db6aa62d9a9aa9a60dbaaa61076aaa98b1db2aa63c768aa985e5bcaa61456b2a98f15b4aa62dd692a9860db8aa62c56674ed154d01ecafd1c2a984d8a0aa6198afca985a1af2a6120adca98682a72a6160aeca98643ab2a63d9ecca98f17a32a63ee2f4a98b78ad2a61846d4a98597a52a63df2e4a9a332a92a62beec4a985fca12a68af64c1afc54c3315715348d56c54d365531533ffd7454cd5f551531fc76454c7be511537f737854c2fe5615315f96248742a6100290a98662b82a617fea0a9851fb02a62c7e80a98f63bfca6138ebf29856bb7ca6185e9f298f37bbca63cbeaf2984afb3ca62fbe8f298b5bbdca63c7eb7298fd0b5ca63b4297298f7cb9ca61502a7298489b1ca6162687298f89beca61926bb298b49b6ca6933e9b298689baca62e26ab298449b2ca615268b298f49bcca616dab32984e9b4ca62ce693298f25b8ca61596a3298be9b0ca618e683298b69bf4a61196bd298ed9b74a611169d299781bb4a74b92ad29cc94b34a68cca8d298487bd4a617f2b529c894b54a614929529bbbcb94a6161aa5298ed5b14a6493a85299b22be4a6708ab92985e5b64a610b6d5c8cc94c7ac5d2530cc55494c350d92530bff4494c2965e2530d595894c23dda253cf915e78644a6151ae1298b46a84a617fec129f314a04a7d852fe29842daf8a614b6de298f2da78a61796ee298615ab8a63c56ce298ed5a38a61076f62985bdad8a62d36d62985eda58a63bd69228f314c2a354c53168d6314c2ffd0c531dcb7d14c20ad7453162b6d14c2f2d34530c2b7514c78ad545316eb6514c2a6d145315db7914c5ead64531f7b6914c78ed245316197114eef254453164d6114c22b504530afd7e14c5b3578530c836e14c2ca538531fbd04877b0a6151aac2985ffb30a720528c29841dbd0a61476b42985e5b50a6185694298b75b90a61536a4298aedb10a62f5684298fbdbe0a66782b829dde4b60a6155298298b26ba0a615faa8298641b20a63f7a88298487bc0a664fab0298fc7b40a61462231cc814c2a35c053168d5014c350d80530b434014f5725ff9316eb5fe4c27adbf930bcb4fe4c30addf931dab57e4c2ded9f93169b47e4c2f6def93bbc95be4c5935af9308ad4be4c2bf5cf9316cd53e4c320d8f9315bd43e4c2f0df7930a6312226ef261362dbc98662a6f26151aebc986a1aaf261686cbc985ffa2f26177af3c9aa09acf26139ad3c9bd32a4f263dfae3c9847ea8f26121ec3c98fc7a0f261786fdc98f91af7262e46ddc98ba2a77263d4aedc98b82ab726130acdc98ad1a37261012f5c9847aad726181a1f0ceae4c2a352b93168d72e4c2ffd0391a5c98662b1726151a85c98b46be7261686b9c985ffb6726114a99c98552ba7261826a9c98ff1b27262e4689c985bdbc7263ef6b1c985e5b4726185691c98b75b872610b6a1c98415b0726147681c999e0bfb262c32bec9c764b7b262d9a9ec98456bbb262cd2aec98b26b3b26af5e1f8ec764c3005ed9309655b64c5ca5ad937bd90b8a65b26198ae6c98b46a9b261686c6c985ffa1b263ffefac9e0c4aeb272992dac98452a6b26154aeac98f09aab261826cac98ff1a2b262c7ef2c984e3acb262bced2c9856ba4b26185ee2c98f37a8b2612bec2c98befa0b26163efcc98b5baf3262e46dcc985bda73263ef6ecc985e5ab3261856ccc98b75a332610b6f4c98415ad3261476d4c9c1849ca832993168d7264c2ffd49931fff6264f56250993ff497c64c58fd719309c76c64c2b5d31930c2f7464c79bd5193095f6464c5f7d11930b1f7864c5add61936e736864cb14d21930c2b7064c20ad41930a5b6064e0c250193f1090b467fd26198abf498fffb7d27ec929f49f1a4bbd26143eaf49868fb3d262e3e8f498f8fbdd26108eb7498623b5d262f2e97498467b9d26195ea749869bb1d262eb28749864ebed26c11abb49b72ab6d26d4b29b4993e1bad267c26ab499503b2d263cf28b498615bcd263f36b349851db4d2614f6934984bd8c7ebc693080151a4c26c586930cc541a4c2d0dfa9392495ea4c3415ba930c874ea4c353dda931ecf56a4c78bd9a9316f146a4c28ddea9317595aa4c5965aa93cf094aa4c79e5ca931ff952a4c2fe58a9315f942a4c2cbdf29315f75ca4c7e85b2931da14ca4c2a05d293091354a4c7c4d92930c9344a4c344de293089358a4c2a4da2930bb348a4c59cdc293168b50a4c792d82930acb40a4c5b4dfc9308cb5f24c76cdbc930d5d4f24cbc0ddc930b9d5724c7edd9c931f054724c2ed49e49f64984d8ad926198ad6498b46a59261686e64985baa99263caec6498ed7a19262cbefa498fafae9263e6eda498646a69262eb2ea49864eaa92617b6ca499008a2926afd2f2498615ac92618dad249852d87c532493168d7124fce2544939c496124c29bd0493176f7e24c7d3578937e956e24db9cc72819c4984d8bb126198aac498b46b312616868c499b71bd1272f12b4498566b51261a7a94498ee3b912616bea4498ba6b11261446844984dbbe1262eb2b849864eb61265c0698499101ba1261796a8498ee5b21263b568849cfc4bc126e542b049b1f9b41268c82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed99867d8b4835b330a5966ccc5d651b330b597accc2add6b339b910fbb75666e53e1edecaccdf4fc3bdde59985f7a96677d32c59993c1a16661a16f9998b85ae6661116d9998689a66661126e9998f49aa6661aa6c9998b69a26662d26f1998b58ac6661562d1998400a46663d62e1998ba8a866611a2796ae0ccc20ad03330a5b7f4cccac50191be9985ffb7a66fa7e0beecf4cc7ac5dd330bff574cc5ffd9d331fff474cc342ded33170b5b4cc344dad3308934b4cc294dcd330d53534cc7bcd8d3316d3434cc5d55f53315915d4cc7645b53316b14d4cc2ac5d5330a0933f36aa6617feca998bffa2a663ffef2998ad0aca67afd2d2998b6fa4a663dbee2998aefa8a663e8ec2998473a0a661aaefc998ae7af2662f5edc998fcfa7266ba3e1e1ef64cc2a3559330913664cc7c4d193316937a4cc344d693308936a4cc7a4d29331633724cc792d493308cb624cc222d09330ce97c4ccbc0d713316836c4cc7a0d313309ad744cd2f4c2c99a899cf8cb2266956e88998400bc267dd62b099d8d8b4267763290998558b82662d62a0998689b02663fa280998618bfc663ee6bf198f25b7c676b620a80cf8cc244dde331f13578cc5a4d9e330d13478cc224dee331e935b8cc792dae3308cb4b8cc222dce332f034f7469c661562c7198b58a1c661842fb19866082a0376330ab16d8cc5ac536331fd1758cc30c5d361ab198ec8b2c66d26e1590c58cc7a0de6331683598cc2bf56501d3198b46a4c661686e3198ee5a8c661056c3198b15a0c661796fd198615af4663c56dd198f5da74663ef6ed198f1dab466127acd198aeea34663bbaf5198b66ad46618ba1722ea8cc56d4f3459519d30cb9466bcbaa519b739b14664f6e15b6c28cd22a42cf5f9198400ae466535ed9198b76a646611dae9198685aa4661616c9198b85a24673432088af88cc26c56233167b688cc25ed22330bcb708cc30ad42331dab608cc2f6d0233088d7f0cc32357c33080d1471778662d1a9e1984a1bb8663cbaae19acccb386673a68e19a7688d82bec330b435b0cc5c8dac331ff51f9665866198ae61985aca44834c330d27630cc26dd0c331e377d0cc28dd743316076d0cc5cdcb7bd9a198689ba8662e26aa198449b28663d268a198529bc8661166b2198b39b48662b1692198f59b88663f16a2198b49adc83843315b57a90608661686fc199359af0662bb6dc1985e5a70663eb6ec1985bdab0663cbacc19accc8d48318331f357a0cfb8243d3db4198662b506617fe94198fffb90662b42a419ebf4b10662d3a84198563be0662dceb8198fabb60662f9e98198637ba06614bea81985efb20663fbe8819848fbc0663c26b0198f6ab4066198a9019df48b806614c2a019865bb00662eb28019864ebffa67ffabfe99abeb7fa69b2a9fe9ba4abbfa6fee6afe98f9ab3fa63f6a8fe98f3cbdfa617f2b7e98afca3243afd30cc54bf4c2985cfd3aee953f4fbba58fd3c3e943f4c9845f7d3a3e95df4cef7db7d393e94df4e1645d7d3f3e955f4c784d97d3a5e945f4f87a567d1f3e985ff8846367d30cc569f4c5d65c7d193e98fff8faebc7d31ed5335a68fa62cc21786e1f4c2db507d385917ef4c2ffd7bd321196ef4c33153bd31fff76f4c784d5bd31fed66f4c24751bd3089d7af4f57a56bd31ed51f5d757a6b4b295e9d2f4b97a677bec5e8d2f4c59843bddc5e9fcf4a17a62cc21f86fcf4c7ffd73d33ebb6cf4dd61533d3168d74f4c5b3553d3261164f4f87a513d36e7378f4c7cd563d3166168f4c5e1d43d191e9f7048291bc3d316610ba7687a61002c1e98b30a07a62fdefee98b77afba7cb52081eef74fb824173d9ee9ef0485a0bddd3166104336bba61362cee98662a3ba617fef6e98fffadba62fcad6e9e084a5ba72d92e6e98f9aa9ba63f6ac6e9e974a1ba62be2fae98ef8aeba63bf6dae98533a6ba63dceeae98af3aaba63fcecae9b05aa2ba63c26f2e9d6d4acba62eb266b4e974c200525d309b17174c331545d3168d6174c2d0d05d30bff7e74c7ffd79d399696e74c287d39d3161f7674c347d59d30b1f6674c5c7d19d31f1f7a74c211d69d30c476a74c5e5d29d308cf7274c32bd49d30d376274c227d09d31e137c74eb6a571d317596c74c7e8531d31da17474c7be551d30a816474d199511d309137874c2c4d61d31f136874c324d21d316937074d267d41d31ff76074c344d01d317137fb4c224d7ed30a936fb4c7a4d3ed30bf977b4c792d5ed30c7367b4c232d1ed31db37bb4c222d6ed32f036bb4c7d652ed3cba973b4c7a3d4ed3b56963b4cc9f50ed316eb7db4c7bad76d309eb6db4c2f2d36d31fcb75b4c30ad56d31dab65b4c276d16d3083b79b4c2ded66d31edb69b4c5a6d26d30bdb71b4c56ed46d32cc761b4c24f506d3268f7eb4c5f0d7ad308636eb4c31753ad31fa376b4c7a955ad316cd66b4c7c351ad308497ab4c57741219b5698b46b55a63b9695698b15b95a61796a5698f15b15a62dd685698f1dbe5a61432b9698b0cb65a62cd23f3cccb4c3315d2d3d0a954b4c784d92d3ada944b4ef6a5e2d3175958b4ff9a5a2d39e6948b4c261dc2d30d4f50b4c76bd82d30a6f40b4c5dbccd69fe6984d8af9a617e2de698bf8bce233cd308017734c7ac55cd3168d6734c2d0d1cd336e37b34fe6a56cd30acd6b34c34f52cd30cbd7334c2af54cd316bd6334c771d0cd30b5f7d34c34fd74d31fa16d34c768534d31ef97534e7e2554d30a816534d199514d309137934c2c4d64d31f136934c324d24d316937134d267d44d30b0f6134c344d04d317137e34c224d78d30a936e34c7a4d38d30d537634c22cd58d316736634c792d18d317d37a34c31cd68d316d36a34c232d28d31db37234c222d48d32f036234c7d6508d3cba97c34c313d70d3e0696c34c772d30d30bcb7434c5bad50d316196434c357510d30ac97834c596560d30af76834c2e7520d3cf911911781a61802a0698662b01a7c75280698b75bfea63dd6bfa985e5b7ea63f969fa9848dbbea62c36afa9c3d4b3ea614d28fa986a0bdea61a52) (ReplayFast.packedGroup 6 0xf6b9ce5cadae62f0ed6b9f55ca5ae6140ee6b98baca9ae723d2c6b9b739a1ae64602fab9a6caaeae6a922dab9a7f4a6ae62bba0a46f55cc2a3555730959655cc7bb51573287d795cc294d65731e53695ceba0525730d13715cc224d45730d0b615cc5d2d057309337e5cc252d79732f036e5cf626419d19cb9e65cbb2e6140eacb9864ebd2e399730959465cf6184f611f4b98662ad2e62eb2d4b99abea52e67ffae4b9a6caa92e66562c4b9bfb9a12e617f2f8b98afcae2e61a0ed8b9a62685c1b31730bff745cc5ffd51731fff645ceaa651173ba39785cf7ce5617316df685cc7b7d217315df705cc7d1d417308e7605cc355d017315cf7f9cc7e7d7e73729f0f0f77ce6198a9f3985ffbbce79e72af398f098267b9e730bff479cf2ce4133df739e084adce6dce6d739ebccb3e632e730d0b739cc5c2d4e73088b639cc344d0e7308937d9cc7a4d76730d536d9cc5b4d36731693759cc2ac55673f3390b5872ce63ffe8b39f19c8307be6730801599cc7ac5a67317d1499cc20c5e361e3398f6aa8ce69c7ec33985b6a0ce79a72fd39f69caf4e6136edd3984aca74e63dda6f8af69cf16655a738d590ff7734e6198a8d39c31cbd4e616d2b5398bacb54e78a7295398b63b94e63dcea539f72c9a66b8a730cc5429ce98e5f27317e55c9cf78e5b273c9394c9cc5a1dd27309a7549cedd64d7f5c9398662a24e6f25af139c89cac4e6170ed1398bd3ad7632273a139709cc59649641a139c09cb04e62cb24328c09cc3315fc73699b5f1cf3b64ec7dde398662a78e6168eee398bb3ab8e6cd76ce3985fca38e62bf2f63985cead8e61abad6398507a58e61aeee6398f2c9942b4c730acf631cc2a7cd5658639859bbe8e70b323d42dd1cc3005b47309b14d1cc3315d4730bff551cc5ffd94731fff451cf20e5e4730a41591cc5905a47309e1491cc5785c4730bf1511cc5fc584730c47411cc7d1df87316c75e1cc271db87317c74e1cc2bc5d873bc59561cc784d98739439461cc581de87309595a1cd167da8731eed7bac650e6198ae4398baca90e6d29ac439ec1ca10e616daf839864eae0e6fa7e1f86ec1cc2d0d30731e5d741cc5c8d507377213a9e720e617fe88398bffbc0e63ffeb039e01cb40e7c07290398bf2a2f63c0731fff501cf1b6419ddc03984d8a00e6198affd985ffaff662ffedfd9de2ca7f67e7b2efd98af8abf663be2cfd98473a3f663dcef7d98af3adf663fced7d98f09a5f6737b2e7d98433a9f66fa7ec7d98662a1f6616dafbd98f76aef66d566dbd98bac8349b37b317e575ecc2ffd57b317ff65ecc7ffd17b31659796c7cf66198ab3d985ffb4f662ffe93d9d4ecb8f661a9ea3d98ed7b0f662f5e83d98537bf7663cdebdd98bb7b77663c269dd9e2ecbb7679bb2add9bfc9878db9bb30cc546ecc5d65ebb30c9d5aecdfe6dabb30bf94aecc57e5cbb30bf752ecd3134151dc5d98662a17663e5ef9d9f4ecae7662eb2d9d9b4bfa6766867e5e5cf4ecc908cfa7da9d98662b276617fe89d98bffbc767cdb2b1d98b4bb47663cae91d986abb876611aea1d9856bb07662bae81d98f09bfb66198abed9cb6cb7b662eb29ed9eb6cbbb66193aaed9bfcdb3b6617f28ed98afcbdb66162eb6d9a62687c5badb37aff0ecb65b66ff261616f36cf49654db3f4d9436c71b678b327d3ec36cc5965b5b1fad98b41aeb6611fa8b18ed6cc2ffd35b3e599756cc2ffd55b317ff656cc7ffd15b317e5796cced3d65b30d53696cc5d4d25b30d13716cc224d45b30913616cc334d05b31e537e6cc27cd79b317556e6cc564539b31d91766cc200559b379370f587336610028cd9d9cc87ac3e9b309b15a6cc3315a9b30b434a6cc784dc9b3cf59526cc5dd589b31f75426cc2c8df1b3165f5c6cc7d7db1b31ef14c6ce8365d1b31659546cc357591b30d77446ce6e45e1b31f37586cc5d65a1b30c9d486cd9aedc1b34ffb213f683663ddec0d9be9fa0366198aff5985b6afd665846df598baca7d666162ef59b35dabd662bba427ee7acef5651eb3092f53ac7dd673d323d42dbacc2fe5aeb315f94bacc57ddceb34c4d044769d66198ac7598546a1d66769efb59bfc9aed661aa6db598469a6d66f63eeb59851baad661a26cb598f49a2d6616daf3598bacacd662b66d3598439a4d661696e359b5fda8d6617f2c3598afca0d66e226fd59f52c8223b7ab3c1596eacec5653ab3b55976acc25655ab309b766acfc5651ab317e57aacc3275c2b1b559f8acb55662fca9559b7c5b9566193aa55984dbb1567d93285598400be5669926b9598558b65662d629959dd8cba5661862a9598689b2566150289598ba08d94be2b37d3f0ff76c56616dad159d0aca45662fcae1598b2c9be2b42b3c5990ff77056758b28159f704bf96764b2be59e52cb7966ff369e599317bb966198aae598546b3966ff268e599da7bd966156eb65986a9b596611a6965985fcb99662bf2a6598689b19663d268659b889be9662f1eba598ad9b696610e69a5985a5ba96615faaa598f56b40a394b30b6d452ce5665e4b30c9d3a256c9675b320cc4e92cc2ffd24b317ff712cc5b7d44b31edf612cc577d04b315cf7e2cc7e7ce53dbc5985ffb71662ffe9c598faabb16611aa1eded62cc331598b30b43462cc2ffde8b336e35a2cefe65a8b3a0594a2cc784dc8b31fe3522cc304d88b31723422cc7dedf0b30c2b5c2cc28edb0b39b994c2cc2ffdd0b30b6d542ce7c6590b3e059442cf5e65e0b316b7582cced3da0b3b1b1482cc2bf4a811e05985ffade6340b30bff602cc5ffd00b31edf7fccc58f49a3dbf9985ffb7e662ffe9f99eaccbbe66dce6af99c1cca5e639f33c19947ccc30adef3317ab254a6de6711320beeebcce0c242d19979985ffb9e66a13ea799fdccb1e66eef28799edcc85eabf7330bff5dcccb14db7330c2b4dccf2e65d7330bef55ccff6c54731cb9985ffa2e678332f399bfc985adb673317e169ccc7f8527330a8171ccc34441ae1a39985ffb0e6751320beec1ccdfe4cb7bdfd9985a1af666eef2dd998fd5a76663c56))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd121065b78a16198aa2858546b0a161a86828585ffbf2162ffebc858fffb72171a0a9c858526bb2161a7aac85859eb32162e7a8c85845ebd2163d86b4858ae3b5216178e94858ef3b92162fcea48584ebb12163c5e848585b7be2162ebeb885841fb6216147e988584efba2162e3ea885da0cb22163c2688858f6abc2162cb2b0858f7cb4216198a9085df82b82162eb2a08585acb02163d6e8085867bbfc16176aa770df82f5c15be0b1f354f82ced3dde0b08d35782c7a4d9e0b0b4b4782c320dee0b1ec55b82c57150609d7058400a5c16dce6e705bf39a9c16bcbac705df3ca1c162fdefb0585b6aec163d6edb058bdaa6c161506eb058f25aac161a96cb0585a5a2c161a26f3058549acc163d26d3058489a4c161a66e3058469a8c16695ac305d38c82ba3060b0cc57e82c7cd57a0b55e36e82ea6853a0b6e897682c2db55a0b0d0f6682c27e4d3358d058f58bd416198ab50586a1b541617fe95058bffb94163ffea505ff7cb1416100a85058602be416140ab9058b02b64163c0a99058443ba416150ea9058553b24163d4e8905854bbc4162c9eb1058f27b44163e9e91058b67b8416139ea10585e7b0416105e81058b17bf8163b62be058fd8b781611869e058561bb8163c26ae058f6ab3817a3f28e05f202bd817180ab6058b2cb58174c0a9605af2eb9817980a0cced302c33158c0b17594302c2d65f40b0c375d02c5eddb40b300b4d02c224dd40b0ab35502c26cd940b0b8b4502c212de40b28415902c5f85a40bc2054902dec5dc40b16335102c344d07f1c20585ffa08163ffefc058fb6af01615dadc058f6ea70163f3aec058bccab0162ed20898e602c7cd5dc118c058662bd0163cf2b4058b7cb5016ff3694058bac830dbc80b0cc55202c2d0d880b0b6d4202f27e5f00bb7f95c02c2d3db00b0c9d4c02cd105d00b0c375402c20ed900b0a3b4402c2565e00b16f95802c2f2da00b0c2b4802c2a6dc00b17ab5002c7ded800b77794002dba25fff363135ffcc7975bff309f74ffcc7c3ddff3172357fcc5d159ff3f7f947fcc2d652d41f7f9a5c9a5a836ff317e56bfcf9fe52ff3ee09066779fe6198aa7f9b739b1fe77cf287f9861bbefe612b2bbf98b7cb6fe77bf29bf985acbafe62f6eabf9bd8bb2fe7f4428bf98b19bcfe61126b3f98689b4fe6156693f984d9b8fe61716a3f99420b0fe62fc283f99600bf7e63d52ad20defcc3315bbf30b434efce17e5dbf30a2556fcddde59bf30bab46fcc7eadebf31fcb5afcc78adabf316fb4afcc33edcbf31e5d52fcc5c8d8bf331370667617e6199ef9f98f2eae7e6b332aaa0ecfcc300533f3169174fcc238553f316810fb0727e63e6a89f9b739bc7e66882b1f98ada82d3ba3f315a148fce87e5c3f3b3e92e62687e62cc2c1f985a7a07e6193a5cc4ff7cc20057df30cc56f7cc2a353df30bff777cc5ffd5df31fff677cfd9e51df309a57b7cc56956df31da56b7cc2e952df31e87737cc361d4df315a7637cc2e9d0df309977d7cc253d75f308af6d7cc26bd35f30baf757cc21bd55f3166f657cc35bd15f31e01797cc2c0565f31d8d697cc784d25f31ed5717ce0be545f31f35617cfb824155d82f9b739bf3e7dcf2bcf9df3cb73e62c6e9cf984acbb3e62df2acf9f7bcb33e62f6a8cf98f76bd3e6142ab4f98fb9b53e611e694f98679b93e615e6a4f98b79b13e72d6284f98689be3e62e26b8f98449b63e6152698f98f49ba3e619a6a8f98b59b23e62e9688f98419bc3e63ca6b0f98f39b43e63ea690f986a5b83e61666a0f99781b03e62d6280f99a56bfde615d2bf798f41b7de742c29f7984ec828a3def30cc557bcc5cbd9ef3344147bcdf9cdeef30d5d5bbcc3295aef30c254bbcc2495cef3172553bcc21dd8ef32c5343bcc93cdf6f30c2b5dbcc224db6f3082b4dbcc2badd6f31e1b55bcc2c6d96f30a5b45bcc5d4de6f3080b59bcc252da6f3f58949bce45e5c6f30bb551bcc5ac586f30ab141bcc2545faf31dd15ebcc3005baf31eb14ebcc350ddaf32e9f56bcc7f459af34fe346bcc323deaf317515abcc29e5aaf32c014abcc35c5caf3177d52bcc344d8af31ed342bccd94df2f31e935cbcc7785b2f30ccb4cbccbc0dd2f30c8354bcc7af592f315bd44bcc7ce5e2f30bc358bcc2705a2f3711146f8645e61802e1798b46a85e61642c17984b4a05e61a82fe7984b68a78b7cf30cc56f3cc5d653cf323013c967b9e62cc2ae798530b39e62e5e8e79fb9c858dbecf308015b3cc7ac5acf30cc54b3cc2ffdccf317ff533cc7ffd8cf385b9433cc2e45f4f317915d3cc7e45b4f308514d3cc2fedd4f30a27553cc5a9d94f31da7453cc319de4f30d67593cc7d9da4f30ae7493cc279dc4f30be7513cc784d84f31ed5413ce41e5f8f315a15e3cfb1e5b8f391914e3cc59859771ec798662ab1e63e6acc79c8c8a31e62cc2f4798f7cad1e62eb2d4798458a51e63f4ee47986a9a91e611a6c479864ea11e61a26f8798f49ae1e69b2ad8799ffea61e66afae879bfb9aa1e610e6c8798685a21e62e96f07985a5ac1e62bf2d0799781b4ee320f3afb9703cc256540f316f9603cc357500f30b277fdcc5cc57f730d536fdcccd3d3f730d1377dcc342c7a85afb98662b3ee6124e8fb98bacbdee63df2b7b98b98b5ee61aa697b98469b9ee61a26a7b98f49b1ee610e687b98685beee62e96bbb985a5b6ee65e069bb9c5dcbaee63e6aabb98bdab2ee7ee721fa6c5dcc3315e773e3b959dcc57e5a77308a749dcf2ea5f5b1e3b9c1dca8ee63f4ec3b9864e9b72b077327836a8c7f6e6dce6bdb99180b76e69b2a9db986aebb6e63cbaadb9a7f4b36e6173a8db9852ebd6e6ea0e5f3adadcfb8242ccdd5b986b8a56e62e221588f2dcc2b754b730a5562dcc3154968585b98f7cba6e3f37309b15cdcc2d0db3730b754cdcc5dd42e19e9b985daaa6e6198ac9b985ffa26e62ffef1b98fffac6e73172d1b98670a46e63bf6e1b98ffda86e6190ec1b984c3a06e6108efeb984a3afae62e8edeb98663a7ae63d8eeeb98ee3abae76832ceb98f09a3ae63daa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e25066766296198ae8a5c052aa296158ec8a58b73a22962f9ef0a58637ac29614bed0a5aacfa4296dce6e0a593dba8297550ac0a5c71287a7b014bc8257f92e7c957e4b0bc76f92e9ac46bc59f25f112bbc97ee4aaf258bf3b3c963c5e8f2585b7a7893ee4bcb255b92c2be5ae4b4e7d4b92c5ac5ce4b0ab15392eec958e4b08ed4392ca6bdf64b786746d86ec96792adb25bd8ba6c96ed0eeb258b19aac9671b6d198e592c3005164b09b17992c3315664b86256992e7895264b16517192c7945464b1f816192c2be5064b81257e92c2db57a4b0bed6e92c9edd3a4b083b7692c30ed5a4b0a3b6692c2f2d1a4b1fcb7a92c30ad6a4b15db6a92c33ad2a4b0d1b7292c7ded4a4b91256292c28950a4b1f257c92c25a5724b4e7d6c92c5ee5324b16b17492c2ac5524b0ca76492c5aa5124b17d17892c20c5624b0ce96892cc6cdd361912585a1b8496191aa1258446b04962dea3a20c092c3315fc4b6ab35f12c2d65bc4ba6b10b9367896198aee25b739ab8964f6ece25b559a3896194af6258612ad8962e4ad6259359a5897e232e6258aeda98961796c62585bdb78630c4b0c017d12c5a35744b0b436d12c7e95344b08657512c5e9d544b82196512ddde5144b1e5d7912c7ead644b25216912c78ad244b1ddd4f7878896159ea2258b57b08962b3e8225ee12bf0964f6ebc258f339b9cbb84b0cc54e12daacdd84b0ca55612c5c95984b0b594612c5a35e84b0af95a12c799da84b1e774a12db9cdc84b2c535212d6625884b76874212c30adf04b2d7b5c12dae1db04b097b4c12c203dd04b08ad5412cd82c1285c82584d8a20962d1af02585a1ac0962eead0258fbaa4096168ee0258ed7a80963de2c025fcdca00962bb6ffc585e5aff161956dfc58fada7f161076efc5852eabf162d9acfc5b4f582a7b1f8bbf457be2c7cd56f8bebc56be2c251d2f8b0d6773e2c5b3d4f8b09af63e2c297d0f8b175f7de2c337d778b1f376de2c7ed5378b5e7d0f777af17678aabc585c8b2f1617f68bc58b53bcf163b4eb5b8d9e2f0f15a78b0ac749e2c5b9dc78b17cf51e2c31bd1831c3c5dfa2a0f176b8afdc58670af716150eddc586c3a7716178eedc58413ab7162c0ecdc58fdaa371615f2f5c5b73e87e1b6b8bbf456ae2e67152b8b09a572e2c261d4b8b1e4f62e2c2dbd0b8b08ef7ce2c78dd738b1fb56ce2d79f43e5d99c5c4e2ba7161a4ea9c5851bb2717980a0b36c4e2efd15e38bbec558e2c77eda38b1ea748e2c2e9dc38b17e750e2c305d838b1fb540e2c2be5fd8b6e7d04336fb173d8adec58643a47a33d8bc6c57762f3b155d8bcc055b6273b177e8a8ec58597bdb163f6a174edb62f9b15ad8b1fb54b62efd14173de6c5dfa2a9b17e58a081ee362feb150d8b080573027eb17b58abac584a7a8be3b58beac54d62c567cbcf9eac5e602aab163c5ecac5857ca2b169cfa5bfaf962c7ed415ddb2c58fffb4b177e8a92c58b3ab8b163c8ea2c586a3b0b1612ce82c585b3bf3162caebcc58f67b73162b5e9cc5842fbb31618beacc585afb3316143e8cc5846fbd3163daab4c5eea2b5316198a94c58b46b93161686a4c5b739b13164f6e84c5af2ebe316194ab8c58b92b631658a698c58615ba31612f6a8c584a1b23163c8688c58f2ebc31673a6b0c584beb43162d9a90c58bfeb83162e46a0c585bdb0316179680c58aedbfd164d660c9edfa2c3315be8b0d434fa2c2ffdde8b17ff57a2c7ffd9e8b090347a2ed515ee8b16755ba2c770dae8b1e474ba2c351dce8b096753a2c2d9d8e8b0c5743a2c595df68b1ecf5da2c7abdb68b15af4da2c5e7dd68b085f55a2c317d968b1e5f45a2c2d7de68b0a1f59a2ed065a68b1e1349a2c7b55c68bbd4551a2c2965868b175941a2c5cddfa8b0bb57a906f5173a8add45e6028327b3a8b6e7376a2df9cd5a8bbe7966a2c5bbd1a8b17377aa2c25658431b5458400b5516198a95458546b951617fea5458bffb15163ffe8545ddc2be5163c92b94584a4b65161a92994585a4ba5162ff6a9458403b2516184e89458b13bc516112eb145864bb45163d2e914585cbb851614aea14584abb051616ae81458babbf91619aebe458b6bb79163dae9e458f09bb9163daaae45fdc2b3916dce68e45aacfbd917c48ab6458ad0b5917b48a9645e322b99169b2aa645ba4abfa438c8b23014322cd105f48b0a175d22c79842b2dda458662a6916194aea458bacaa91658a6ca45850ba29161856f2458f30ac9161056d245852da4917eb121596f122c3315448bb8456122c3575048b1e177e22c5965788ba4456e22c5d65388b0a177622c5be5588b1f696622c58cd188b09337a22c344d688b08936a22c5acd288b97857222c7bb449e5a445a6cab1116127a84458f2ebe116b3321f96dc22c2db5b08b23014c22cd105d08b0a175422c565d908b09594422c5be5e08b1f695822c58cda08b09334822c34cdc08b0d135022c224d808b0a934022c334dff0b16b35fc2c5d2dbf0b1e534fc2c79cddf0b0d4b57c2cbc0d9f0b15b547c2c5a0def0b0d5d5bc2c785daf0bc571451065e16198ae78585aca9e171442c7858b88a1e16128a0b98fdc2f30143f2dbb858662b6e16151a9b8586a1bae1617feab858bffb2e163ffe8b85f142bce16109ab3858b4eb4e163d3a938584ceb8e162b3aa3858ae1b0e16118e83858563bf61619cebd858b73b76163eae9d858be7bb61618dead85852fb361617be8d858fefbd61615beb585848fb5617683295858f09b96163daaa5858f7cb16162cb285858662be6162d1ab98585a1b661718329985b739ba616ab3ea985d942b2617550a89858652bc616184ab1858bacb461658a69185865bb86161856a185cb0cb061614b681858f76bfa162bdebe858f4fb7a164d669e858aedbba161796ae858fadb3a1616f68e85dd42bda163cbab685852eb5a162e469685fb0cb9a162d9aa6858ffab1a162cda86858b2abea16132a0b14dd42c5a35b50b15dd4d42d6665d50b0b5d0b666aa169b2aca85849ea2a163cbaf285accc87a7b650b0b6d6942c8c05250b) (ReplayFast.packedGroup 6 0x916cf8ac5a35de2b0b43578ac7ffd9e2bbf45478afa455ee2b0d3d5b8ac32f5ae2b0abd4b8ac248dce2b0d23538ac771d8e2b17c7438ac2f9df62b1fe75d8ac58bdb62b0d6f4d8ac7f7dd62b1f1f558ac34fd962b09b7458ac7b55e62b0af9598ae8c55a62b1f35498ac7ed5c62b6e7d0ff768c56198ac315e28aa0c563e3afd158ff7af4579a2add158f92a7456eef2ed158b21ab45675c61daae68ac33151a2b1d9f7a8afc4656a2b16436a8ac5fe52a2b1df9728ac2c3d4a2b48d7062771456188685158b3dbe4561796b9158ed5b6456eef29915f88c8767bd22b1fff548af7855922b161f448ac247de22b171f588ac211da22b0c47488ac319dc22b0a67508ac7d3d822b08cf408ac22bdfc2b0caf5f0ac91bc1a6dde158400a78563d62ee158b46ab8577e8ace158f6aa38571f8af615d00aad8561902d61585c8a58563f22e6158428a985617f6c6158b53a18563b4efa1586b3ae85619ceda158ef3a6856102eea158493aa856dce6ca1593dba28561abaf2158593ac857d02ad2159629a48561856e2158fdda885612f6c215d40aa08563c86fc1584a1af0562efadc158f2ea705673a6ec1584beab05670decc158b66a3056114ef4158456ad056148ad41586bca50562d52e4158b5ca905610e6c4158639a10561a26f8158b89ae0562c66d815a373a605616167906f40ad03cc1989a8158662b20562d1a88158b92bc0562ff2b015a7f4b4056a92290158f2eb80563c9a73ecd00aefd15802b8fe5400ac2695ffcb1e875ff2c361dbfcb0ba74ff2c253ddfcb1faf57f2c7dbd9fcbe6a5055763f977e8af7e5ddf2adf96196ed7e58adba5f961a4ee7e58503a9f963c6ec7e5851ba1f962c0efbe5f35282cdb77cbbf456df2eeb9537cb0d2f75f2c337d57cb1fc765f2c23bd17cb082779f2c305d67cb0b2f69f2c30fd27cb093f71f2db9cd47cb0af961f2fe79507cb0b6d7ef2cd1057bcb081f6ef2c2e7d3bcb0cc576f2efd155bcb1db566f2f57951bcb0ca57af2ff6656bcb1ddd57e075796198a95e5dfa2b97969cfaa5e5ff72b17962dee85e585acbe7e3f3cb0cc55cf2efd15b3cb5e5d4cf2c3575d3cb0ca554f2c5bdd93cb2c5344f2c30ade3cb082b58f2c296da3cbdee548f2c207dc3cb598950f2dda1d83cbf91940f2c76d5fdcb16b15f72f6c941561dee58b46a7b970192eee59230abb972d8acee58600a3b964d66f6e58aeeadb963dcad6e58aeda5b96162ae6e585e5a9b961acac6e584caa1b963eb6fae5ba4d8350375cb0cc56d72eda9535cbc2e57572c261d55cb0b876572c5e9d15cb0d4f7972c76bd65cb0c6f6972c7cbd25cb1f1d7172df27545cbe1092f2e70b96100282e58f58bf396151abce585ffb73977e8a9ce5d872bb3962dc2ace58f70b3396118e8ce58ae3bd39650fab4e58529b53963ca694e5857cb93961abaa4e58689b1396112684e58f03be3962d66b8e58685b6396126698e58f45ba3965816a8e5f820b239613da88e58656bc39613521f98d872c2a35a1cb0d434872c2ffdc1cb17ff5072c7ffd81cbbf454072e9d95fecb1e9d5fb2c2675becb159d4fb2c570ddecb098d57b2c2e359ecb0af947b2c3575eecb17775bb2f8485aecb09ed4bb2c5a2dcecb4de70f4569d961362c76585a1a1d9760cafb658402aed96120adb658682a6d96160aeb6584d3aad963c5ecb658fb8a2d961846f3658ba7acd9615f2d3658f8ea4d96198ae365855aa8d97fccac365f2b2a0d962ff2fd658efcaf5962beedd658447a75961abaed658668ab5963f6ecd65d132a35962d62f5658b64ad5963b52d5658fa9a55966f9e1f68f2b2c29754acb0c0162b2c5a350acb16cd7cb2c20ed72cb0bcb6cb2c5aad32cb0b6b74b2c286d52cb085b64b2c2eed12cb167b78b2c357562cb094368b2c2df522cb886570b2c359542cb089560b2c270502cb1ec1049c7f996115abe658546b799744ca9e659da7bb9961aa6ae6585a9b39962ea68e658fa9bd996d90eb6658689b59962e2696658449b99961526a6658554b1996122686658669be9961a16ba658ac9b69963be69a658b05ba9963ce6aa658699b29962c9a8a65a5e9bc996a866b2658447b4996100692658f21b89970a321fb8d132c331584cb0a8d4132c5fe5f8cb1df95e32c57ddb8cb088f4e32c3345d8cb97395632c5ac598cb164d4632c354de8cb0b535a32c5d4da8cb1f534a32c31f5c8cb0d135232c5c4d88cb08934232c2a4df0cb09135c32c334db0cb15934c32c77cdd0cb160b5432c79cd90cb0d332a19621963da2f0658f94824e360cbe0656832c2d1d20cbbaa5054f78196198aa065c6d2b01979f4a80658bf3bfe9610cebfa58f8eb7e96bcba9fa585acbbe962e4eafa5855abe5439f4b0ab547d2e5e95ef4b1f1d5bd2c9eddaf4b1f87373965e96198ae7a58b46a9e961686c7a5af2ea1e96194afba58b92aee975b4adba5b739a6e97cd4aeba59629aae961856cba5852da2e9612f6f3a584a1ace963c86d3a58f2ea4e9673a6e3a584bea8e962d9ac3a58bfea0e962e46fda585bdaf6961796dda58aeda7696191aeda59d0582bbb5b4b0bc766d2fe5446bc58da58f58bd696198ab5a58b46b56961a8695a5dfa2b9696140aa5a58b02b1696150e85a58f53be696169eb9a5b739b6696fce699a58f8eba696194aa9a58b92b269616b289a59629bc6962f6eb1a58615b469612f691a584a1b86963c86a1a58f2eb06962efa81a5857cbfa9673a6bea59c37b7a9612fa9ea58f87bba962d9aaea58b54b3a96115a8ea5855cbda96738246e6db52c5f95ad4b82a54b52c76d52949e6a58662a9a97754ac6a5b739a1a964f6efaa5c71297973754b09b16d52c5a35354b0b437552c5dd5554b1f756552c7bc5154bf9b97952c576d654b0bcb6952c32ad254b1f5b7152c20ed454b0a5d6152da7ac2d9982a58463bf2962b8ebca5943eb729614a69ca58f29bb29615f2aca58689b329611268ca586aebd2961a16b4a58499b5296d50e1e06ca52e6295c94b08055252c2a1d894b1ea74252c793df14b16cf5c52c773db14b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16cd6d9add0dd366b7507759ac2575566b1723659ac7b8c759d8b358ffa82313e66b1fff599ac3465a66b0c1f499af4c65c66b168d519ac7ffd866b8635419ac7aedfa6b15bb5e9ac2f2dba6b0c2b4e9ac2e6dda6b095b569ac20ed9a6b093b469ac2dedea6b09eb5a9ac25edaa6b16954a9af58d5ca6b16cd529ac22b58a6b15dd429aea4d5f26b2e9f5c9ac7a3db26b08034c9ac59a5d26b22c105216a4d6151ac93586a9a24d616a6f1358ba9ac4d61a26d1358b89a44d61126e1358489a84d61726c1358669a04d61a16fe358ac9af8d63ca6de35e8aaa78d62c9aee3584c8ab8d618cace358b88a38d61622f635f4d8ad8d7dba242bceb1ac5a352c6b0b43731ac79354c6b785b631ad990d6a3186358600be8d62d1aba3585a1b68d63ffe9a35849eba8d615baaa358aeeb28d63bba8a35e41abc8d6125ab2358596b48d618ba92358b91b88d616f6a2358bbdb08d6179682358fe5bf0d62dd6bc35850db70d62cf69c35863dbb0d63fd2ac358b0cb30d614868c358554bd0d61642b4358f01b50d61a8294358edcb90d61682a4358f60b10d62e7284358ffbbe0d611f2b8359da7b60d6e97a983586a9ba0d6128aa8358689990db906b0c01441ac3315e06b168d581ac2d0da06b1691481ac5b35c06b294b501ac20ed806b0c3b401ac28edffab0bcb5feac7f2dbfab0c2b4feac7caddfab086b57eac5bad9fab0a9b47eac576defab08bb5beac59edafab0c7b4beac5eadcfab0cdd53eac290d8fab2cc743eac7e8df7ab08635deac780db7ab1f0d4deac7a95d7ab1df555eac203597ab0c4545eac2ee5e7ab3b4159ead3b6da7ab1fe949eac3025c7ab0d4151eac784587ab0ac941eac5f05fbab0a895eeac2545bbabcdd54eeac5c45dbab1fd156ead40243e61cdd58f58a37561ae2f5d59e40ad75619a6d5d58532a57562fc2e5d58b60a97561a260992e2eac30050bab09b17ceac5a3573ab0b436ceaefd1533abdad574eac2dd553ab177564eac7dd513ab0b4778eac795d63ab1daf68eac597d23ab1f5f70eac23c543ab1ef160eac337d03ab089d7f6ac7ed57dab0d5d6f6ac2a7d3dab4ffb776ac29755dab16cd676ac20ed1dab0c3b7b6ac2f2d6dab1fcb6b6ac7cad2dab159b736ac2d6d4dab0aab636ac5e6d0dab08db7d6adc1ad75ab1681303576b5613629ad5dfa2bab5725aaaad585f8b2b56158e8ad58b63bcb562f8eb2d58413b4b563f6abf40c96acdb8dc5ab09b1516ac331585ab168d416ac2d0df9abbf455e6afc955b9ab08054e6ac2415d9ab0d05566ac2c1599ab0c87466ac5a9de9ab09a75a6ac5a5da9ab094f4a6ac353dc9ab1ecf526ac5f3d89ab1e2f426ac24bdf1ab1f715c6ac5bc5b1ab0c234c6ac588dd1ab0b2f546af3b1591ab1ff9446ac2275e1ab1659586ac2b3da1ab571b486ad3c6dc1ab2fbd506ac2c3581ab3cd5406ac2b75feab0d5d5faac7eddbeab0b9d4faac2975deab16cd57aac20ed9eab0c3b47aac78edeeab0bcb5baac7f2daeab1e2b4baac5aadceab16eb53aac286d8eab0bbb43aac59edf6ab15ab5daac346db6ab0c7b4daac58add6abc35555aac23e596ab0b7945aac57dde6ab088f59aad986da6ab792f49aacc9f5c6ab098351aac7ba41a71c3559da7a0d561aa6fd5585a9af5562ea6dd558689a75562e26ed558449ab5561226cd5585c9a355619a6f55585e9ad5562b66d5558ba5a55562ba6e5558659a95562f66c5558f29a15566706f955e7c8ae5572caad955e8aaa65561322e9558b4caa5562e22c9558564a2556857af155849cac55616821ed0e8aac200522ab0c0170aac5f8542ab343360aac2a0502ab0aa97f2ac5f04b46dbe558400b7956151a9e55c9c8bb9562c9aae558632b3956142a8e558672bd9561502b6558bf0b595611a2edd0cb2ac57ddccab0b7d532ac33458cab0a43432ac780df4ab08b95d2ade4bdb4ab08d94d2ac2aa5d4ab15d9552ac5f24c86dca5584bea295616520d38f92aefd1564abbc55692ac2e4524ab1dfb712ac5b9d44ab1fe7612ac305d04ab089d7e2ac7ed4dd55bc55d62ab7156144e9c558ed3bb15617ceb5b8d62ac596598abd455462ac7fede8ab09875a2ac771d23d1d455dfa2a5157252ae455fc2aa915611dec455869fa115617aedee8fc2ac200570ab0cc56c2ac5a3530ab0b43742ac7fe550ab089d642ac7ed510abc295782af120560ab0d19682ac333520ab0d3d702ac32f540ab0abd602ac5af500ab162f7fcac35bd7f2b0b5f6fcac25353f2b174d77cac7fbd5f2b0a4367cac59ed1f2b1e7b7bcac25ed6f2b0d7b6bcac2f2d2f2b1fcb73cac30ad4f2b0a2b63cac32ad0f2b1dab7dcac246d772b0b9b6dcac7d6d372b08ab75cac586d572b1d9b65cac5d6d172b0bdb79cac56ed672b15eb69caddde5272b785b71cac24f5472b1d9f61caf3a55072bde957ecaced3d7b2b0d536ecac2d4d3b2b175376cac344d5b2b171366cac224d1b2b09137acac334d6b2b0bd36acac5d2d2b2b159372cac574d4b2b0cb362cacce0d0b2b91957ccac7c35732bfa956ccac2035332b0b0f74cadab0d532b0cd164cac5f05132b0a8178cac2995632b17e168cac5f242d81919584d8b86563deaa1958686b0656101281958f2abfa562d12be9584888d4d3bd2b08f94f4ac2de5dd2b0b0f574ae3a54189dce958acaa10831d2b09b17b4ac33156d2bfa956b4ac7bd52d2b0d0d734ac20254d2b1e55634ac2d150d2b0b89043c7ea561802ba9584d8b6a56198a9a958f86baa56101aaa958404b2a56130a8a95869cbca561672b2958ae0b4a57f042506ac94ac7d5dc52b0c6f514ac7f7d1831c295844ea0a5640fe6eaafe4ac7ffd792bb2c56e4af2255392b0a59764ac2565592b0927664ac32dd192b1eb77a4ac2add692b1f376a4ac349d292b09b7724ac34dd492b1617624ac281d092b1e377c4ac28dd712b16076c4ac58dd312b0c37744ac7b55512bc9c54a8c722566dc688958fffbc2573e2ab0958ffdb4256144e9095854bb8256132ea0958bcbb02563eae809584ebbfc562c2ebf1586aeb7c575f4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b6e86c59ed3a1b08ad7686c29b55a1b086d6686c7fa51a1b4edb7a86c290d6a1bc7f56a86c79f41951950d8400b94363d62a50d84d8b1436198a850d8b46be4361686b90d85ffb64362d22990df3faba436173aa90d85aeb24363eba890d8ed1bc43610c6b10d8b66b443611ee910d841db84361876a10d851db04361796810d8fe5bf8361856be0d8595b783616d69e0d8b75bb8361436ae0d854db38362bb68e0d8b3dbd83618f6b60d8bd5b58363d4a960d8f86b98361486a60d8424b18363c06860d85dcbe8362b72ba0d8404b68363fd29a0da76dba8361432aa0df13ab283616728a0d8604bc8361592b20d8bb0b483612a2920d8be0b8837e81aa20d9da7b08363e62820d84e2bf0363fa2bc0d86b8b703619a69c0d8b69bb0361a26ac0d8449b303611668c0d8f899b403e81b1eb15a06c354da81b3de94a06c344dc81b17113e8f69036151ac40d85ffa10361592f80d8494ae0361652d80d847ba6036121ee80d8f82aa03611f2c80d8668a2036769ef00d86a9ac03616a6d00d8ba9a40361a26e00d8b89a80361126c00d8489a00361726fff58669affd62b66dff58685a7fd62ba6eff58659abfd62f66cff58ec5a3fd63ca6f7f58b26adfd62bb2d7f59299a5fd63f5208d8f3fac22b54feb1f5d56fa71fd6151a87f585ffbefd62ffebbf58fffb6fd62c529bf58487bafd611f2abf58668b2fd6769e8bf586a9bcfd616a6b3f58689b4fd62e2693f58685b8fd62f66a3f58ef9b0fd62c1683f58b26bf7d76eeabdf58632b77d618fa9df58442bb7d615ea0c34d6fac33159beb0b4346fac2ffdebeb08f75afaee3d5abeb0bcb4afac772dcbeb1dab52fac246d8beb089b42faeb3d5f3eb0b9d5cfac768db3eb08634cfae07d5d3eb09eb54fac57ad93eb25ad44fac30ade3eb0a2b58fac2035a3eb169b48fac35edc3eb1ea550fac290d83eb08030462607d61802fef584d8afbd6198adef585ffa7bd7526aeef58ff4abbd69db6cef5850ca3bd6769ef6f5974fadbd61592d6f586a0a5bd6138ae6f5847ca9bd63f1ec6f58690a1bd6121efaf58401aebd618f2daf5853ca6bd61486eaf5851caabd6168acaf58f3da2bd61012f2f58fe5acbd618d6d2f58544a4bd63bc2e2f58b4ca8bd61166c2f58659a0bd61566fcf58689af3d62e26dcf58449a73d61226ecf58b29a7f4359eb0c01667ac2ffd19eb16697a7ac79a569eb1f8f6a7ac350529eb3e9f727ac291549eb0b41627aea4d509eb5bdb7c7ac77d44b59b8f58b75b63d6153698f58aedba3d62cf6a8f58f86b23d6101a88f58662bc3d61686b0f585ffb43d63b4690f58431b83d61486a0f58f52b03d6100680f58462bfdd63f1ebf75864db7dd67d3e9f758fe5bbdd62f96a934d7bac2de46a19cf758662a3dd61492f7758586890936eeb0bff6bbac2b252eeb162973bac243d4eeb0c7d219071dd6198a87758fffbedd7f92abb7585b4b6dd62eb29b75d5babadd63daa33aed5bac26c596eb1fff45baefd15e6eba2b559bafb5d5a6ebf97549bac3385c6eb0bf151bac5fc586eb0bfb41bac311dfaeb0ac75ebac5b1dbaeb17c74ebaf06d4104ded7584d8ab5d63ffecd75dfa2a35d61722f5758af8ad5d63be2d5758efda55d614cee5758b73a95d63dcec5758ff3a15d7836a0c16fcbac7ffd72ebbf456cbacdb8d32ebe17574bac261d52eb1da764bac353d12eb0caf78bac76bd62eb0c6f68bac5dbd22ebc1b50477785d61362a1758662b05d616868175dfa2bf9d7756abe75cedab79d63fe29e758402bb9d6120aae758682b39d6160a8e758643bd9d62d4eb6758b4bb59d6129e96758f67b99d63c5ea6758497b19d63ee286758b78be9d61846ba758b11b69d6165e9a758ffcba9d6113aaa758b2cb29d7a76a8a758ba7bc9d784eab2759d08b01d3a4eb0d41493ac2d041501e275a76da89d619521fe8e13ac5a3504eb1e4d7e3ac2b3d78eb15dd6e3ac24f538eb1ebb763ac26ed58eb15bb663ac2f2d18eb1fcb7a3ac30ad68eb1dcb6a3ac20ed28eb093b723ac5eed48eb09eb623ac25ed08ebd9357c3ac250d70eb1e436c3ac223d30eb177d743acfa7d50eb0a31643ac2de510eb0d53783ac344d60eb0a45683ac56cd20eb0873703ac5ae540eb65e10fac701d6180280758b46bfed6127abfb5852eb7ed65ea69fb58b66bbed61076afb5861db3ed63c768fb585e5bded63f96b7b58f15b5ed62dd697b5850db9ed62cf6a7b5868db1ed618f687b58b15beed61286bbb58f21b6ed616fa9bb58f01baed664faabb5bc97b2ed63dd28bb58590bced61272b3b58f6083503a76b168d49dad98adc76b47cb51dac24f5876b0d5d41dac2975fb6b1fb75edac5b35bb6b0a6d367d676d6198aedb585a1ab6d77e8acdb5f2daa36d61246f5b5869fad6d63ff2d5b5844ea56d70a2a31e2f2dac33154b6bbf4562dae66d50b6bb1b57cdac289d736b0d676cdafc6d4102d99b58662ba6d77e8aa9b58ffdb26d6128e89b58fe3bc6d63ff2fdb8d8daefd15a36b81b548dac795dc36b1f5750dac2f5d836b089d3c96606d77e8afeb5f75aafad6113adeb59180a7ad619be6e72f75ac33155d6bbf45675af9ad51d6b0cdf7b5afe6e56d6b1ff96b5ac2f6d2d6b30d30bed79ad6198aa6b5dfa2b1ad6a29a86b5fedcbead63ff20c3edd5ac7ffdb56b0a1f4d5ac587dd56b091f555ac5c7d956b1f1f455ac211de56b0c67595ac5e5da56b1f4f495ac233dc56b08af1c4768ad6198ac2b58fffa0ad77e8afcb58f9aaf2d78baadcb5850fa72d62c3eecb5848fab2d61a3eccb58b8fa32d63e3ef4b58423ad2d6188ed4b58633a52d614cee4b58bcba92d63e9ec4b58467a12d6115ef8b58657ae2d6113ed8b58ffca62d6113ae8b58fdaaa2d65a5ec8b5f85aa22d63cb2d0b4f85ac7ffd616bf335685ac59dd216b0c1f705ac5a35416b0b43605accccd016b168d7f9ac2d0d7e6b1ebb6f9ac56ed3e6b1dbb779ac2f2d5e6b0c2b679ac28ad1e6b1dab7b9ac2e6d6e6b095b6b9ac20ed2e6b0b7b739ac27ad4e6b1e9b639acb31d0e6b16957d9af58d5766b) (ReplayFast.packedGroup 6 0x852d8b22be4b63c8ab92d8bfa85cd3b25b0bff4c96e9f35d25b16b75496c2565925bd22d4496c2fbde25bc1095896c7ed5a25b9ecd4896db9cdc25b09435096c790d825b1ebd4096c5a35fc5b0af95f16c2ad5bc5b3b4f4f16c354ddc5b0b535716c5d4d9c5b1f534716c344dec5b17135b16c224dac5b0a934b16c244dcc5b0cd35316c342d8c5b15934316c77cdf45b160b5d16c79cdb45b0d334d16e1c35d45b0a8d5516c2ffd945b08ad4516c200de45b164d5916d50cc3f1dd22de562a48b62d1ae22d85a1a88b617fec22dfc16a08b7305afc2dbbbcaf0b63b56dc2d8bd5a70b63f56ec2d857cab0b78b82cc2d85e5a30b61856f42d8f15ad0b63f1ed42d8b3da50b61476e42d867da90b63c86c42d8ffea10b61006ceccfc16c2ffd705b09436c16e9b353d99982d85ffba0b6133ea82dde2cb20b62d1a882d85ffbc0b73d9ab02d9359b40b6dce6902d8f21b80b62bb6a02d85e5b00b616f6802df7e6bff362d9abfcd8401b7f363f1e9fcd86bcb1703df9b0b4357e6c2ffd9f9b097d47e6c59f5ef9b090f5be6c5c8daf9b1f794be6c7ff5cf9bc5c10fc769f361802c7cd8b46a1f361686fbcd85ffaef371d9adbcdfb9ca6f3617deebcdd766aaf36dce6cbcdcf66a2f361286f3cd8f21acf36133ed3cdc4e6a4f3658a6e3cd9359a8f361856c3cd8aeda0f363ed6fdcd8575af73613d6ddcd845aa77361796edcd85bdab7374b9acdcd8f26a37362cfaf5cd8b96ad7362e46d5cd8ff4a57362c32e5cd8ffe8d1bb4b9b168d62e6c2d0d0b9b16cd7ce6c22b5739b17fd6ce6c79b5339b172374e6c7fa5539b4edb64e6c7c8d6a1989cd8662bc7361686b1cd8524b4736eef291cd8fd5b87363c56a1cd867db0737fd9a81cd8ed185c8bfd9b0b435f66c238dbd9b1f63121267b362cf6eecdbd4a825eb5d9b0bff536673b36c2ae16ccc766c2ffded9b1f355b66c7ed5ad9b0bef4b66c5965cd9bc6cd5366ef164133dc6cd8600a1b36198afacd8b46aeb361686dacd85ffa6b36133eeacdfd86aab37411acacdef26a2b36115af2cd8f26acb37fa9ad2cd8b91a4b3616f6e2cd8bbda8b363ef6c2cd867da0b361796fccd8fe5af3361856dccd8f15a73362dd6eccd854dab3362bb6cccd845da33361776f4cd8b3dad3361936d4cd846da53361056e4cd8fd5a9337819ac4cd8521a133610daf8cd8f36ae3361006d8cda76da63363f1ee8cd86a0aa3367d3ec8cdab2da2337526af0cd8686ac336101ad0cd847ba433757a2e0cd8462a8336170a1ea4e066c3315019b0b7d7fa6f5d357e9b0d0d6fa6c20353e9babd177a6c26155e9b1ea567a6c23151e9b16697ba6c7fa56e9b1629046e75d361362974d8662b9d3617fea74d9c70b1d361012874d8b44bed37e69abb4d8f1cb6d362c529b4d8f52bad3611eeab4d85a2b2d37526a8b4d974f87e3be69b168d59a6c7fa5a69b161949a6c2aa5c69b0a6d51a6c96d5869b1e6941a6c2d045a59fd4d8662af5363feadd4d85eea75362ffaed4d9212ab5362d12cd4d8fa2a35367e5af54d84f1ad5364d5ad54d85e5a55362df6e54d8f7da953613f6c54d854da15362bb6f94d85ddae5362cf6d94d8fe5a65361856e94d8515aa5363d4ac94d8f86a25361486f14d8be5ac5361876d14d859da453619b6e14d85bea85363c72c14d9160a05361552fe4d92daaf9361682304cef26c30053c9b0cc57726c5a355c9b0b436726e3e351c9b16cd7b26c20ed6c9b0c3b6b26c28ed2c9b1e3b7326c2f2d4c9b1fcb6326c30ad0c9b1e2b7d26c5bad749b0a9b6d26c2eed349b167b7526c33ad549b0d1b6526c236d149b16fb7926c7ded649b162b6926c5c8d249b1ff57126ce115449b16896126c7d15049b1ea57e26eb135789b0a436e26c7d8d389b565b7626ccbd4b46dac4d8400b313618028c4d8f58bd136198ab44d85ffb51361306944d85beb91363c72a44d84f1b11363d0a844d861cbe1363fd2b84d8b0cb613615ba984d847bba1361552a84d8590b21361a82884d86b4bc1361682b04d843cb4136e97a904da15eb81363ba2a04d8b62b01363e62804d8ba8bfe361ae2bf8d8569b7e362da69f8d8b89bbe361126af8d8f59b3e363e265836c7c6c2d0def1b1ecd5bc6e9035af1bfd8d4bc6c5badcf1b09eb53c6c57ad8f1b0bcb43c6c30adf71b0a2b5dc6c2e6db71b1f5b4dc6c2dedd71b0bdb55c6c35ed971b172345c6c7fd5e71b249d59c6c7c35a71b168d49c6c2d0dc71b092d51c6c5655871b0a4341c6c7d8c9935fd8d8600af636198add8d8b46a76361686ed8d85ffab6362d22cd8d8ff4a36362c32f58d8554ad6361642d58d8496a56362ebae58d847ba9637b51ac58d8b91a163616f6f98d8bbdae6363ef6d98d85e5a66363f96e98d8615aa6361656c98d850da26362e36f18d854dac6362cf6d18d8675a46361056e18d8bb0a86361486c18d86b4a06361682fe8d8f60afa363b72de8d85dca7a362e72ee8d8f52aba36121ece8d8422a3a3611f2f68d8604ada36769ed68dba5ea5a361aa6e68dd49aa9a37e81ac68d8fe8a1a362e22fa8d8689aea3611ca3b04ed46c3315351b1ff57546ef235551b0bcb6546c23ad151b0d697946c7ff5651b17456946cfcb5251b0a437146c25ed451b0c2b6146c2f6d051b38e17e46f3a558919bc8d85a1b723617fe9c8d8b48bb2361656ac8d8b3db32362ec28c8d8521bd2361682b48d8fb1b52363ffa948d9212b92363f1ea48d8b44abdd3891b0c014246c26c5f11b1dcb5c46c76adb11b0b9b4c46c7d6dd11b0d415446c2025911b785b4446c5955e11b1e555846c2d05a11b16894846f96e5c11b16c53a5e68236198ac08d8b46a02361686ff0d8524afc36eef2df0d8586a7c379eeaef0d8ed5abc363f56cf0d9c22a3c361796f70d8f15adc362cf6d70d867da5c362e46e70d8fb1a9c3617bac70d8521a1c36125a16ccfd86c3315761b168d6d86c2d0d361b17c37586c7c8d561b16f56586e5435161b0a497986ddde5661b0b0d6986f3dd5261b1dab7186c8915461b249d6186ce115061b0bcb7e86c5b357a1b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa1d770ec56855c3b961d670ef63b51c3b0d677b0ec295d6c3b16cf6b0ec26bd6831961d8b4eb987615cea61d8babb1876179e861d8437b5fa3f43b0bff5d0efa875b43b17574d0ef1dd42fbdea1d8662aa87617feca1ddfa2a2877e83af21d8f24ac876100ed21d8b13a4876192ee21d8f4ba887614aec21d866ba08763baefc1ddc76af0763daadc1db739a7076ab3eec1dcf66ab0764f6ecc1d84a1a30762e4aa444fa0ec2ffd683bc7756a0ee91b5283b0a3f720ec7b1d483b09c7620ec279d083b15e77c0ec2b5d703b082f6c0ec30bd303b166f740ec79bd503b1e5f640ec257d103b0bdf780eee3b5603baecd680ec3315203b168d700ec2ffd403b6e73600ee7b35003baaed7ff6edfb57fdb0a596ff6c25653fdb16b777f6c7fe55fdba7cd67f6c590d1fdb17ad7bf6c2c742d99b7ed8662b5fb617fe97edcf76b9fb617dea7edfb9cb1fb75e5a87ed8b5bbefb7615abbed8621b6fb612869bed9629bafb62efaabed8f3cb2fb62ff28bed8efcbcfb61856b3ed8487b4fb63f1e93ed852db8fb614f6a3ed8546b0fb6146283ed8668bf7b6156abded8f98b77b72e729ded86a9bb7b616a6aded8ba9b37b63ea68ded8689bd7b62e26b5ed8449b57b6152695ed8489b97b619a6a5ed8439b17b62fe685ed8f05be7b62b26b9ed8ef9b67b62c1699ed8f39ba7b61a66a9edf8f6b27b6115a89edf44cba8b3e3db0a8d58f6c5a35a3db17ff48f6c5b35c3db1e0350f6c7b3583db6c5940f6c298dfddb164d5f76c7d95bddb1da9133067bb62d1aeeed8bf2abbb70ddaceed84a1a3bb62c86f6ed8bd6adbb62d9ad6ed858ea5bb7b5dae6edbbbca9bb7b3f2c6edb45d876ab0ddb0cc57d76c7c9575db1ff96d76cb14d35dbd9f97576c30ac2e55aaed8662b2bb617fe8aede276bcbb63cf2b2ed8f92b4bb63ff292ed8bfcb8bb63bf2a2ed9629b0bb62d6e82ed8487bf3b63f1ebced8615b73b612b29ced8415bb3b614b6aced85ffb33b7a9da8ced8621bd3b75e5ab4eda46b82fbba9db0bff4a76c2e0dc9db80c95276f170417ddc4ed8b46a13b61286f8ed95948590b71db1ebd74b6763b617fe98edf876ba3b613cea8ed866bb23b6105e88ed8b37ad063e1db1ed55876f75b5a1db9b6d4876fedb5c1dbf76d5076f7db581dbaf6d4076c2015fedb16a75fb6c253d6831df6d85c8a7db63d4eef6d85d3ad0635edb6e7367b6d567d1edb9ecd4bb67ddb6134ab76d8ed3b5db63c9eb418cbb6efd15cedbee7953b6f2db58edb081743b6c34bd6831fb6d85fdaedb6150edb6d86c3ad06336db0a2775b6c2a5d56db09975a0c72db6198a8b6d93dbbcdb7d02ab36d9629b4db61856936d8415b8db614b6a36d8fddb0db7eb12836dd40abf5b67aa6bd6d8baca1643badbbf454eb6c7925dadb080756b6c589d9adb0c9746b6c7a5deadb1dd75ab6db9cdaadb9ecd4ab6c9eddcadbda4552b6fa0558adb1e5d42b6d3fa5f2db3e135cb6d3d35b2db0c2b4cb6c7eed5029e96d8400aa5b6198ac96d8546a25b617fef16d8bffac5b77e8ad16dc936a45b63c92e16d84a4a85b61a92c16d8ba4a05b6100efe6d8b13af9b6192ede6d8f4ba79b612aeee6d866bab9b63baece6d8f6aa39b73d9af66db739ad9b6ab3ed66d93dba59b7d02ae66d8b2ca99b7488ac66d8b92a19b62eb2fa6d8f21ae9b63cbada6d850ba69b62efaea6d9ce9aa9b670deca6d8b8ba29b61af2f26d8522ac9b63ed2d26d9ad682ae324db17ff7136e91b544dbb46d6136f1dd504db0adf7e36c277d78db17476e36c7d1d38db1f677636c239d58db0d576636c273d18db15cf7a36c2ebd40d9b46d85ffb51b6147e946d8b37b91b617bed86cd236c2ffd88db17ff4236efd15f0db1e3f5c36f1dd43bbdd86d85ffa61b62ffee86dc036aa1b63dbec86d8ba3a21b63e8ef06d8fb3ac1b611ced06d86aba41b6139ee06d8ae7a81b62f5ec06d8bcf956db00db168d7fd6c2ffd7f5bc7756fd6c7b1d3f5b09c777d6c279d5f5b15e767d6c2b5d1f5b082f7bd6c30bd6f5b1e6f6bd6c797d2f5bd0ad73d6f4eb54f5b162d63d6feeb50f5b09594dd67eeb62d1abbad85ffb6eb7175a9bad8b5bbaeb6183aabad8b66b2eb74d9a6e72c5d6c2be5e75b1db5373e6ceb62e8a1722e9d6c2ffd275bb0ad71d6e9b35475b0cc561d6c2a35075b0bff7ed6e7b357b5b6e736ed6cb14d3b5b0c2b76d6eb2b55b5b16b766d6c7fe51b5ba7cd7ad6c790d6b5b0a596ad6c30952b5b0d5972d6c5df54b5b08f762d6c22d50b5be6ad7cd6c7b35735b097d6cd6c243d335b1f0574d6c3345535b08f964d6cb5ed135b0d5378d6c2d4d635b175368d6c344d235b171370d6c224d435b091360d6c334d035b15b37f56c21cd7d5b0d0b6f56c5d2d3d5b15d37756c32cd5d5b17b36756cce0d1d5b164d7b56c2f656d5b08d96b56c28c52d5b1fa904dc79ab6151aa6ad8b46b1ab617fe86ad8b66beab66c26baad8456b6ab610069aad8fc7baab6133eaaad9359b2ab62bb68aad85e5bcab616f6b2ada768b4ab63cfa92ad8487b8ab612f2a2ad8f82b0ab619a282ad9da7bf2b72e72bcad85a9b72b62c9a9cad8b89bb2b63f922ad4d656c3315995b0bff4656c2565e95bc4ad5a56c79e5a95b17f94a56c77e5c95b090f5256d235c3f1dc4ad85a1a12b617fef8ad8f21ae2b6133ed8ad9359a62b62bb6e8ad85e5aa2b616f6c8ade7e6a22b62d1af0ad85ffbff33615b9f2d0662742b617fe90ad85f7b82b78212a0adfb9cb02b73d9a80adb739bfcb62d6ebf2d84acb7cb75e5acf2ccf96c7c95de5b0ca56c966bcb7a212168ce796c2be51e5bb72d7b96e04b43c85b72d8662b5cb617fe972d8bfcb9cb63bf2a72d8487b1cb63f1e872d8668becb6151abb2d8bffb6cb614629b2d855abacb62e62ab2dcb9cb2cb61aa68b2d85a9bccb62ea6b32d8fa9b4cb61a26932d8b89b8cb61126a32d8549b0cb61226832d8669bf4b610e6bd2d8bf9b74b63c169d2d8ac9bb4b63be6ad2d8b05b34b63ce68d2d8699bd4b6a866b52d8b26b54b63b52952d8efeb94b619d2a52d84dcb14b62d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa3d8be0b28f619ca8a3dd718bc8f62c9ab23d8f66b48f7987a923d8f3eb88f7b87aa23d8531b08f62e46823d85bdbf0f61796bc3d845d82373b87b17ff4e1eefd15d87b17f5561ec2ff42e69cc3d8600a30f61486f43d8b3dad0f63cf6d43d85e5a50f63f96e43d8ee5a90f62c36c43d86a0a10f61a521f38fc1ec2005707b168d6c1ec7745307b0c31741ec2a05507b17e1641ee7f45107b0991781ec22b5607b0911681ec5b35207b0c49701ec25f5407b166b601eceb8c1485803d8546bff761a86bfdd85a1b7f7617fe9fdd8bffbbf761076afdd861db3f7614768fdd8f1dbdf761796b7dd8fe5b5f76185697dd8f15b9f762bb6a7dd8b3db1f763cd687dd868dbef7611b6bbdd8b7db6f763ef69bdd8b15baf763e1aabdd847ab2f762dea8bdd8b91bcf7614c6b3dde0eeb4f765d3e93dd9da7b8f763f1ea3dd85e2b0f762d8a83dd84e2bf7763ffabddde3ceb777614869ddd84f1bb7763d7aadddd0eeb377619a68ddd8569bd7762da6b5dd8f69b57761a2695dd8b89b97761126a5dd8f49b1776159685dd8ff9be7761216b9dd8b85b6776199699dd8bfaba7761786a9dd8ad1b2776139a89dd8b26bc77611cab1dd8f56b4776155a91ddf2dcb8777473a1734d0eee2e743d61c1dd86a9a077616a6fedd9a9aafb76857adedd8689a7b762e26eedd8588abb7611a2cedd8bf0a3b7619a6f6dd85e9adb762e96d6dd8ae9a5b77e81ae6dde7c882c234dbb1eb1636ec33150dbb168d7d6ec2ffd75bb0b6d6d6ec7e0d35bb0d83756ec2c7555bb0c1d656ec5b3515bb083b796ec30ed65bb0a3b696ec58ed25bb1e3b716ec2f2d45bb1fcb616ec30ad05bb0a2b7e6ec78ad79bb086b6e6ec286d39bb0a9b766ec576d59bb0aab666ec79ad19bb0d1b7a6ec326d69bb179b6a6ec236d29bb16bb726ec5bed49bb17ab626ec7ded09bb0c1b7c6ec58ad71bb77796c6ef127531bb099f746ee997551bb0d53646ec2d4d11bb1753786ec7d4d61bb0d13686ec5c4d21bb0893706ec2a4d41bb0913606ec2e4d01bb0cd37faec2f4d7ebb0d0b6faec5d2d3ebb159377aec574d5ebb083367aec32cd1ebb1d8b7baec794d6ebb1e736baec2bcd2ebba55d73aec2b654ebb1f8f63aec2de50ebb0a317daee357576bbc95d6daec249536bb0d5975aec2fa556bb992965aec23dd16bb0d3979aec7b1566bb090f69aec334526bbbd5d71aec5a2546bb0d7161aed0af506bb1fe17eaec2995a329bd5d8f58b757613629d5d8404bb576708aad5d8604b35763bead5b8c6aef9575eabb0cc55aaec2d0daabb080d4aaec7d146d59e55dc59a8e1134abb1eb162aec26c50abb0cc57caee797572bbc95d6caec311532bb0b4574aec202552bb7cc31c2272576198a895d85a1bc5763d4ab15d8b82b4576e3a2915d8b91b85763feaa15d9c22b05763e1a815d84f1bf9762d12be5d847ab797615bae59ccf2ec3315dcbb0bff572ec30959cbb0d59472ec57a5ecbb08f75b2ec7ee5acbbcf914b2eef955ccbb16d9066c69976198ac65d85ffa19765d3efa5d9da7ae9763f1eda5d8b62a697611f2ea5d8487aa97784baca5d8612a2976124af25d8af4ac97617d2d25dad71a49763e72e25d8ee8a897612a21f30e12ec200504bb1eb17e2ec26c578bb0b436e2ec2ffd38bbd49d762ec23dd58bbc79d662ec5c8d18bb1f237a2ec5bd568bb71d16a2ec2e7528bb1f0d722ec77d548bb080d622ec202508bb17dd7c2ec302570bbaf9d6c2ec35c530bb0cd3742ec5b4d50bb0d13642ec224d10bb0993782ec7c4d60bbbf9d682ec7cc520bb0c31702ec2a0540bbfe9d602ec299500bb17e17fcec2b242d81bf9d84a8b7e7611a29f9db91bbbe762f822a40d7cec7f459f3b171147cec5625ef3b1f315bcec2f4daf3b09514bcec344dcf3b0a8953cec294c93c5c79d8f58a1e76198afb9d8ffaaee762e8adb9d9c22a6e7613c6eb9d8b44aae7615bacb9de1cea2e761ae2f39dfe4eace762ea2d39d8554a4e763e62e39df2dca8e763ba20c48e1cec2005073b0c017ecec2b4d7b3b16d36ecec5c4d3b3b089376cec7acd5b3b1f1366cece9b51b3be5b97acec31656b3b0c496acec2c452b3b1e31693a796763d62a59d86a9b167616a6859d8689be6762e26b99d8489b667619a6999d8b99ba6762d66a99d8685b26762ba6899d86b8bc6762ea2b19d8584b46763d22919d8ff0b867617c2a19d8f0cb06765482819d983687e63fd3b08015f4ec7ac5bd3b0a8d4f4ec2ffddd3b17ff574ec7ffd9d3bbf45474eced3ded3b09c55b4ec23e5ad3b090f4b4ec7ce5cd3b0951534ec7cc58d3b1fd1434ec35c5f53b0cd35d4ec5b4db53b0d134d4ec224dd53b08b3554ec57cd953b0a0b454ec312de53b1f13594ec2bd5a53b0a81494ec2995c53b17e1514ec30d5853bde31414ec7f342d31fc9d8f58af276198adc9d8ffaa72762e8aec9d9c22ab276b5c6cc9d8b44a32763ba2f49d86b8ad2762ea21f30ea4ec3315293b0b43724ec7d75493bb3ad25c971277813a849de44ebe2763ee6b89d8679b62761a26989d8449ba2761226a89d8f29b7363913b0801444ec2a35e13b1615584ec7855a13b08e5484ec3395c13b0c65504ec29947205c09d8669a02762da6ff1d8689afc761126df1d8529a7c763ee6ef1d8f89aac635e3b0bff678ec7ffd1e3b1e497b8ec201d6e3b16276b8ec325d2e3b1e97738ec2e5d4e3b0a57638ec5d5d0e3b0cd77d8ec7b55f709bb1ddfa2b6c762b429b1dcb0ebac77923aab1dcf0eb2c763e6a8b1de18ebcc77263ab31d8eebb4c763f6afe90c98ec2ffdc63bc8ed518ec7b55ba39c31ddfa2a0c76102efd1d8fdaaf4762cc21fa6ee8eed8753a3bbf45768ef94755a3bb419668ec20151a3b08877a8ec773d6a3b0d2f6a8ed73152a3b089d70fc79476198aa51ddfa2b14763d0e851d84a7be4763f5eb91d8fb7b64769292991d8fdaba476113aa91d8bacb1203923b1fff448ec247de23b0c67588ec2e5da23b1f4f488ec22bdafd1e11d85ffa847617cec11d8f6ba04762c5efe1d86b7af8762c7ede1dda0cb1dd33c3b) (ReplayFast.packedGroup 6 0xd537e01c2d4d780717536e01fd03538070d137601c5c4d580708936601c280518070b117a01c30c5680709136a01c334d28070bd37201c5d2d480715d36201c32cd080733837c01c56248579b8038f58b600e17fe9803974fba00e769ea8038fc7b200e2d8a88038b34bc00f5f3ab003853cb400e1ae290038ee8b800e1262a0038b69b000e3e6280038be0bfff61126bffd8468b7ff63e262a40cffec2005dffb1eb157fec26c59ffb0d4347fec2d0deffb0bff5bfec5df5affb09834bfefbbf5cffb083b53fec30ed8ffb0a3b43fec78edf7fb0bcb5dfec7f2db7fb0c2b4dfec78add7fb086b55fec2aad97fb179b45fec236de7fb16bb59fec5eada7fb1f7b49fec58adc7fb080951fec5c8d87fb0c0941fec7c8dfbfbc1fd5efecba7dbbfb3b4f4efec7e3ddbfb0bc556fec5b159bfb080346feebe75ebfb17dd5afec35c5abfb0cd34afec2b4dcbfb16d352fec7b4d8bfb0d1342fec5c4df3fb08935cfec7a4db3fb0a534cfec272dd3fb1f1354fec332d93fbbf9d44fec2f0de3fb1f3158fec5d8da3fb0c3148fec5b75c3fb0a8150fec5f853fa1c1fd86a9a07f7e81afefd8689afbf619cadefd8618a7bf62fe61734f77ec7ac55dfb0a8d677ec5a351dfbe2fd7b7ec354d6dfb0b536b7ec344d2dfb1713737ec2e4d4dfb0cd3637ec342d0dfb15937d7eeb1f575fb0d716d7ed0af535fb0c09757ec5d4555fb1fe1657ec299515fb84fd797ec5b0565fb16cd697ec20a525fb08ad0b2678bf62d1aa2fd85ffb0bf65d3e82fd9da7bf3f63f1ebcfd8b62b73f611f29cfd8401bb3f6121eacfd8b66b33f63d9a8cfd8594bd3f709fab4fddc7eb53f63fa294fdd7ceb93f63e62a4fd8535b13f612a27fb2c27ec2d0df1fbabd112226e3f61802d8fd8f58a63f61362e8fd8546aa3f62d1ac8fd85a1a23f77e8af0fd8604ac3f61ae2d0fd8669a43f615a6e0fd8b69a83f61a26c0fd8b89a03f61126ff7d8fb9afdf62be6df7d8505a7df61896ef7d8ff9abdf63e26cf7d8b85a3df62c9af77d8472addf75c62d77d8f1aa5df61682e77d8532a9df611a2c77d8bf0a1df6142afb7def18aedf63d5adb7d8656a6df63e46eb7d8b91aadf616f6cb7d8bbda2df63ef6f37d85e5acdf63f96d37d8615a4df62dd6e37d850da8df62d76c37d8415a0df794aafd7d8f9caf5f62fbadd7d86a0a75f63b72ed7d8b84ab5f6157ecd7d860ca35f62e7ef57d859fad5f62bfed57d8b90a55f63d7ee57d8f7fa95f6117ec57d84dfa15f615fef97d8adfae5f611fed97d8edfa65f6177ee97d8bdfaa5f63f7ec97d843fa25f61a5af17d8f9fac5f618fed17d853fa45f62cfee17d8f3fa85f612fec17d86bfa05f616fefe7d8bbfaf9f63efede7d865fa79f619feee7d8aeaab9f62dfece7d8b5fa39f63bfe09fefb3ec5a356cfb0b436b3ec2ffd2cfb3845733ee4ef54cfbe87d633ee29f50cfb2e9f7d3efacf574fb1f8f6d3ece38534fb1ffd753ec200d54fb15db653eca9142d998a7d8f58bc9f61aa6b27d8689b49f61226927d85c9b89f619a6a27d8685b09f758fa827d9a9abf1f6857abc7d86b8b71f799b29c7d8468bb1f618129cbcd63ec7ac598fb0a8d463ec5a35e8fb0bff5a3ec56c5a8fb1fd14a3ec5c45c8fbf40d523ec339588fb1e21423ec21a5f0fb17a95c3ec5935b0fb1f8f4c3ec7b347815e87d85ffaa1f61486c87d8f5ea21f7877af07d8487ac1f611f2d07d8668a41f63e0ae07d9da7a81f61aa6c07d85a9a01f62ea6ffbd8fa9afef61a26dfbd8b89a7ef61126efbd8549abef61226cfbd85c9a3ef619a6f7bd8b59adef62b66d7bd8685a5ef62e96e7bd8ae9a9ef61966c7bd8bd9a1ef66706fbbd8579aeef617b2dbbd8feca6ef611b2ebbd8be4aaef66186cbbd8518a2ef6857af3bd9520acef660dad3bd8b888c193277b09b171dec59ed477b309d04bd70ef6136283bd8b46bf6f61686bdbd84beb76f63cfa9dbd8b66bb6f7ab7aadbde0f8b36f62e468dbd8404bd6f616f6b5bd93968e383ab7b09b14adec2f75cb7b09e352decfcb58b7b2ce90b7d616f63d62f9bd84d8ae6f62d1ad9bd85ffa66f62d12e9bd85b8aa6f6101ac9bdc01ea26f74a7af1bd86b8ac6f62ea2d1bd8ff0a46f7fe7ae1bdce5ea86f65d3ec1bd9da7a06f63e62febd8fc7afaf62d8adebd847ca7af63ba2eebd8618abaf6121ecebdf55ea3af61486f6bd84beadaf62d9ad6bd8456a5af62cd2e6bdf1e8a9af6b5c6c6bd8449a1af61636fabd999aaeaf61856dabd8488a6af612d60c48f55ec59ed557b097b655ec2f2d157b0c2b795ec59ad657b091b695ec7d6d257b0b7b715ec2f6d457b0c49615ec29e5057b1f0d7e5ec2aa5797b16f56e5ef96e5ec319cbd86a1bb2f61686acbd85ffb32f61aa68cbd85a9bd2f6857ab4bde0eeb52f61a2694bd8b89b92f61682a4bd8532b12f611ea84bd867abe2f62e96b8bd8ac9b62f63e1a98bdd5e8ba2f61786a8bd8b60b22f63bb688bd8531bc2f61592b0bd8be4b42f63f9690bd8b91b82f6121ea0bd8f55b02f62c3680bd8f3eb1ec3fe7b0bff5f9ec260dbe7beb3d4f9ec2d4dde7b42bd579ef07759e7b1713479ec2d05ee7b0a655b9ec23d5ae7b15934b9ec7c35ce7b16c1539ec776d8e7b0ac9439ec5f25f67b1fcb5d9ec243db67b1eab4d9ec586d8f61eb3d8600aacf62d1acb3d85a1a2cf617fef33d974faccf6769ed33d8fc7a4cf611f2e33d8ffea8cf61006c33d8487a0cf62d9afd3d8594af4f616badd3d8b91a74f62ef6ed3dd5e8ab4f75ea2cd3d8fe5a34f62d02f53d8bcdad4f611b6d53d8b5da54f63bcae53d8bee97df34a7b0a8d629ec5a350a7b0b437c9ec2ffd727b0cd36c9ec2b4d327b16d3749ec344d527b1713649ec224d127b0a53789ec354d627b1ff3689ec242d227b164b709ec7c4d427b170b609ecba7d027b3b4f7f1ec7e3d7c7b08f96f1ec243d3c7bc63d771ec7ff55c7b0803671ec5b351c7b1ecd7b1ec2ca56c7b164d6b1ec23952c7bae31731ec2d054c7baf511222718f6151a863d85a1be8f7f07aba3d8f98b68f612a29a3d8468ba8f65482))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdc83ca41a720f8eeaec838f63ab20e138ecc8384f3a320e2bcef4838befad20e163ed483d366b120b29071fff7241c2e5d4907af1d7d0e7120e198a84838b46be20e1686b88385ffb620e3ffe9883e3baba20f48daa883851fb220e15ae88838417bc20e2cdeb0838f37b420e3cbe908385efb820e163ea083fd0eb020e3e6a80838fdabfc0e17debf038b2cb7c0f958a9f038b5bbbc0e3ff2af03d36eb3c0fb25a8f03d856bdc0e184ab7038492b5c0e1ab29703847bb9c0e133ea703c2deb1c0fecfa87038efabec0e1a1abb038ffab6c0f3ffa9b03eb01bac0fea06ab039da7b2c0e11f28b038487bcc0e12fab3038f3eb4c0e2e46930385bdb8c0e2ef6a3038fbdb0c0f57a2830385e5bf40e3f96bd038615b740e18129d038435bb40e2b56ad03868db340e14768d03dc0185b33ea071eb15a81c2d0daa070bff4a81c354dca070b535281c5d4d8a070d134281c5c4df20708935c81c244db2070cd34c81c2f4dd207174b5481c564d920715d34481c32cde20733835881eb80da20715b14881c3025c20717515081c7f85820742bd4081eaf45fc070a655f01c5c8dbc0716c14f01c79f5dc0717c904876b80e3d62ce03fa06a380e1ae2f6038588ad80e18621588eb01c20052c0709b17301c5a354c070b436301c290d0c07167b7d01c79ed74070bcb6d01c7f2d340709ab7501c76ad5407091b6501c20ed14070b7b7901c31ad640708096901c5c8d24070c097101c2d75440716cd6101ee00d0407) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed83f484ab60e15becd838b6fa360e3dbef58384efad60e2bbed5838ba3a560e3e8ee5838fb3a960e11cec58384aba160e1aaef98384e7ae60e2b9ed98385d7a660e2f5ee9838bcfaa60e3f3ee282e4c1c2ffd130717ff78c1ffa0d6307f68368c1c2015230716a770c1c325d4307094f60c1c573d0307de1d06177fa0e17febe838bffb7a0e1ace9e83852bbba0e2d9eae8384d7b3a0e3f3e8e83ef0e8257bed070bff5b41c5ffdad071fff4b41efd15cd07c2835341c2b7d8d0716df4341c7b7df50709df5d41c577db50717474d41c7d1dd5071f675541c239d950709574541c355de50709cf5941c2ebda50717af4941c5e7dc5071e1f5141d56dc3bbdc28385ffa0a0e3ffefc83f08eaf20f763a) (ReplayFast.packedGroup 0 0x20e0e17fefd838bffaf60e3ffedd83dfa2a760f9306)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 15 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 65, 78, 85, 87, 152, 174, 212, 214, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 237).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h65, h78, h85, h87, h152, h174, h212, h214, h237]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b39 b42 b43 b76 b87 b106 b107 b118

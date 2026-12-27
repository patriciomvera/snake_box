import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40134926082057)))) (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 113811198697607)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114910844559497)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 22542605918217)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633159703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953559225) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 136616439954784637960077444))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 47834058006599) (leaf 56630151028807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 40136939708425) (leaf 44535120437257))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 58829174317131) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 141302345441489) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192074449) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 136905775440055)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905641107641)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4358437)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4505999) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4555199) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4538847) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff03ffca98289ae0298814c83136d36342ba153601c6e0e3b072301c900e500e560396239681bee04dc071fb530c39341ff8a98289ae0298814c83136b73d69b1a15d09f3809b707fd038b81d34077a03e201f500fe207fa03ca21f7909fc3121a3e507fe2a3193e019f0c4f8f2a40213e814be053029b1a15d0a9484f1b62e3110e55dfcaef202be02abc3810ac9167ce03fe81c5c0e9a03bd01f100fa807faa8bf0ffe2a30812c80a0a549703fc01c480e90077507bf81f401fb446911d7507fe177f2bbc8a912ac9167ce03fe81c5c0e9a03bd01f100fa807fa296b8ebe87ff951841c6e0e3b072301c901cb40df723488e3a83ff03ff81ffe54612a32822181c6e0e3b072301c900e50072a4396239681bee538429dc215840ae85468680235184a8ca057ca8ab546322e313e1e21cc3ff8a1141d261ffc54590eed0ffe295d87f983ff110cc88728f1642be143a07eb41ff81ffe0ef667ce071e83ff03ffc0964189b27c022af89f0c2efe577902c98a8908ef64563871e87ff81538a6fe53e462dc82b1c1c6e0e3b07230391c0e480729072d037dc0e4c8e4f453b1505d08402f324215023381a5e8d36434c034dc1a7e06b806bd8363c1adc0def11f9a27dc13f407224390a10d50c248a270533b0c610a3c0a3b024e03139097c04ec431484cc87ff94dfca7d8d4074697a34ed0d30069e06b30371c2d241ee044fb827e80e44ae6d0e431ee0420023ffca6fe09f704fd01c890e42adc502290289c08d288be040fa1278a7e40977425ca5a4913ce2e690dc10d67435a21a681a6e06be0364c15787ff94dfc40ce0fff29bf823ed40ca2e400e4507fe07ff83fe80ef407c403e281f500fe407fa039621f7910ac53cd14e3a1ff8a6fe09f704fd01ed10f54d3ce170f2e6da9bfae6782cc21ff8a6fe29c744fb827e80f6887aa69df8b9b55c8a85b402db12fe425cd4dfc1acc86b5434c034e81a5e06aa524d07fe07ff94dfca6c6853002990404d0c744f80437b237b91bde86f847fd038b81d34077a077b01f100f8a07d403f881fc80ff40ff6039621a600d340d37034f0b2450ac40d4f06b301a881a6c06e206af14e2923320aee02362235da53a0f16686008fb83ff03af98b8c89fe057b012ca348c3ffc0a62091f27c02395e9bec3ff8a5ac1f460ffc0fff29b934aec123e091e1779038dc1c760e46039252af87ff03ffc0ff007f9038901d200eea0f7f03e803f680e54cf1b50f4a123809654c320ffc0ffe07ff94c0c0fec0fee07f7a1fe00ff20712071301d200e92077503bb03dfc0f8007d003e883f681fb6072a5b9e93c6d43d2cf80425902af8158c0fc6698494c3110ac533a44fb827e81ecc87a856e288194556423eea65c23b316dd011b111ae8aee29990b87a84b43ff8a02207e9453b51aca98faad290bcc05ca02f201b811b8eac8d16d181a600d3c046c46b3034eca62612e61ffc5311434c034bca6300f6645772e4082002b71408d888d74228a5ad820021144c654353c08d888d742288120a95243ff81d7489fe9f310ffe027d014140a000eba622c0f6683ff13e68a11452bb296b14b4909f40a5e27c033e185de42efe697a33e700fe54b9e1ffe0e37071d839180e480e56072d037dc0e4cd2e8071d316f22e34118290dc1ff89f382c9147fd038b81d34077a077b01f100f8a07d403fd14b5c1d7c850529498f16a230c43383ff03ffc0faacf9c0e4b07fe07ff94b041c6e0e3b038f039181c8e0724039401ca41cac0e570396239681bee5200a00907fe27ce03bd80f8a0ff6295652b783ff03ffc1ff6cf9c1cb707fe07ff94a941c6e0e3b072301c900e50072c472d037de80241ff808c0521b67ce03fec1dec07d50302d14f8200235981b1e09764533a20ec134ca8b2080087fe025914a4d13ec04fc03da21ea9117c08a7103f07fe291801ea9140e522303ff1453da4a60fd6453b149b50840042608cca34bd0d328d36434c01a681a6e0d4f06bd8363c1b7406a606ad837bc0aea08fb42290289c11ac88bf55588299d136e08871dadb07e82003499c79b688d755590229ca1cc353d0d3006ac02ba823eda4b84f80577f26db17d500867606907fe04d7026dc09b4079443cf2faa0a4669b6c5dfd0598422a817e0a482119902362353d0d5086aa46ab21a600d340d3a034f01b441b4e06e8037ad23882cc234bd0d388698069d036980dcc0de603690e909802c85c102e6216d536d41ff8861e4f970fcb07fe0302948a01facd0f527a9a14c814bd453e0ffc522203da21404a10c8532a439521e429913e014574bbfaa29e8a5e28134f8083ff03ffc1c6e0e3b038f039181c8e0724039281ca00e520e56072b81cb11cb40e5b06fb818e8a40084fa052f014149f00aef6455f0bbf981f706921ffe060528430393da3e24f534c4da137009fc0e3f47ff815d80e4cbea81b56cfb3830923ffc5dfc85610393215e414ec50e80c4d838f9a314d1ca28ebabcc91a5e8699434c01a681a9e0d8f06dd01b6811ac890602410636c2ca4235d1a9e86a843552b6e40d30069a069d01b800d4006b50b4913fb04bbc1001a31051ab28d8a1a600d4a06d9037005a48a376046c43552b7141a7406b532430482284b21ad10d6a8d37069d01b240dbc06aa27c68a6787ff8353c5564072144fd106c8db6416610c248d2f434ca34d91a768698034d034dc0d3c0d4f06b30363c1b740dda0362837bc1b8e046c4b49024180904097642ca2299d18ce09e7051fa313912b609a705ada17585e7545f1a30e8420a2f508fb43562356d0d300d3706a7835981a6c06e2023625a4a84b4b8514766bcca1ffe046428aaa2af85dfc85610393215e414ec50e80c4d838f95e648d2f434ca34d90d30069a069b835ec1b1e0dba036d0356c1bde08fb47ff9455913ee09fa039121c85144e0a67607d014795b8506c854bd3d4d313684fe07ff81c990af2b9ea0ffc4f9c07fd038b81d34077a03e201f500fe207f203fd142181facd0914230143c914b6189b44db8136809fc079443cf343d4a260842003ef215e414ec3ea8206e0a97a88a0b851a24c8d2f469b21a601a6e0d4f06dd0356de844100111f686ac434c0353c08d888971286a1ff8114e07aa45f38e8650ccc8c7a02bb01f7919b543e20c2487fe287ba1a601a5e06a106bf943f811ae86a96187834dc0dbc0b2e42cb246590c62057616a2013e00f68c8b70fbd0400687d30c3c107611060800c10308d93fe39f670d4f06dd1a48977f2b2450af33e220ffc4f80455f0bbf90ac42c9142bc829d8a1ce0f16427f4f88820021661096408562857343511a5e869806a7835981b1e046c446ba120808a20a67441d8a8b1134d4172080085986858a353d0d548698069d01a840dc006b528601431412ec89774817d0b482cc2b9150b6c04b948179913820021661a172ae4542db012e5107e68220800859844bb225dd107e081f449f8b62c220c100108d8c10311af040042cc21ff8476608fb435621a601a9e0d6602362235da12cae4542db012e5107e081f445381ea913f441b202a422a5d0a80b85e0800897644bba20fc0828207e0ffc0ebe6219a27f80af404b204dd468a83ff03ffc1d36cf9c0e3907fe280fb3e701ff40e2e074d01de80f8807d403f881fe8a0e40ebe6219a27f8096409ba2348b3e0115ecb246a07c84b204dd021586bec85621648b41644766040042cc2b6e852be846c446ba2bb80d588454034c0207d1acc083f04bb212e50b6cb9160b30861242c48229808d88d4f435421aa50d30069a069b81b440db20da7037801b240dbc059442c8a187818ce0a6742b28289c8750856c42dc85fc83ff03c5909fc503446a7a1aa50d300d37036f14099cbb41001a05c119902362235d08a894361a5e8d36434c034dc1b740d5b06f79408d157c2efe607dac9183ff0ed6c0fcac4380fbd07fe07ff838dc1c760e46039201ca01cac072c472d037dca008cffd67e2226ec2d24cf8043712371d0bc805e6069b81a785b460d5b069d8bcc94afc3ffc1c74c5d344ff012c813763cf28d234fc544dd93e010ac24fea46a7a1aa10d548698034d034e81a5e06a0035a8bcc812eeadb902002153a7c4c10019fbe2f3202362235d52be845403562207d0d30083f73c30d2f434ca34d90d388698034d034dc1a740d9706d3036e81bb406da06ad81b4811f6861242c4822980b28846c42c8a18c80aca0bce5e82c3a887ff838f909fc4fab27a9a26d809b84fa74390238fd0b122dba07ff81c997d504fb142100bad415dc40dc614f0fff14afb0c7415dc0e4e5b56b01e87ff82af85dfcc0fb0e4d0b2e46dd236ed0dbc8698034d034dc0d5806a0035490c614afc1378158f3e026e7035139f010aef8d2305750db6219b17d508c770290831d8264ebcfa1ffc35131c4d061242362241831b41652104c10da83650c420af870220ffc0ffe07ff83fd91fdc8ac71caf0598430921ff81ffc0fff27a9a16a40b540b5605cd818900c4a0714038b03a580e980eef03e103e981fbc0ff643fe03fb91cae863a048f847c11bb48698069781ab09eac078a606681d79233241c4481c015d06c5a04fe21738fbb9afb01d79954c3eee1ffc0fff27992299881684f4203fc81d240eec07c003e883f6c0e54cf1b5d67aad29091889be0ffc0fff048f82478834e8e37071d839180e4807280396239681bee0726457b027fa2f0d29809db44f1b677013c789e528ed703dc911543c143ffc9e484f21473f93c68392c3ffc0e644f1a0e3d4455221f2399e78d41dd01f3e44551e1f45bf9e030ffe278593c389e2a45bf1d754ee0278133c308872863a206683c1e76ec1d89819a1d4a9e0a1002080084602780b3c090c744eff42068103888aa381a0ffd3bf21ffc0776941507fe277013bec1ded27f208008598676ea14d01c2c073e03b603dbc1f3c0fa707d781028081805a505a783c1d0f94cee14433823ed0d58869806dd01b9888628afa45cb43061e3d059845ab816b222b527500edc44550f09040042cc21ff81ffc0fff025912f350a68053805ad038580e18073e073f81db01ede07b907cf03e7c0fa28fa703eaa3ebc0fb0040a020601694169e0725431d12f4097aa885603e5330fd172c4d33674181eb913ee185a275121270144c0867047da1ab11ab48698034d035981b1e06b2025ca299d134c12c69b9c8a2721d9a11480af80f9a453b06db01f2ece8927498299d10fc0a3f42424e8d86c7a1b250d300d37035281aa54dfc18490c3c059018490595836221b190d300d370d122353845fd3799149c0a4f029401484148e4de4423f10ecd144e045202be03e6914ec0867078f2217c0908086f272d21a601af60d8f06dd0377c34488a6742caa22b8147604f202c601e6509d4c3ab45fba31dc189e066c271086db07cbc18490d4206ac06bb81b640dec4e3b436421b291b2c869a069d01a780d7c06ea037d037781b7e05955fe8a16300b200abb043f03139179e879946278e8889c0e892e746f06124533a147814760c4e43cca1105189e4e2146dda1b791b7c869a069b834e80d7c06ea03548377808d284f220ac213a9125c0bde17a0cdf2a265816550b184e10434d01aa01ace0ddb0234a2f3d115c09e705d310ead09728c7704972a32835f01ba80df44e074497013b182b02f410c410bcf8597a18459bf08ba604c721979197e8c77031f01a100d244de94345030ed696ea24a179e8c5a4c4122f78115c4def87570bcf45db137a518ee065e068f02639181c85d47367061143490d7ee5ea461689b964dce424e0289820f40d66035c035ec1b1e0ddf025ca299d11f6895a027881ab909d084e9469d0115417ee8d6f05d7b92d82a7021b920f434fe11b48612423f10ecd144e045202be03e6914ec20060db6011e11f2e885f04338121010de087e078f21e65135e0a3726cd237691bb68dde4c4121a600d340d3a045701bd80d7c06ca06df0299d0b2a84f2028f0163009d084ea4627224b817bc0c4f269cb354c74268e6a9b1e869806bd8363c1b741a244533b132c09e40bcf5d1104ea8309235dc0dec4d73434d01aa01ace06c806dd811a514ce85956265822b813ce051e02c602f3d09728c4e45d3024b8189e4d3c5d09831dc131c852587570611430921af80dd406fa248483139189e3a1326a582f3d18b4c4cb45ef01b791b7e8d37034f01aa41b2c0469445710561125c4d5304c72175073664d394304a16388072347a0c2285250293030591a3c8c770349113321d5c1845174c3a221d1ba24b8131c8526269e231dc0d08069215e9230ed17fe05dc97a90688162a2d2ddcd9c2cbd736618ab4304a15045e0e347a1e8e89fa2697b314a68741eb99a32c3b342be03e6914ec0be720d9088f90c021b6c0304a22e80a340f97443383c79143e085f043f01e65135ee6a611f686ac46ad21a600d340d4706a781a98117e30944d97046997490616899aa897e03093332d10ce086f034c023ed1b1e0daf06dd035691abc869a034f01a880df04cd70533a14600a3c0a3b062721e6508828c4f05d782f3d176c0abb02cb251900af80f9a45f38203d0a84054a4417933790a540c16468f231dc0cb80661696d21904268231dc0cc48d1e063d03498aadc184936ac6d8a0a9c0f1e450f8217c99968698069f8359810dc8907999106ac036c81bda661532690dec869806af8363c9884689210be2e922650223ed1ace86b4435aa241c09020484043381a681a6e0d3a078f21ba80d9206de03550287c14cebfd142cab132c08d28a3b02c602f3d5f1088ae03cca2e98189e09af90c52e920c2d023ed10ce0f1e450f81849876689070240812100af80f9a453b088f936d80f97443f01e65135e4c750533a1b210d928d96434d034dc0d3c06ea037801be80d520dbf248482fe808d28595462723169115c058c062782e9a431418490a3c0c4e46278e84c98b404b944f3811a50d5086a9434d034dc0de006fa036f02fe80b2a8c5a42c602e98131c849a0407ae6cc0a84045c3157092e04a3226390d608ba6034d02f3d1b77132e1bb48ddb4377237790d30069a069b834e80d5806b0035a01b2811f6988244838219c14ce894604f384b9a5eba15f015f40f9a453b130781e8e89fa05f3930a00bd285e8660482e98176c097644bba251c125c4c2a04cb0f1e8e6d117e95e9437691bb686ee434c01a681a6e06ac035801ad055c225de98184c1846ed21a600d4a08bf310505e942f43302412eccc0e434c036e841ee93706265987a835881350258d2fa00bd2cbfe46b32359d0d688698034d034dc0d5806d9035001ba80dbd17ce12ec8977424e0e88841fc8a27022912fb414ce86c84364a1a681a6e06be0354813a913cc11a613ce04f10234a13a9691e1aa20a9c0ddb4377237790d340d37069d01a800d6806ca04bb225dd0938086e45138620913ce299e876644ca5aff4a610eb10611432701a48899b0f6a09f40505234887589b4f01ff81ffe054e254112a4d95ce0e37038e038ec0e3c0e46072381c900e500729072b01cb11cb40e5b06fb81c9995d64aed65868bcc896f885c805cb05a490dc086e14371311480d30069a069b8353c1acc0d8f0374837680d4c0d9b036801b681ab60d9e1e84223ed1536057c0e962393d14ec4b8b072731e6c36d8859549b3b06c9090a09f70533a14783914100196fa88be040fa1518970685e102c8055e82002ba8d145c0a6744f38209825cc51b4200410010b30b9dc25a112da11bb486ee434c034dc0d4a06e0035481ad016b699b504bb225dd12be2982420a29bf82f4a17a1969a869806b30363c1b7406e904bb2e5f10dc286e2434d034dc0d8a0d5b06f7900e18956b681248482f185ac20a67447da28fd13ce74b20db206e0037b0da0c74aa397c4b420359d0d344452037539e082cc22d189624869803700375c0dec4b380dc99114a593c10011bb686ee434d034dc0d4806a9035a025d912ee893f049f0207d107e08d74234a7bfcd97418490a9c05e942f42da0c8070b97c42eb09be0178e857c06b3a1ad10c640c66034d034dc0b2a86d803649121458bc16611acc0dda04bba16e02f4c16610c248d2f434ca34d91a768698034d034dc0d3c0d8f06dd01ba41bb406da0376037bc1b8e16921c9d8ef080bd285e8537c0e781168c0bc74319031980b2a8a6742429ff987ff92a9871d43ffc09f4050522a38e3a82cc218490ffc4aa242d6017a817b40bdb02f703118188e0719074f01d400ef80f8e07d703f9c1fee0c3e07fdb2a951f7ecaa603b02141410ac057c03f6229d895668698069f835ec1b7406e906ed047600b2acab807aba27e883641b6c07e722aec6eaabe1a31b28465027522759120eab3a1a5e06a10356035fc955289f703db267e820703997088341b20db6040e07e7411823cb528780ec0c7961f7f449864ea03ed80e1a0edb03dd01d001f7c07c903a083edc1eec076e1afb129843acc3ff81ffe07f803fc81c480e90074903ba81dd81efe07c003e803f681fb6072a5afb1298475d43ff81ffe05300809b15b40dec8def434c034dc1acc0d360371129c80e92077622af872a83ff03ffc0c740ffa071703a681d36077a077b01f100f8a07d403f881fc80e58b5f6075f227fa345410010ffc0fff02ba128399436ca53440f01c041dec8efb038f218ea50e41ff81ffe4a4707fd838bc1d3607c503ea81fc80e58b5f602bc0ebe820023ffc0c744a284386039fc0f720f9f03ec010280e4a87ca651c82bbc3ac4141410ac43b3047da1ab11abc8698034f0363c1b740dda184ca1be00b2cc90d05e7a2aecb794da781ffe3cf3430932871188c0c4703a8128780af01d820a0a0856833d49d493b50ffe07ff81fe41c4c074903bb01f000fa20fdb03952d7d81d748aef43d30ffe0b95128248b7e41260f110fff24fe218e89400870c073f81ee41f3e49f90e4b0fff222a838f91c0d27860ffc0ffb03eac43782002166193c28534029c014e41c2c073e03b603dbc1f3c0fa707d781f600814040c02d282d3c1e0ec0cd03ac30f000f94a1bd8863445503c61270488aa0e672409015e075343dd81f6e074103b70d7d80af01d6611b4861164d5223bc0a10050a050b038381cec073c03b483b581edc07be03e3127056bec49c0457b0756a22a878182590d7d86bd0075644ff1126c1eeec9724503014000f58b9a2453f022dc0c023ea742b3033395c3a0c770cce819b1f5c42cbd92ae85360537816840e140e7b073f03b680f700f9b03e7020181674495842590d7d86bd0364244ff02bd889360f9664b9228180a000f4647adb25f108b0051a048b01804163645e9467f233fd0d00863e063f81904194c0caf03348ffb012ac13c2116e060102b9233ed0cfc8c77063d03258193c39e92077351b1b4b118a46a02496a047db18d50b1216560c24c9610f4c216450dd28632034c017a10dc05a4a0db286da434c01a680d320d5a037089b102d2511ca88aa3c1a11b48612648fa1018088804460447811d40e600e7703a301d280e9c08db2490212c86bec35e8039722bd813fc449b03a12d58d157e0420249206a046d2c4629039a2217c11f68484048381655416a858c0633918c90acc2f65453f015c1189e18ab467dae6cd18ee05d4053bb502828001ce514fc06016da544551ccd040042cc3216d09200494024a812581bfe0732076b83b9c0ee80778077d0205c0b4c05a805774906830922ebc132e1145189d0612430f017857c4522580ec4c0cd03a93239508400605027f123f05e343b7e91d406125b5686168614ec0dc0763a4b490d588d5e434c01a780dcc06f805cd017a50bd08baf5e270dda434c01ab06d5a185a91b148d546ed237790d300d3a0356036f820cc857c03b8a13f883641fff1853b037025a43b1e0c0a04fe245a82e680bd285e85807218490bc20bc603b2a136091848dba434c01bd8189c8baf18d30ec783092dab430b430a7606e03b1d175e0c4e437b21a60899683de5dac13275e67054e0373237391b9e86e8434c01a681a6e0d3a0356036680d9c0d9f037b01af80dbc06aa054d8217c20cc857c03b8a151814ec41b20eaa06db03fa60edf47672281e43d4153890b88505042b012e51acc8d67435a21ad50d30069a069b834e80d580d9a03670367c0db206f6035f01ba80dbc06ee035502a6c10be05461fe8a18492096887e02c801630157608fb43b2a3139179e8907043381204189e0ba60763a11a509d009af045703b3913f40a1f0ea90e84c131c849a0407ae6cc0a8462ae8f2c1d4a11b4c81f4202010b010b4042e0477037e81c1e0710071392081096435e81b2022bd813fc48324503014000e0cc6c11d2b8e9600e1cc83a46ef234e81b7c0a7e0cd6a163023d816560bd285e845d302ed87320ba504219021edd08cdbec6a363696038722afc90421a81105a1209d0b942c8d5ab105e942f422e98176c44ab453f458e821023f3a22a8702a3ca911541e2e078903b083c381e1e078207339203d0ae848120577c43992ca9115d13f43bfe8f2e84602403a13e814b42f19622ba11a148fd1ed974b0c0ce022102cbd0b309a8d23d5ac4ac3406057c03c3229d88f72869806d781ba40df2191f5baa810f8115c1a9f03bf31f798996043202420241c5f108bcf4a3b2b920174c42c105ada3bfd0b7809fa22fd11ee82d142cbd0b3088fb612a23569189e069a0353022fd85820eff44fd02f9c8bf4185a0ea90203d0a84054a441791f0c69660bcf45ada2ed80b5c1cda0b45059845d304dc116ce058c05ada62ad0b7839b3424d2bd2869781ab0825623ee8f541a8d23d5a15f08f5a187a02f4a4dc10d3054ae85f2c2d085b343b34ae711994697a1a651a6c8698034d034dc1b1e0dba0374837680db40d5b0925a23ed0c249e9842c8a14548a2d10e513fd151e165e84b2237a2124409240926049381cc40ed40772077303bdc6bec0751457b027f889360ede63b525a490b942f0903712371d1a6e069e06ad834ec732e085f043781d918ed68a06028001d991d9e851923b684b48763426bc143e776e591ab47a0b3086125d2b83b198e88351b1b4b0d4910bd0c71a45d302ed88d5626c44697a1a651a6c8d3b434c01a681a6e069e06c781ba40dd80def06e38e7814df00b4603b222f1d135e0c660533a287810de2cbb130f0a06028001d991d9e8a1f239929b111a5e8d36469da1a601a6e069e06ed037bc1b8e05e9639105e8a38d2217c10de0dba46df21a601a740d2f035603778732e05e942f421d91174c0bb6730f0ba605db09be00ec889af028c8261d28ee133a10be086f2382228180a0007664767a287c14fc0601045b8277d199c8ccf4334a31dc18f406411b1aa19e40d00089b52d3351b1a9231344416805e845d302ed86a08865e463b819848956869806978e65c6c6c1d9215dc46ed2372239e81efc250423578eae857f03a3c1fbe2c9d5b4b2181409f40505229d075c846d218458d8a858002c103a380fdc0fe61b1ead7a06bec09fe224d81f85157e46c61d2b91b386b02c6cd420a82ed9d044108225f4a4c46b02854002aca19d118ee066c5a7744c12d2546a41af40d7d88d7e96925b35c4c1a35aa13e80a0045be075f83aec0eaac49a03ad22afd7204d46c6d2c36d11a92313448d5c17a213fd16d68c6ac587105a4654836ca1b690d30069a06c7912ad0d329b1208008448022483a5c8d260e5e4282821583112046946a7a1aa90d300d3a037001ad42d24e74e08c009fe8b03468f62e28fbb87ff0da788d14874962f3874187ff11a198bce07f6899f21e943ff119d10a601013431d01bd91bde8ef603ea81fe80d300d372233035981a6c06e21659199f83ff03ffc8ce007d58bdb0fff03e503dd81f6e466a5648872687ff81db81f74072662f50247c893607d963140da586a364629231aa159879704650105a06a048cac85ca8a11352442f4312ad0d30448408e185958597a10805e1226c45c918d8186a488d2f434ca15900d30069a037481b6873c085ae02d122ffc150e2e1d02b9233ed0cfc8c77063d03258193ce8ea8c64af0922c385e88d40841990afc86d4436b21a601a7406e0035a99f69a993a578503014000f488f5e445b818047406460d1ba38d8180ac8461342260203d73628544063b815c9192c067e51fa35ef9ce9211890be20be6064b231ddcdf4bae430c44604468f231dc0cf0056402b921511b18423696346860a434a2e7a114ac0641058d811850ca0d74e0d088686463b818f81a3c0d271499955b82f4a17a10a9c12d204373132dcf041cb1123e2c9189312c916bd10b1b022c857083ff03ffc8bc207fa03962247e2e443ffc8b7c071c038f0391c0e4a0729072b0396c8ba6c5d1452f916f05dfd16d61ffe40cd1c7d09bb22e42f4816dc28fff02100667540ca2ed60e4545b56229aefea066aef683ff03ff81ffe0ff647f7316f872bc3ffa2b04247c158f16d61ffe0500222c072287ff03ffc0fec8ac71cad0b2f4308a1ff81ffc0fff22c0a2e6c0b9c0b9e05cf81c541d2e077807c303e9c1fbe07fa47fb81fd91cac84de031d1160915ec449b07e3a2afc77e8999d463b218f110be086f063b831e80ce2067502aa22a3855b41a60156cc484033a2165518ee058577e326c4442701a651a6cba101a7740cd0f1307fe07ff115490a6005320809a1bd91bde86f8434c034dc0d3c0d66069b01b881abc456d22b4a1f450c741f560ffc0ffe07fda18e83fcc3ff81ffe455d431d038980e92077603953157c819a1e224d882b4a333f07fe07ff83fe81c5e0e9b077b01f140fe4072c481c02bda23041ff81ffc0fff22a383fec0faa0ff607f7a1cb1886689ba89314543206683c5c15df133e096409bb030282bd88a548500229d23ebc8a581eba165e861147ff1133d0bd40bd605eb83a7c1df407f403fe01fe16ede84226a512ed60cceb6e1830923ff88a3688fa0286014340e120e7a076b81ee40f808f8703e40dcc9084082d61ffe4518072d44cfa28b23ebe267d14190b9445072288a3bea267d13ec89a40ffe2284a3fb923e0b5ad5b9a0dda97848b2356a941c6a267cda781ffc44fd474781dd01fb687f003fa8da5964ed134889f48e9f899f040042cc23ff889ca877643bc83be8102e05a81a87a35990d688698069b836680dbc06ee02f42151888a644c21dbf059843092eb3d89a2352442e89126c6a3636961b8ca17a1084020b42255a1a60890805956240a1625d28417aa267c356d69fe66966dc2b6ad333b111142c70c3b8242393482a7023ed0d588698069f8359812ee899610dd0abb6d0d06e04370aff643714667508440c76431e231ed0c808c77063d018f80c820c8f064b019b00ce20d1e033a8327c1a4e0d0f6ba505984309235980dd209775cbe216e00dc286e2434d034dc0db40def1cf022ebc0994590e6cd6393b16b5394383ff03ffc1ff40e2e071783a681d36077a077b01f100f8a07d403f881fc80ff4072c621bad7d888ca3afa090a299e1a5e06d9081c447aa23e234bd0d300dba22338595a22d841942cac1849732e08fb42c8ab23c120e0c67171a89768200235981b1e097744bb21078104c08fb55162241c134c299e208c47620ffd10ee0ffc07de44ff02bda22ec1ffa22fd114c3f2c140088b01ed26dc2bfe3333b06de469b81ad0ccfc2bd976c411812f641e31819a43a7838509fe5d9f0fff06dd21b791b7c8698069b834e81a5e06e0035a037782d2405e95cbe210805e640e3a4393227f815ecdc261ffe0e3e6066c43482100db843ef5070875342afe07dc1ff81e2cc43321b941c283ff1033478b42cb90b2c858502c610f5c87c00f97455f813f811f686ac46ad235790d30069a034f0353c1b1e0daf037301ba41bb40de60351035d80db406f8201c22e690c228612453f016453d3096f2462d8a51c0c64063109142108014ce8bcf460fa1598143c0ba604c782f780ad408d6443781105115c099a026b2251c87d48c77032c01a5412dc852a0314030ed1a4c8d27463d018f8190c0c7b6bf90b2f43ff019d00cf00cfb0346015710ac805de45bd0ae7847da1ab1863a06981d8a037692e1418450d240d2e634904fa02808281c141c07ae47a3a901020f2860105770ba480d3022f5579884c9c0dcc0dda053f0a50017340f9743cca2f182f4411080f94c3b3427d0903d1b76869a06d38513810ce0f9a478f215e5d8b45a95288086a96187834dc0d9206de1e7c8b2e846d219380ca4afa2114c2b5e0b30861243ff03ffc86e485ea05ed017b8188c0c47038c838d81d3c075003be03e381f5c0fe707fb830f81ff68e5b60d2218e88710438a61c5a90348e1413fa0734904020f500f60ae8057c057d01fb114ec04fe20d906db03aa836ad1853a3f393fa640dc07aba1e59140e0a260fcfa114809d4ab601af7369e03ff03ffc86be85300809a18e80dec86f8474d81f140fe4072c434c01a785e4c1a9f06af0689047dc1ff81ffe4349219ba14201c1e0e77073d01da80f700f7e07c301f151c8ec34d12ca897b109f81e8a0ae8057c07bb307187bdc3ffc15fc071003a303a3c1dcc07be03e703f7c0e52ac9d619ca15d00af80fb760e307e89893213e92bf43ffc86080e37038e038ec1c8c07240394039581cb40df720d230c590af8431b618e30c7411f688a602c482cb91b748698036881594086892467c5e184a15dd0c221ffe0e4e455fc0fc82a709b2821b43ffc1c9e8a7602ba813f88364f45e79fec07a1a9e86a9434c034dc0d5806f6036f3b5b87ff838fd09b204fe634d41d420d22110883c041e95ee230b1885b841c442ba015f217a50b942a7e88fb435630b806ad50ba009fc3a2e083ca23ed351a069806ad21ba40d3406da0f4c153f948fc2e5a04a8ef31d9746a348256953f4697a1a650d30069a037481b68f4c50b4085b2857c838708671d180100111f68d5b469b834d85034883b3eed040052caa15f010ce08fb46ada34dc1a6c281a441d9f2985579033862562d6a027f42a7a15bb04ad144e04520697a299d0d3004320d12213c9a56c10010a9c08fb4356235790d30069e069f835ec1b5e06f80c8fb095110dc846504134158820022cbd0c22854e14a5215d00af8423f1d17023ed0d588d5a46af21a600d34069e069f835ec1b5e06a6037c0dd54323e885f0437810f810fc086e445701194117e8826212a2313c82b0427742cf02cf80b9c0e2703a501fa90f52c208453b02f9c148c1f38182d0b2f61011094484d64205424901dc80ec88ec643b321dc109b10556165e8535029b029bc1f3607cc43cc23d190f1ca0e4026c02f9c159c858502caa16301576057045e7a33ed174c0c77032f2710830921538162f057611b486114284828581c1c0e7603b483db81ef487a1478d2faa014ec0be70eaa0ef99101ea2780ccb08da4308a18490ffc047e1baa812100b2a859020f5904ad1a5e8d36434c034dc0dcc06f90d122bd211ab60def0232814600a580c4e442f810c810de087e0a3b22aec696404f205e7a2e69695a0ba602de10804840442042104108150a120a17030c03cb90f428f1a5b07a13604e208bbb432f231dc3464b0851e4e892f0f5341f883e50b2f4248ac0391448f568597a14d814de079847a321e39627684d80a3d2710846d2239c08ea04700737a88f8743d0254779836ad0c2d0c29d81b82e7a0f23050105039e3b83ff03fe81c5c0e9a03bd01f100fa807f103fd41de857d0283a0cf41ff809fc0aee1ff18616841f230a743f2b03706eaa1e520ffc044406fd01cc40e780e7e074703a5c1d36bc5f42ba015f00e828744453b013f90044965409fc969a1ffe075103ae03ab80eb00eaf075f81d580e5c0ebb075b81bf81cbc0e3a46fd906c20d242cbd81b6184609fc0aee1b5686168614ea0f9206e01d696eaa3a9e1ffe091e048f8e3a83aca3ffc0e4c87fe1648906703ef495f836e6419a0c740edb20cb81ee81f7ef13e0ae81ec807db01f690e1a07ba03a003ee81f7c07c907df813f877cab6ad02210100182a408fb5d1701ab11ab48d5b46af26a340d30069a069b81a781af60d8f06dd01ba40d4c06da069b01be082dc153f4f4c2a069107682fa08008612421f0647d10fc3755045fa207d08ca079a478fa209809b0080f42529056c23b00c4e42c805958627905540f4885140533a13c827442f9c125e24830969040043092ecb4482e1a8d2095a34bd0d328d36434c01a681a6e0d8f0374868910d4c06da06ad837bc08ca083b042f8ff4510ce04320483822fd6c768590078fa299d09e40abb062721364695a0bcf46278e8543d2504110d3006ac189986918e1941ff81ffc0fff03fb03fbd0ff007f90389038980e90074903ba83dfc0f8007d003e883f681fb6072a475d21238820485300809a1bd91bde86f8434c034dc0d3c0d3606af0466411f69a46344904514a1b0ffe207b22af8158c07dc47e3213f815dcb8fe0c24851e027909548627413f881d084202077211f881de3a73819f0ffe81d70ffe1d17095cd0ae807dc5b56932787ff103943ee4e8b92bac3ff815dc36ad0c2d0fae01f8cb0a7606e0dd5479341365875419b10cdc8c77063f81a100d2406901b1f0c68d182c9ff202f92dad87ff3a7495b00d8f87ff0118013f640b0605f81fd80ff0071203a401dd41efe07d007ed102d43ee43ffc123e0e37071d839180e480728072b039681beef446108ee95a1ffc0fff037e2247c7134da7811b487fe07ff03ffc811c880702020101408ec08ee06fba37e81bfe0e0f070b01c400e248e27071721c600e3204de031d02b1c812888470e1b3d4b0e1b070d457b0f52d30b43eb81baa870e83ff03ff81ffe406503fb03fb81fde87f803fc81d200e92077503bb03dfc0f8007d003e883f681fb6072a5b9e8eb780af00ffe1c918f1e875ba0f6654baaec0d13fe04d9026c03c991e748a261b03a404d0df0869e06af12d2a02d22bf80e8c0ee603df01f381fbe07f4202da211c7dbce9587dbd01410a68073e03b603dbc1f3c0fa707d78eb7874ac1f2a808c8508073b81da80f700f7e07c303e3c75bc3a561eed4034424801cc01dac0eda077381de01df43ade806d054e06d7836e8162e2cba18eeda120bd2bc5b0bd105781b70876ea015a11100e62073c073f03a381d2e0e9f02bc3c7487ff900881c6e0e3b072301c900e500e56072d3d1183ff1004d157c2c9157790bbf9158e0847074d01de80f8807d48029050402fc0c1f8577bbf383ff0ffc52026863a063781bd91bde86f847fd03a680ef407c403ea01fc40ff40698069b81a781b740d3606af0ffe10ae807fe03ef2211c5f04abf220703ff448830470c593c1ff81fac857a7a013fa3076d815e07fc087407fd30a37022c821d824543ed80f9235f743dd03ee81f7cdab60ffc0ffa03fd36ad83a001f241f7c3fce03dd03ed81f74daba0d30069a069b836e80dd20dda036d0356c11f688670242358287db01ee81f743fbc425401068793808c6464b2326d18ee0641034901a446c7c31a3460b217f9ce34eb4479383fb85e4499a69c91822d8760888c6429503259192e8c9a464da31dc18f40c7f032081a480ca80cb603488556d096c8c1645ef893783ff0211c7f2089b7026d013781ff40e9a03bd01f100fa807f103fd01e510f3c8aef17a80bad45ea6e8ea165ebf5b424881248124c0e5f03b481dc81ddc077c020102cec096c8658465b232dd18ee0c7f0320819180c9c06610346032680d200cde1af482bbc11b487fe07ff8231d118cbeb813aa822dc08f0843c0767a11f8089807665ca0a5554144c09ff05dd8fd7814ce907a1b1f0518051d813443b242cbd7c6ebf2e429a814d81cf60f6e07cd81f480fac0fae040302cdc16740aef02a5219b119b4866e466f231dc18f40c7f0320819380cac0692032a032680d200cb71af48231d118cb93e44bf0d8f863468c165f97812d912de89db026c04ac84e309378597a18457e4085ea05eb02f5c0c32061a061b01d380ff80aef1bb7aeb89e98c2cbd0c22bec6461b818700e940ff702cd016700c280c2e05778efc07d700fc75bbb225f87dfa85421b1889d54101e88da463b231ed761a0c77031f0346c1a3c0c9f1f3ead7a408f0a96a0bed08da47ff0152914ec3ecf13aa8fb68101e8c76431e231ed18fc8c77063d018f818fe0ca7032c032b80cfc0d07064f833d8163e35e9023c2159015be88c74226018046e3c89370256213604b7c22d8334ebe674231214a4122e3981463b8323c0cb03e6808a10c96464d231dc18fe0c76065b0203d5036087e1e7708da5f5921114088c0474023a82bbc08c48c96464da31dc0c8206920348beb7855fb2348aaa8dcbd6c7c05411ce30c16846d218457c9088ef046f011c80c2c061805778f9e9f52c1365890c22dc0c02277a1ffc080f463b218f118f68640463b831e80c7c06410322032580cd806710340834781a0e0c9f03380343c7c600a9a058f8fa2514ec0a770ce12150482c42cbd1ffc0fff02a52c4a80a820431082f2f9f516bc05f2058785568304a305915bcda52116c05421f2c229d814ee3e611f33a31dc191e0c96032c03478334e8462452b014a408a08c1644e3096f87ff019e019f60d0602b202c7c2b842afc5b122706482c219b117fe0c77033c033ed4b4c2cbd3aa89f380f99019b10cdc8c77063f83268334e8a5602948305912dc896f42d8bc8c846d2184574ac8aff02c0016040b040fe7046f82398185e0aef1b3ba25f8778607e15b78b6f583ff03fe81d3407c403ea01fc40ff4f89e157ea4c60d588d5e434c01a781b7406f805972e2342cb4f7d515de3e0644b30f75d18ee0c960653819b00ce230a4455f8f861106e371b334f08da4597a203d18f68640431f01904193e067006878d7a4153408c64463a1164738031111eee10209f00a1068106e36041b0336d083ff0203d18ec8c77064b0196012de84d803cf29d547470087e0fcb3dcd45778f75d18ee0c960653819600ce208da4597a25b909b205290463a669c101e8c7b431f0327c0ce027551d1c011e173800a9a047f823f8126e8a7705af8556863b019386bd207fe1df8066a141f22f5003f2a21f83cf42bbc096c8658465b231dc18fe0c76032703269b2342cbd1ffe3d981eafa124409240dfe03800397c0e620e3b448f83b6d09fc3db342ba02bbded1cf6917b603da10ea33a571d2c015f01d8c8ede43b821364157e0a7e053b012d13d2215227b443c4c0ea3046004238ec541dbc8abf025b232dd0c820a7e066f0a968597a3ffc0a6a0536053701c281c2e0e7b073f03db81f3607d203922247c0f9284fe1ec28f58115ecf5de0ae83d770757ae9600af80f9643e626db10cd8866e463b831fc0d240690400108da42300211c762a054a47cb219b119b4866e455f831dc18f40c7f0327019d00ce40c9a1af48ca74118e8478447f023fc553c97b0757c23691ffe3d4a44038215c08ec0df746fd0389c0e30091f0386af53809fc3d4f4577bd4c92f60dfb82ba013f874ae373e1c0f061147ff8f4bd0c32061a061b01c680e9c0e9f061383969123e0fbe5e9ba15d009fc3a5803f327549174cf4c108c009fb042382bbc762a3bf40fcd3c4c1d7f0fff1e6d038dc0e380e460394039580df804fe07ff8f41c1c7eba4d1de48f47d091a23ee7a24857407ff81c997a2c0e4f453b061686d5a7cb21ffe057c071d2211db70cf434597415e01ffe07264423b8139e7a0470c1ffe0e4f573d07268d2408fb84bf01365e7ac10010b30854e05b78104429f4ea89cbbc31d918f68640463b818f80c82ee2e0c24858a0242845157b2cf3c51ffe0aee0e4d0af60e4d3ce207ff81c996492b07b4246823ed0d588d5b46af21a601a6e069e06ed01b89d17c3ffc79be32490e4d0fff048f038e9108e1c9a140e11b20800891f1b4f0f16108880449039e03a381d2e3c7244fd8f1d475bc0b2f42bc0f270796ebca21e5ca3259192e8c9b463b831e80c8206840349019500d22363e18d1a30590b62db82118cb6ad5beb39771e51025bd096c84d9039aaef240b2c858c1e54a31dc192c08c6420d36ae863b019e019f6080f42b201068106e15c20cb08cb6463b831fc18ec0c9a5bed0b2f452b014a46bd2b98143272327d18ee063e032c034780d0c096f44b7218290b62c0ea165e8c760342301f8597a1845192c8c9b463b819040d08069203488d8f8526631a3460b230ed17f65e7a0af008b71c918ec115d84b7a20ae8392444238741872f2f17d0ae8057c1e2f01d110e828e86427f029d830b41d540fe981ce1140e3c611d8b07359b40a1108c44cf0dd2b9415d00e8284fe5da1061245972464c2cb4f0d90ae83c5344fd82bbddf2c2369789c84740397213f92f64f13009fcf05a11b4ba571d2c0965409fc25ec52d32237808e40f77478d21e850840119953e6234bd0cb08698063b836e80c9c490209f897b2165e86115e020f04c09fc3be55e0b2e95c74b03c1745cf02e7c0c380fc74793a97b1157e04d902be01fa914ec0a7e0db6219b119bc8c770320831d8196e1327193b096e9df0bbd383ab03aec1d6eeef611b48474023a81d010e94072e5d2c01d09157e04fe12f6215f01d0e8a76053f1a25846d22cbd08c009fb1df2a211c762a3bf94222811180e94d5760c22bbe9461b818701f8e8abf053f0efc054b419c42aac19b10cdc8c77063f831d80c9c0c9a74753bd35d2b8e50878d424bc27241ee80e800fb607dd3bbd83ab2e95c1e3484d91d2c03ddd0f74bbd612ca8c0890840969a0af80f7a58909b6d9ddeaef2c1d6ea5ec42ba03ed974ae3b160f253bc445778fb686dd236f90d300d3a06ef3a559d2bbbc0855faeee8697add0dd94c1e4909b233871f6d3b4c46ed2376d0ddc8dde434c01a681a6e0d3a069781ab01aee0d7f036881b640dc006e5035801af80d980da7037201b080daa0dbe1db3211805ad43b9f08f60b2e82ba0e95c10be0400447da47b0348c09070219012040b2a881f420f020f810f63b8e4423b07e878fa1e6909b2ee221a3c0d270687b13282cc218490a9c056517b02164514b40632031882e3816b685ae1db622bdc0c1a05020282029ec1ebc87a4425001464116e092f050f82ddd732c8ba65971059842bf2e82917ec3a3745bb0adb9daf8e95c20cc85741d8c26a35523e23ee0840119903aca40e1dabc1849165c859642c8104783ad22afc769a0b2e447da16241d6c8a7e02ba829d8b34c15d178dceca908c025ec42ba015f0767691994697a1a6572763b29034c01a681b7406e9036d07a60925c236974ae3a341d28211f8765c07d943ed2ecc4400c11e2163616db4c1f987a9d8b301c86dd21a601a5ea48275c2ec8e1a6c8d3b469b81a781bde0dc774893b1a1d2b8e9411d4e87595d6d813641d6c8579634d05741d2b83a9d0eb284d9634d3ae2760d061242a702cb918ac0b17483ca1a606d7c236918ec8c7b463b818f8192c0c9f5c430aaf1c9db96b9b5682cbd75e035e916fb2325919348c9b463b831fc0c820692065b01a446c7c096e58d1a5554182c85be738d0b2f43272194118ee0641032c034780d28096e58d1a556d6c7c05be0b2d0c168557b9219d2b8e8d075b8b5f742bc36ad82bc3ad382c482cb90864048106dd292450d3006d10acb307e078fa13646834d29e0ffc0ffe07ff81fd81fdc0fef43fc01c481c4c074803a481dd41efe07d007ed01ca9753e8a5f0247012301d7488fb43562356d1abcba4d034c034dc0d3c0f2646b3037681a6c06e2037c027f80bd285e84f0889be01e7489af1d5001e2175421f720842daba15ece8d64d88e5f21ffc3a50423f0ea59753209fe1d750ffe1afb013f83c443ff874b40eba5afb01e2174d03a57079321f711ffc3a8146ed26a3523d806980503834bc0f509a46135b215d1d0bc3ff874683a714993a31d918f68c77031f01a201a3c0d271d390e9cc4d821ea2140e6e420ae8c53a74d88a27050386e410ae8c0a61ffc07a854aea15d1360c10982332a85a0697a1a651a6cb93b034c01a681a6e0dda0351037bc6ca017a274a63a5643d32d6a7469086674350aef6dc306e0037b3a4490f4a667515ecdab60800ba40420439f883562356d1abc8698069b81a781bb406e2037c017a572fc17a20a0805f80c213a08447da1ab10d300dda1d1a3a2d8407ad7a4cd342bbd7624275d744613b2108ecb6e72761a03081c2a328f08c13e9d1741be0f08c296978cc23ed1ab48d5b46af21a681a6e069e035101b880df0d94213fe13860b30861257a0a18a416dc0dd645fba34dc378c219dcfc424bc143e139a1ffc1eff1d753a1305d32710832f2756065f4e80420041a681a6e069e0351037bc1b8ed942141e84e009f305e846ed21a600d58288611f7089b05f3b986840fa34d91a76b93b069b81a7854588def06e3a6f882a7023ed0d588d5b46af21a601a6e069e069f837680dc406f802f4a17a172fc21ba6bd2bb161a4c8d27463d018f80cfc067a02b2057186b309768309215380bb48c566b050de646f3a1bd10d300d37069d01b800ddc06b51cbe05e99ce68118514ac35e957618608864b2326d18ee0641034901a446c7c1822165e8611434201a480b448bdf187708da4226101b8597a18450cf00cfb034201a48187685a242b202c68150e2b7e165e995d0c2308da463b0193819f6080f423c2151016362b9a1a3c8d1f463b831e8732c8cbe02ea1dc4846d218450a12050a050b03de90f4287ac5b040226c116ed83259fa1002165e8cce034201689180c04aa09e108da42160216810b60e074382a1c190e088a1f028cb60f97610e604118e8461422d3630852b0d7a55d86305a0b30a1e70c25059844bb225dd696005b816b736ad72e90b2e42c4907990030d7a45bec8c96464da31dc0c8206920348a0009c998e4ac5ad405e942f422e98176c0bc61ca18e4f8729839411cab83c7d0f08874007df03ed81f7404d96f01395447332d2e039a4e5496cee3c3a165e86115bbb22f5817ae06196edf08da4308a14240a140a17078d23cb910de085f6c1f206f207134b80f030edb43b0ad2e076343c190f92b4b80f1d0d2f469b234ed0d300d37034f03769af842aec2cacda051bb48698069781ab06d3ce4b2097c133220708444039881cf01cfc0e8e074f83a5c6dc21d066c0888b6211b040058bb8ddfc10bc040047ff8e099088804480224811280e62073c073f03a381d2e0e9f02048205808f2071c5c462e3c5172c158145c781d051cce86e04370a1b890d30069a069b837680d4406b20360037bc10fc0e6e42580b9d80e74850204f7a13d50c18d9160c24b68146ed2376d0ddc8dde434c01a681a6e0d3a035b035fc0d8806e0037b01ac00d7206be036c01be80d680de703650e2941cceb8cd02caa1640189c851605d7821f818b484be05f782fb94a0c18490a9c38b04282014080e70873a445b8e2c8717e0c4e458ba164015ee165a0c228c4f02c401d1111360462464b231dc199c0692061da1808146c13c20948087e1cdd054e1c4781d11162ea552039c2226c10fc0e6e57a80bc557acc1418713806124597216550b200c4e428b021f9c23418490a9c388f1c0e82c5d14ce861e03150307910fc0a3f427a011084bb418495cfa85886ead0612439aae0a470748506181301d056c9e387f457b8b9f5165c8590706f0b2f4309215380e888a761c282e0c1703a0dda46eda1bb914ce8698034d034dc0d8806e0035801af80d9806d8037201ad01bce0a7b058ba187818ac062a12a9021f8183c8738451fae12911360a1f04ed016b816eeb61d04df81689125c054104e3ab6302a5416553f14854e06eda1a680d4021ba0b30894605ada171825d4166114ce8a3f5c1fa305c17dc18be13df0598462d230790bac0c0716b70e67426c8d2e1bc041620189c86f6434c01ba41bb40abb5f11061242a70da0d0bd28698062b036bc58bc2e580e82b4b81ccf0fff1c08838dc1c760e46039201ca01cac0e5a7027061242a7014b00c582f11458ba1a600db0b683434d0ddb87ff8db843934d7a06ee408da42cc223ed08fc374f02caa1614090a058a02c4824186f1237b70ac08dd446ebe11965b41a17a50bd08d37034c02ed8178c0bbf06bf01ba416b6af4102dc021bc6f0837d41bf121114088c088e073321cd11cde846244978287c192ea6c5138f0b2f5beaa1248124c077203b821d850ec8876647632136411363616133d37c36f6308da4308a14240a140a16050b83de90f028f1a43d0a3cb92408892f044d81985138e8c770ccb08da4308a16000b020fb647a723f3d62dc8a76044d831dc19ee2b3e0dc09367434c017840dd20dda5f1105985ba884d9c6ebe11965b41a17a50bd08d37034c02ed8178c0bbf06bf01ba416b6af4102dc021bc6f083799078b81e246dc21e126f2e2f590f3537951bc2b6e18597a18450ba00f2743f523ced0f5284d9044d8de0d6c2c04a5133d0e7b078321f256ee61e3a69701e560a0813b2143e362b1ba3880f9a0d345b83562356d1abc8698069b81a781bb406e2037c31229b70a3c9d0f1284d967ed37704d01958196b536819b8cad77c0c128d1e4348a31dc0c820c7603270326c6bc40f564503027fc1e2ea9720f6b061246ed237790d300d3a037b036f8189c858a0b2b0590189d0400421f0219810ce50e20bc22d6a0bd105901ba4add083246869806ed1f8a97828c18881c431d95d9c8c77064b2755834c0dda8ac0a18380dc4a477165d04d9649307fe07ff03ffc1fde84de0e5507fe07ff81bf109bc38be0d300d2f4d8907fe073d0dc643e2c325919348c9b463b831fc0c8206840349019b80d22363e02a5230590c148a77032a832ddb70419605d7884d912dd35e9517b36b88597a18456e168bd605eb818686bbe0609468f21a4518ee0641063b0326ccd44dc251efcdb8611b4861147ff8da786dc28aff02c0016040b0408df0473030bc0e50b6fa6cd5351b6da336f11b5503c396cee897e08468560c6cec087e0f390b2f58b5a150862dc867e463b831e8192c066c068f01a14334e854a452b029dc52f0182a6dbadaba165e86115b4605a28597a1508116c199c5b020d81814ee0a7602d12159017fe18620ae5366b6d3f08da4597a3ffc6d2636b80cd3a32591934af50063b831fc0c840646067d819b80a948a77053b016890ac804a818b5a1071091221ea165e85291af4a193918ee06580336025b90a9484a8479f080f463b2bc515da6754a6cd6059843092d46c6a4885e85b4f8d605175c0baf1b4eb6179afab643842f04009362234d91a768d37034f037bc1b8e87961b74b5190dbd0a56118d0abf149882afc47baaec443372a621363c2fec0b7c0c3b44b7212d90be2b71e0a9c06ac64670692187706e0037b1e1182cc218490bd285e845d782eb80bc20bbf06272ba805adcd2e03c9419100cb006710597a3ffc4e7a04d802d1225bd0b640b5f52931a032d2507e1455f8a4c4101e8b2f42a00bc045a76aeee0336219b91e1c8c77063f8d46c0ce80684064d046450ab2855a453b810600b4488c645bd2074937c0441834221a191a1e8c77031f01904192c0c9f03200d7a4cd442cb94b90165a3406d7721e0cb5f61d5f07025afb0dfb905f861187872d7d875bc100108640484040fa8da82cac26bc4cf432580cbc0461429489868ac18c968ac183ffc190e10961bb4919a25a508b6022c8d8986bf4889a6c4908da4218101b9afd2245c161c08c742402325d18f41946198e8664463b818f8192c0c9f6c211a8125a506614331231dc18f40c96064f0d7a4463c26bc24089477098b06010272a277923ea1996140c441e1476d7f60cf0b6020cf506844343231dc0c7c0c96064f8d7a446344098533c1070407c17f861dc2369116c045920370421101f08563e5726c4469b234ed1a6e069e06f7af12846d2d7a4118e88c642260116023c4c44c46d414186a362f05183109b104dea23ee18ec064e1aeb080f846d22458122ed7666a3605e842f09cb7852b011e15d86d3aa11b4a6c70463a113023c4d7396b96078547872d5e87ff03f685abc3f1a1ffe35c15ae321c446b7c1ca26b88ad5e1c3d0fff1adf0b57872741ff80fe22d5e0fcb063a05638d6e51fce2d5e1f9d35b647470b5787434d6386b5a35a5446d2184515fe058002c10b78c3f0c16610c2485aa05ab017440c480b471a8e35249ad1ab5787cbcc4c86b26359f56af0edf846d26a044168254e16af01f8811f6847e0228011e108b2091608c306115499830ed5b588be6483105001ac581ec57b0c23690c22adc6457f816000b0408df04730b79c3f0c7a602cac1ff81ffc0fff1ab622af8157e0e1e07e703f191eee07e103c8239390fca84de031d0d5b86ad434b8697b055118a4080f88468d525ab4c12c9aaa4d590697c0b2f454bad3091e7c9cd43f0c2369165e8445022301d280e9c0742423122afc192c8c9a463b831fc0d08066e5255355003ca83c9c69721e42165e86115a85a1738174c05d502ea3548939a8f7783ff03ff81ffe34c81a9622af8157e0e1e07e703f190fc40e8603f201f980fc20e4e476f83e5c0fca863a1a978d4910b942f091646ad53828003d7d5b7c203e101eb528149881f856d642cbd0c228bd605eb958582f4a37690ddc8698069b834bc0d6826c4333f2c8d5ad70dda437721a601a6e0d2f037001ad04d8867da0ffc0fff037e22b1c717c10010b308494024a84ba9a730b0d4165e86115a7ea1740585c04c6429204c487ff2be786ada6a051a6e0d364d89080f463b231ed0c808c77031f01904191e0c96032f0347819760d2706878a5ed0a4c32c05a750d2d589942cbd0c228bd605eb8608846d22cbd699488de046f8245c69bc859a699f0b2f5a6da2cd9a67c2369101e8c76463da31dc0c7c0c96068f01a541a4e08c7447fb1418ac183258194e08c7422609369a6321f040f8c34b91eef34b50ac182369192ccc12165e880f454b22ded1154560c33641e151ccc0789078b82afd39ac1365a09417c85b3412f0268c1f85157eb0f25ece16620b140a2e5e95059845c3017102f4416611abe0d7b0274213a90b74128611b4b49c188aa2cbd0c9c8c9f463b818f80cb00c7b03433021846d210c00a22091704632231d11fe089a1a382d2390cb08c77063b2df5834d06be8597a184512dca953020d0203d18ec863c463da31f95d6a0c77063d018f818fe065e0657019f819760d27067b012b112f405640543816f8098a8adf42ea82c6861dcd1b012dc841a1822080f83ff03ff81ffe0658432ca196918ee0c7a031f0337c19ae0672067782a680ac0055542ea3421846d21ff81ffc0fff05578d0f90cb08659432d231dc18f4063e063b0193819be0cbe066b819c819de080f454d015804d8e0478421801444684285d4024c098e846d22cbd12dca9771a188203d0950041a136381689118c8686448b9eca846d21ff81ffc0fff063b231ed18ee063e066b019c419dc0c9f03380158015343115446d210c0122e08c7447f8226814f42a9e165e8c96464d231dc18fe0c760342032d9810c2369165eb2f545578cfd9080c080e02228111808e8047503a501d3808c48c96464d2326d18ee0c7f032081a10196c066e0348825b952ee05a242df320c846d22cbd673c8535029b029b80b420f6e07cd81f480fac0806059b82ce80a94866c466d2336d0cdc8cde463b831e80c7c0c7f0320819380cac0661034601a48197c06720347019a819340690065b825b912dea7cc19e3a25fc0980055653aa811e1122eca7a11b487fe19dc8ce91086004c1023c22458675c08c645dd8243808b0090f674b08da4308a175409840c3b59d7011e1122e08c7444d017d920c423690c228916051d0231914ae8458048703178133e12b211b484c5429281444118c845908f108da4597acc3067128491049301da40ee4096f432c21965196c8c77063d031fc0c9c0cbe064d0c45508600511130d332619c221845187407ee634d08da4308acd890a1207c1046f011c8624230a459b60152914ee0a76054f81540665eb22f063b825b918ec064e03420203d0950417a66d2096e54bbb321832c2196518ee0c7a1755a32f80ba84472165e861158d3217380b34061419aa2cc8412dc8658463b831d80c9c32fe101f332f463b831d80c9c080f599da325d19348c9b463d031fc0c820cbe0347032d80cdc069113e602a590a948550053b013150bec0526182d08da5363811e108600511048b81315118c8cbe420d031e80cb225ba191e0c96032f019b0152c854a42a8029d86580131611b48b2f4308a285c0ba0c69a11b48b2f4308a2df8106e108d0407a168920b00c76463da17380ba00c77031f032580cbc0c9f13aa811e10860c3ae165e861147ff8168017ac0bd7072d267e1981c9d5480dc31d8101eb2f6140d821f879f42369106c083704b7232d918fe0c9a1363b2dd8c050cb68597a184565b68b3f02d001868186c074e03f322afc11b48a7e054b219b10cdc8cde463b831fc0c820c76032703268196e3117101f0478448b88c68597ac978656e32bc432c21965196c8cb7463b831e818fe0641063b01920197c0c9a066f0caf5157e301e454ba1244124c0a7619600261d0aa4261a0a4a0a1f0288b20d876f326f8597a25b94f98297702493298846d22cbd0a6a0536053703db81f360f9642a522afc0cd88cda4337231dc18f40c7f0327019d00ce40c9a194e811e1086009170553a23fc463c2369122c08c64487012202ad42cbd0c22b26f455f8c0895b1205ce05cf02e7c0ba00c37030a0c9d9106e080f463b231ed18ee063e0647832580cbc066c03408327c152e8a76193d210c0622441921ffc326c4262a1444587c2a590cd88c77063b019d0101e8419156d0f7707e381f8583dc2cbd0c228b7e041b8203d211a0c7642d1231dc0b9c0b9f07e3a19c4157e155611b48b2f420302038088a044603a501d0908c48abf064b2326918ee0c7f0342032d80cdc096e54bb82a5916fc168a11b487fe07ff8c6990858085b0477037dd1bf40dff0707838580e20071407172100408dc047118fca211c640ec89614fc2a5a0d9c0d9f037b02a6c825c1965196c8c7a063f81920197c0c9a0262a1494143ec836165e985a1901816890a820bff02a522a5914ec0a9f19062347d0d208691463d031fc0c820648065f032d8193604c553e60149408a0231e6346860a4349218d818eec5a60ba8049814bba75d026241a110d0c8c77031f019781a3c0d270aada14480baa13161bf6a5ec42be0387d14ec185a0db601c3963d231aa434221a1918ee063e068f0349d000416610b78054105ff8152930c404200d0182d6d63868d1e468fa1a4118ee0c7a063f83458197c0cb618e5812d1098884a604a782e980e08870645e301404351a2f3e0b30892f04b381c1516fe8a0705db06a34cfec3ff82aaa31a34305218250d248d264693a29180a4c0be7063b831e80c7c065e03250333c1a0e066404c322c7c137c09670573213b822f42cbd0b4485d4024c2bd298908c6858c44317c61dc1845417e182a0d0886864846a31dc0c7c0846032c019781a360d1e065d89f3052ee096e540d820dc12f4054a454b229d8153e05500262a14980a24b5fa11b4861143ff03ffc62308aff02c0016041dce0f9e03f8a237c0c2a072858ae03add108ec5c21b748dbe434c034e80dc006f606ef312298b4a31dc18ec0cfb0407a22d80a8415c2165e8658068d834784f98297704b72168916fc05be02a52182514ec17da08c025ec42be03f3d14ec312a4993a31d918ee0c8f067b82b39159e8be7113d2f144aada29dc0ba8049805ef8b66863b231ed18ee063e068f01a541a4e2f144aada17500a240bdf031b06289899a1a601b741a244457012100ae0858c0b2b0d2f20710b2f4308a88a93fe40c3b431702fed8404ad806dd42cbd0a949f3202a0aead83ff03ffc0fe4a5ec0e5315813c230b2f43362337918ee0641063b01a10196e1327604330ea6165096e420d311493aa8478846322459882c11413724236962088658465b231dc18fe0c76032703268101ea7550cd3a245c23c42369165ea97704b7216890950054102df09cf4101e854a463b231ed14ec0a9f02a8031dc0c7c2e1d432f0327c1976045904bd011e10a22131661a8868443432343d18ee063e0320819600cbc0d1e065d8349c0c80155b4993814480baa080f4eaa2a06c0aa0097a098b0b2f5864a34790d209f38463b831fc14ee0a8f063b032d981042cbd617413270407a755114ee05a2425402ffc12dc860a432c218d818ee06922ab70b2f58222bc513aa48a8f02cc8126017bea8d2165eb0a7463b2bc513aa48c7702cc829dc09300bdf068f2a3489938203d0a842a5a165e8847054ba2a5914ee2eab463b8196012dc8b7e041b92a482a7034fc1a9e0dba0d24086e8d1127ca846bc18491b748dbb46df236fd0d30069a069d01a780d5806f60375037781b2c08fb46272be21144e590a0b4485f2182d3039183d8bc683c841ff81ffc0fff026c8c0881c3c0e86076f83e5c1f9c07e203de03f190fc80e4e43f2a247c09bc063a1814ac18c0eb4a5ec42be2e7b9811b05883562356d1abc8698069b81a781bb40de6037101be0dc9c18496088304503d2a289c0a282f8a4356235790d30069e0374837680df02f884627217881e6caf50605d30130c230b2f463b2190144548c770320819601a1e297704b7216f82d143ff8606884d918110bbf87e341ff81ffc0fff0793238fd158e1e525ffc185a13aa8bab15d3eba360800885e0437b01d86c7a1b255c201b2a5ce8a54e5f2e2cbe52ee096e48fb05a29383080f980d8bb403c8413646022aed00308abe115f0609ff03d2a9b65184cbde2601c300d57680f9797680edf87ff8bfb0600e0e4e439022afd6ddc3ff85fd22ed007e703f191e6caf8317f88bab03ad429d8101e9b51140da15290cb08cb64543031dc18fe2eab434801261518c11804b82857c03f0261697a1426685fd0afe657680e8687ff8bb4072741ff810f6044217d00953814ce84d5051d8be11157e2f8217c3abea85f662fd617c187b4830923ff823e00bcf42f42be215e820ba6061f030fc189e23f217b52bf1c47b83d9a4bce857c0a9fa7a610db286da46db236dd0d30069a069b834e81a9e0d7b034c81af01a9c0d4614e201384274c18491ffc0dde4d46a34e8160c0b0707eda36f82cac10010dd286ea434c01a681a5e06a503540207d0824a6fe08008b2f46c7a1a601a5e06ac040fa10c85f148abf14988203d4e0c866c466f231dc0c820684065b8a5dc12dc84a80b4507e203de08fb88f82f8697c1875582cc2153895ac3d7d5e62a54e157e2931176228f75122c066e4407a31fc115e0c9a118d0b2f53e629b650cb08cb65241a18d418ee0c7f05f301a100d2005a245fd860a83d2a1e81157e8f72179e85c00bd3061242c8a3139545a1b6a5d9e3d7e0c248dda46ef21a601a7406d9036518db846d2bd404eaa0478464faa5080c9c8c77032c2df7864b2326918ee0c7f063b032d96fbc17585c9017a61b1e06e906ed0299d0a2a0abb5d4f0a765cff0598430921538a78c2afc526220f943362337918ee0641032e019840d080cb75c132f3152812f1d08010611432c232d918ee0c7f034201a480d20294f061da2ff910441ff81ffe1013431d037bd0e588ebe469b834d88ccc213c0854207e0eb48abf47e7050105070281c0a0a900e122e231e5c722cbe0bc2313a1b8e78460c24854e06c7836bc1bb40a67458ba315c2f4c9b1120505a4a18ee06840b450d2f434c0376823e09b020d208c7f03372d3b83ff03ffc5df2072c42b08e4e83ff02b1c0ac41f960ffc0fff071f22b1c78b41ff81ffe07f14563872883ff03ffc108e293111eea19b10cdc8cde463b831fc0c820646033a01a3019340cb716fb8b7b410ee055a455ba29fc2ef42afc5da28c765159ab6f918ee0bdf5ad32e440c230abf5c7f0abf5abd08da463b231ed18ee063e064b0327c08f0891702260461855fae348e6a864e864daa6410c82063505ff01a443054329c0cb00937096d0c9b54c8219040d225556165e8c764320231dc0c820658068789cf452ee168a30b4ba22165e8c760342089f4407c16610bd08bcf45b3ad61830923139396ea1e81bdf0ffe02a10a06d3aa88658465b229dc18ee0c7f0ce6a34180d201555163f0c764ea9231dc0c6c05f13ff50fff0407a10f10c788c7a191d0b2f573fa29dc5d062e39101f0542140da1294116c8dee165e9f325cf30af71709859683f0229d9004475504e7a29772549084714a021961196c8c77063f831d80c9c0c9a52e5097744bb224f8093c40ba14ce86981b1f0b2f4308a1ff80a500521027f0626c1e2cae4542d7027f81d7c857c07eb229d836d8866c4337231dc18fe06840349034b80d2005a245ff830390be00c3b45db82c6862fc16610b680b6718b52c8d5afb2e4146130a65169dcb6b9500c61696ebc2cbd14fc185a0b34a83e514ee064051152190417fe6d4a52f8299e11b4884704fd8a4c447ba866c466d219b919bc8c77063d031fc0c82064e032a019c819340cb716ff8478823c2245c1134231e20f4359a0c788c7e463d031fc0cfc0cf652d30fff0407a89e42124b6e846bc36e90dbc8dbe434c034dc1a7406e0037b0379c1bbc6e4e101e8b2f4252810e8096a899b4268212f1177404980b45091704632231d089808ff047f0203d0834b7d25036203e118c88b6101f0b2f44b7212d909b20937453b82d7c557415000ab48419020c025b90a52231a10de085f02ad24190553cb4ed18ec863c5498a31dc18f40671033a821bc10be055a45470aa7853f06db10c020a96453b080e030c4080f56ce220b80c6c05724305215911a3c8c770cf104d9126f294f5b7d0d4f435521a601a740d2f037001ad502c4184518f6a9fe445529315b15107a1a9f0d4f435521a601a7406e0035a85a4812ee8976449d024ed4c141500407ca0082d142cbd0c22880f48468a64918f685a2431f02fed4fe4353d0d528698069b81b800ddc1692179d0611453f061680c0205484c31029d8101e99fb445d82c680ae48c3b42b22349d0c7c19ea4d8a336a12b62d6e36a28f760d088d0f463b819040cd806400407a88480a802cb91d4d107b0bd305f6182d07fe07ff038b80fe207f207fb03fbd5ada2d7316b12cb282cc222185a142d6205ada16f166ac15880c0ab3b65ad0b54e56c0376a0c6c7fea0800861247ff018941fdc8ac75a632cfb5935061242a70315c2ed429f830b42acf454b22ffc445466761ffc0710038921c50158e2d482d2507fe07ff0b5190e200712438a038b92d248b9605638b42859dab26a596e88865a872c9208012d414302ad3987ff01f001fb62b4a567d8680d64d466744422203e0800861243ff0b4405a3c2d26431283fd90c7411f046ed21bb90d300d37069781ab00d6804b9420f103682cc21ff859da2d0a05ada5a480b7807f159ab06e043712371d59f60698069b81a781b1e0d5b06f7834ec2026254e081c2c9a83ff01fc95632863a03702863964ec10010b3087fe167d82d6d2d240b8603e2812e51acc8698069781ab011f6843252910400437021b891b8e8698069b81a781b1e0d5b06f7834ec2026087b12a7103683ff0b3910d300d2f035601b805632169203e2903882cc235981b1e0dba0373012e5170c0b5b45cba371d0c741a81034f09538593a67fa0b3087fe164d0ac6416b6969205c303fe81d34077a03e201f140fa807fa03f2a12e53e560abf06b323af90d3009fe0356023ed08fc2a245457065e488c899e8cce8a9689b8898e8200287a559220fbb165801ff82d241f7a0dc086e246e3a1a601a6e069e06b30363c1b740d5b06f7834ec09729013020f09538103e8432047da1849160c0b070b2b0400437021b850d30069a06b301a880972841e088307fe056387de8200210c94c3c10010b30861247ff01538125c04b815aa21744174c2bce42f305a490bca06e04370a371d0d30069a034f0217c104c09960437834fc1a9e0d5f06c78365c1b7406e906ed01b140db40d3b040fa9258128c886e52a701769082a043e043d8289c534c08f602420187814ce8a3f428c0276858062c2116280b0183ee419781a3c098e4293060a87ff0b038589685740597293e960c03ff858208b2f4308a2afc586a2c3c1616a2f5817ae074e075fa561013fc182611b48611457f816080e8a05554ac18671846d218450a120a17073b03c69098c95830cbd0ffe1609229fc5816150407ff016440b2a0eba43f4a27f814ec6672165e861145cf017401e4e8f3b44d78267d28ee13121ffc07d047cb24d9d157e058c57f90ffe16078b0187e342afd606c54115fb43ff85814ac060e910ffe1602a27f81d74859126cf15041567abe48597a1248124c07644763226bc3ab21312165e8535029b029b80a9091000ab508da442d810b81c3e870e4703a1c1114ec0abf04d78155109888ce74320866082450478833881a04161e2aba1d6c87544753a29d8135e2bd2434221a1518ee0c7a0336019c4195c066202a42155112ae055809a10b2f42d12ac6d0be49cb60ffc0ffe07fd038b81d34077a03e201f140fa807f103f901fe81fdeab5b03ef21ff856ba2b6103f2a2afc08008598430921ff80a9c060515c621a601a9e0d8f06dd01b980dd20b9742ec217650b7805c1030f0315c18ac093a024e0299d0f5489fa15c9823ed3e020d5a46adaa8b10d340d37041d81b000d8a0d7a15130a3f83ff011f855f60ebe54e38a72d473616520b30861243ff015381a5e06ac06bf81b640dc00b5b42de0170456de07aa44fd0ad941d7ca9d854e381aa10d52869a069b81ba80dbc05d8430f031580b2216520ffc054e024e017650dd4869a03540a7601d7c89fe559f07fe03d5223ed08fcabee56be86983247054e0374ab5583ff02bb83ef4153820268639037b217610d301ba6132c176655c08698069781ab00db206e0037b0404c56322b4603ff03ff81fdc16921fdf040042cc21ff8562c849e040fa1054087c2b2807fd038b81d34077a03e201f140fa807f103fd03fd80fca8b5b42de01f7956588af615780ebe83ff0abc01d7c89fe54570598430925a49158e05d2031281888179e8dde48f6034e81b7c05910b2b0b2f551885a283ff01fc02d241fca0b3087fe157785a4816b68ffa071703a680ef407c403e281f500fe207f203fd01ea90b7807de44fd02bb811f6847e03ff0abc01d7caafb081c07e58597a1845157e2a240ac2042340b448be6060b218d40c6ca516110c6d0608008598430921ff80ba40624031283fd9158e0bcf46eda1a680d6008260969094683ff03ff81a9e0d5f06bd8363c0da80dba0373037681bbe06f9156523fd91fdc863a056391f094c8aa2b820021538104c04c910dd07fe07ff0a6f81ff40e2e074d01de80f8807c503ea01fc40fe407fa07f7aa86908fc07de5556215d00ffc0af602bc83af9534e3f5a08a411b20c24851e02790313917de13aa0b30861143ff01814172e85bc02e0017085500852804fd027dc13fc07aa43da23af909380452051386cf10f288469423622af80ac40b2602be01f9514ce8fd6453f013c814ec05484275219b917bc0bf7463f864b0189e0690061da17f860741ff854f20ebe4d9e215880fcaa9c728810400430921ff80a9c046015128a971157c0abf03f2a241c10ce0484021f02519103e8699469b21a681a6e06d006ad836781bde0a9b08098157914ceaa4220cd0400430921ff80a9c2a3e420a8a890103e87e5434ca34d90ac4069a069b81b401b3c0def04838219c09080a9b080982519165c855e4533a319c189c857e42fd0c5a8597a5610211a05a2453b81ff810ce0794551a22f7cfe7c30590c6ca8be0cbc263a3fe405f20308a64b120cc1a686f74a61820042cbd30b41b6c4407a29dc951c13804f7c20982004150008440a964336219b918ee0c7f0327032684d8e473e0800859843ff023ed1ab48d5b46af21a681a6e069e036001b141a6c0d7a037101be016b6901302e081f7915dc29dc075f227f853f640c25330a99445ff221085ff018f81a4e30ee0800861243ff0105408101f01041d810f80fcaa9e654f4214b053c4851e04f7a3139139e0c5a42c429c583ff013e14f1c1ff809c009ef14c987b48308a1ff8147e87b4462d8a5a0407c1ff83678856203f2a10010ffc29cb54e3a27e813ee07aa43da21278103e883b0cfd22738234c100108d888d7420a250d83ff015f03d063f5a0800881f4220a1050147608bf08d3061247ff017202d2486e143712371d0d340d37034f01bb01ab60def069d8404c4a9c29a8047da2c18160e0fdb45638595847b29a38453046c82002127808a453a20800882604838207d14cea9994309231982070087b178f0886179f0a9642a42667514ee8ace52b618460c02222a101f0a7e338b0611464b2326d18ee0641034201a480d22a55218fe326a083c081f4220a1a650d341a8a08008598469781b80103e895f16b7111b0d93098e4263226bc4bd42ffc2d141364093025be1ffc07a8427e295d846d2211c52da0478422c26c6848b8231908b4203e0898231e0ac815ca18ec8c7b4320231dc0c7c0641068f0349c1a1ea55208d888a611f70ffe149e87a88336219b918ee0c7f034201a480d20294f187704d904b7a25b9093089f2165e86360305230590c00596a4b2a969a0862155a10f6207e0c248c67437d0c3b4407a349d0c7c31ee0944133209b004a412dd0af61d750ffe140083ae952448abe056303f190fb8a9310c2d27df831b017c460b42cbd18ec8640463b819040cd80d0f054ba2a5914ee0a7f0b4504004240810c84b5a11a65162291e52251a463dff04663dff0ffe1387a219c1e4ca7cc42ea81961196c8c77063f81a480d20556e51ae840047ff0153820f28698069f81ae01b0c0dda084c234dc1a6c0d7a036081b8809c028cc047da35690d5c8d5e434d034e80d3c06ec06b781be051b48408043d81078087c086e425f03f1951d8a8e60fb90598430926da80bd2a38305d7a1e582cc218491ffc05c005ada2f1d480223834318031981ecc852e09ed0ffe140d09be8793441e50d300dda084c234dc1a6c0d7a036081b8809c028c84809a23ed0df0869e1abd040042cc23ff80bd08bcf45d302d9c0fb88b5b42de02e180b8228b307932a069087c083b07e3290041ecc850113df04d90497a705820a8a21051220b2f4308a3ff810be1098469b834d850340f26450f81364125e27cc432c2196544ee8c77063d012940cc206840349032f85060898e42ea81750187685dc0b45288f434c28868200237680864270f440fa2e981a6c8bcf469b9b3d8200234bcd0443ff8176c2856423f0a16850fa27cc4ead08da4597a16611ffc0658463b819080c9c06610342011e150c60b5b42d7016890950286607e322f181e7484d8051b810e0268410e40a8a045c08390ffe02f002efc1e748fc6426c0129408740a3709a1040046e3a1a781a7668221ffc2827432c2196518ee0c7a0327019700cc206840349032f850500f26450f81364125e226f046d22cbd0b308ffe1418816890b5c05d405ada261d131c8bbf04bd210c01f8c84a5021d01341146e11e20950061144378217c44ee898e4268217540a3830ee4766a06a165e8ffe13e603c99503227d013a7816890d088c77033609f8d09b06d26204210021ffc273d025403ce90bc40bc607e321f710a8a2746463b834580d240b7f4200240850c228612469b234dc1bde0c4e462782fec61dc2cbd1ffc275913e521440089809170463a3259192e8c9a463b831e818fe0c76066381a100ccc0cb6033709f301e4ca7df13ed2203d082a27d013a7816894e7a0f3a45e303f194e0c1f721ffc0abe056303f1947ba1f72101e8b2f420a89f404f1a05a2424c812d9138e894e137f040046e3a1a781a76408609b2092f12df0b2f47ff09c684e7626e1079329d944ed22780420a89ef40b44a26f4f1b0b2f4308a1ff81ffc0fff024c825bd096c8529029101490129c0419020d020dc118c8c96464ba193119348c77063d018f818fe064e03290331c0d2406450333019c80d040cef03370405d091489bf0218813910bea0b5e02d8017d00a940c3b458782c780ac02aba0b3085bc05ada2eb820f4040046ed02f3d20268def4433034dc1a6c207e165e859853b7016890b7808fb43562356d1abc8698069b81a781bb406e2037c02d6d20260bae179f049904b7a14a817cc1584182d0b2f53b10168944de9d3e11b4868653a9908d87ff09cf41e748bc607e329d6d4ea01f721ffc27470fb90ffe023f09c6810ce3c9a122c0459118d272a431f02458f64c2afd398416611ffc05ae024c82d6d12de85e0026c0f3a8ac183ff80cb0066c139e83ce9178c0fc6455f829fc54b41360094c25ba1ffc0abe056303f190fb8a73013912203d14fe0c76487f8a969109219b14e2819ba16cc8d1f463d0689834221a1918ee063e064b0327c118c88af202f0b2f4407a31d90c808c770320819b01a1e8f4209b2092f137d225bd0cb08cb6463b831fc0c9c0c9a4d910a1f4e0f0ffe042f8219c1e4c8a1f026c824bc3aea25be125e263a157e884a12de8b2f432c2196518ee0c7a034201a240b448be6053b8b66826c824bd371c184944da05e2189d040045cb014184d8005e842f4a10c8103e841e04bb235990d6a8698069d01b800dec06f42d090916118f096f4ac18658832c232d918ee0c7f063b0193819349b260aca2b6a0c228a1f026c824bc12de8658432ca31dc18f40cc7034901998137e0c3b42f884e4820804008407a405d115e0916118d0c7a0ccd04004427010a440fc118135bc34bd1a6c8d3b434c034dc0d3c0de606f78371cdc9c12101ffc26a3434c034bc23321f2b03c429ab10ddc8d37481d1b9042808100110be086702190207d10de087b3c510598430923ff81a9e0d8f06cb836980dd20dda037c899c03e56085f043381204120e086f03c423c9908d8846a450f81364125e0a5a028086919353e1e28434ca34d91a76899a034d034dc0d3c227706bb035b81b8e04b444bd8251c09ac85e202f00313916b6a26d42da0175862d423690c22861247ff0108010ac042808cca1e210fb8a496069b234ed1a6e069e06f78371c4c4e260b0533a98c00a300c4e462788fec1e4c8a1f026c824bc12de8658432ca1969196c8c77063d018f818fe064e0663833380d0806920333019a80d201017461da18d414ae8486131a826fc138e84e4444b82f7817ce056e0fd30b2f45ff013c1181e894f2f3d05984309215380c3c0c6602f422f3d16ce08670bb50611430923ff8143c0a2e028a831391e4c8c5b026c824bc12de8658432ca32d918ee0c7a063f81a480c9006660348030ed0c6c05f1060b213990af2227e11b4861147ff014041ecc885f043383c99143e04d90497825bd0cb08659513ba31dc18f4099a028c812900c9c0cce0349032f83c50901744c7224380baa04f045ff0c3b92f3a3a5c1f0c0fdf12caa5ac8200296844b82844802248112811ee047c03a6020580e748501046b2353d0d528698069b81a841afe06f6036481b780ddc05964597297200c2489ee4533a18c40c58313a0c248c67051d8313908828c56055d8bcf8200218494b2a25ab12d6214300a1a0f5a42808299d1b1e86c9434c034dc1a5e06a908cc811b111ae8412045f081f822125a6830922c180f648b2e4280a57e8f95890404aea85010507233784ed0966d1cfc07b803e7096552cb4953c4ae4259507a781e880c0a940e0c24854e0503895f80b2c8b2e4583895d908f4062012a72363d0d9086c9434c01a681a6e0d2f036c01aa423320b17422a846c8200236e90dbc8698069b834bc0d5211994a97241011d98466436e623ee08008612422401124089408f7023e01d300e708a07046b2353d0d5086a9434c01a681a6e06d9037b01af80dd406c9036f01bb80b2c8b2e52a90313918ce05900533a2898f4c418490c58062a09d504e24a910612428601434533c11b111ae84124a1b04004309218144a188b060583816100c4c0e8f03f8023d8187e0b2e46dd236ed0dbc8dbe434c01a681a6e0d3a069781a940d6c06a0035201ae41b0e06cc06d381bc00d520dde08cc894484a3c25214204022fd09541001103e845628dd040042a70944d0824081f524b021b910f60ad6425f08e0c2fe48e59248c10010a5c0a2f446ba21981076207e4a12873103b525039270094004a068f8703c12215905dc904048fc1f2b4903040042240112411ee074c040b011e41cce8505042b0622408d88d4f435421aa50d548698034d034dc1a7406a1037001bd81b0e06c9035a85a4836d41e110533a25d9134c11060964247d126d81d041eec920a08008612525fa14300a1a050e0707839dc1cf40f8707c78900c14ce8d8f4364a1a601a6e0d2f035081ae80dc006a908cc8235d115c086f041d88dc91b9c921d4904840042cc2184908880448044b037e81d1c074c074f8102449228588124ea1a600dec0c4e5251016591b768dbe434d034e80d980da703780377924c4163049268846057701805098416611b2e0da606ed0377c492c243215b5059842a7051c029f4164047fa3a1a0b30854e0597236ed0d3406cc06d3815b115ae85b90a7d24824222037e848081d12483e184648fc08fb4db9a2969201c10991ff411e408f4240d05972121448ec904a1a6e465a1ffe2410071b81c900e500e57072d037dc488e858c1227091a10b1224041c9f0611430923ffc165c8dba46dda36f90d30069a069d01b800dec06a006d381be81bbc0c4e462788fec1c7ea44f0727a2f9c0af20a76484108a648590fff02c80393915dc06010c31029f919fc3ffc0b2c8dba46dda36f90d30069a069d01b440dc006a003660369c0de006fa06ef090101c9e85890453090b1218c8e142fe416610aca142c51bfa16e42b6410010b30861242a708fec086c882702b7218a40bf20bcf51fa85e9914ba1961196c8c77063f81a480d200c3b431a8c169209215d008d0046607dd9eff87ff81c99481a0484165d06a9480d0dba436f21a601a6e0d2f035484664348c048108d50579463d23b242342400855fa3e78200220e808848f3a157e0aee47cf059845d783169179e85e942da017005adc31e864f429f8ce1c287c09b2092f04b7a19610cb28c77063d01970197c097a130f23dc431b017c4182c8d1e4348231dc18fe0c76033708848407c2cbd0c22a21c45ff01800187686924693a31dc0c7c066c034302a5d14ee168a08008ffe07ff838dc1c760e46039201ca00e548e56072d037dc0e448721439328eed0d300d2f0208081f86dd016590b180601057706188467e85424261226e1a6d061243ff03ff81ffe23374284014381c1e0e7703b501ee01efc07c047c303e1c0f8a8f8f03e40391d0f0487a247ad28ced1ccc441434cc17504c743dd9469488ae4727040042cc28e1d1bfc100110de083b11b901ef146f2059642c60180415dc1862053f0ae6841382b6916dc05b40bd3059845d7017a50b6c13320800854e02fe05a1456d41071453019621b748698069781a840d7406e0042fa35b8557821f81e5e84d802520146444502369101f218e1a5f07fe0423025b90cb08c77032101984199c068c020e2134109e08a8605ff0bbb820021661103e84414433026681e368a1f026c824bc44ee04b444a3889f109ac85ae02f00b5b830082bb830c4185a1115083e40f78a33c119fa1630087c84aa15cca2f5445d223e82a1080f82ba015f01eeca31e1ef707fe119a26cfc7fb41ff81ffc0fff117e03fe81c5c0e9a03bd01f100fa807f103fd03fbd0e588f1643da21ea9463a857402be01f791fac8a7641f90400514681804437a059642c6010010ffc054e047da1ab11ab68698069b834fc1a8e0d4f069b011a910de0412043721159103e9f0104bf01598082a043e03f2a895144aa0a7e45eb059847ff08b910b480b4e117507f9880c06868c3102b7d0ac88678433d231dc0c7c0d1e0693818250be2556e45d023ee30b483e60d588698037302e6907bc3ff81ffe22bc071b838ec1c8c0724039401ca91cac0e5a06fb838f90e4487214393218491ffe060105770616844541e51107c8393911f686ac46af21a600d3c0dba037c01659165c859006272313c0b100e4f453b20fd820028a35138c2afc15dc22ae453b88acc101e985a44250b2f4320288a90c82060036a50b2f4308a8a64101e8c76463da190144548c77031f0190417fc060003440349c1a1e0c3b42d1217c409320ba716cd054030230c770c8504d90497812d1129c080f513e231d90ba80b66463b8688847da35690d3406a628db0b2f4308a2f5817ae05ec03caa3f5d143e092f02bc8139138ac1826150c168a165e894e04a792a48643a31dc63b419610cb28c77063d01970197c497e4490857444d306e2469b909882cc217a10bd285e02c89040042a7023ed0d588d5b434c034dc1a7e0d4f069b011a910de0412040fa21b93e02041504bf0895415dc1e1215dc0edb07af21c340e8007c903dd03ee80f3484d80252014644460203e165e8ffe1103a12440924092603baa1d851d9e907a44790be7053b20ec82002353c10de0edb5081a15f008d484120f8081d9109b005192ebb063c463da31e80c7c0662065d96fb863b280d910cc31d90c788c7b463b831e80c7c06580331032ec0968899b449784bc910808848101e8611463b231ed18ee063e068f0349d104c21180a802a5a0c22866c4337231dc18fe06920348030ed0c6a182a1ffc21e303fb01c480e900f7f03e803f680f108f6643d42180443d2985a101c083e41f8c88fb43562356d0d300d3706ed034d810de085f0200221f8087c10213c510ffe0fb90d370dc50baf05d703139177c2d6e0800a0fe50c683d790f48870d03a001f241f6c07ba07df03ee80f0886010c31080e0438488fb46ada34dc1a6c087e021f01e69103e84d802520146410cc080f478fa22ec125e5f3a0fb2a1a710de215f00b2c907a1b7507da45f3818251a3c8c770349034b820f4061146dd0376826e0059545e7a4761176c0c4f061da18d416340a3618bf058c083d886710af807da45f3860fc41d8880f4a24022ec5734100111f686ac46ada1a601a6e0d4f069b011a90824081f420aa130832e01984b7dc1a606dd4100111b485984308a1849420a2120047da1ab11ab68d5e434c034dc0d3c0d4f06dd0376842068d36037101be00af8085f02cb211a9165c858c022a016140b10081f4f8083139082a043e031902f3d174c0b6705ada16f04284214c10a8885210a140a16073b0237808e4078143d623ddd1e5c9240430081290193c84ee463d0ccf8597a14d40a6c0f96455f973c846d218450b0421070fc3185a109fa84c114ee06010db60f5f846d210b8420e1c3a11b48611509b084c10b04074503f0a5514157e422a165e861145eb818040b448739211b08da4c31080e0101e8446044785718200216591b7486de434c034dc1a5e06a9040fa104823542cbd0c228b9f03f5215f011f6840043562356d0d300d3706a7836e81bb40d36023521659165c841202c6016140b10081f421f03f1d157e0a7e21150566083d010011a8e0d4f106f07c08235441e907bc2f9cf9fc7ce00c020be70c130abf053f13288309237680bd085e949b8218c8157608fb42c8a35690d341b6a11b4a00610720839408f0844504478568858720bd867ba19f118ee0c7a03490347d00042cbd1ffe20c1424881248124e076a03b821df01c769f2b03b0a7ca409fc07664fbb22f9c0a020ecf4300818251a3c8d1f463b831e8199c06660277214802724815c417682ca0c6a688e3e527dda17ce044e0ad306124286014340f90078242828299d1b1e9a850d930fff104801c081ccc0781078703c180f120e3e43c601e1914ec1f290fbb23bfd09f4050105f387ffc30b407804db6018040f0a8609443f034791dfc8c77028c83338101e88bb025484f087ff8141441008f8e07d703f9c1fee0e5b43f6229d8323e0fce4db62616913f418ec1eaf0fff0f95839180e480728072b0393d14ec20680c2d06db040e6393a14ac182a20f2869806ed023ed1ab68d5e469b81a780dc406f80b491e1187ff827dc40c01c8a0d588d5b434c034dc1acc816a20f2869806b3023ed1ab68d37069b01b882d2466d6096404fe0597a3ffc40228535053b01fb01c9e8e1f074383de81f9e07ea07bd87ca430b4086f042f87dd90f4c850103d821804406607e0455f829f8152c88460407a31d93aa48c77031b03478305410013406043e043f023ed1e6e86ac46ada357909b004a4034c034dc0d3c06d406dd037681a6c06f8040fa21983be8879148ec224bc189e04b44ea901961101e8c770423015080c847dd61ffe1ff0071b839180e480728072b037dc1c9e985a0eaa1ff583272194118ee0641068f01a503fe4556e18ec9d52463b818d80be00d1e182d0d8f06d7836e836c4299e3e70080f4ea9218d80be0305a0800861244378217c3f9c85080286014341c1e0e7703dc03df81f0c0f7b4c2d06db03aa807bc421f07f4c0f448a070533a363d0d928698069b834bc0d52645617ce1f38060b218d83aa4203e3f3e1f290fbb214043f8c1fc443e627e247a341c153f12387e08009fab4fc483a1c1ef40fcf03f501ec130b41b6c03f0210f810fc08fb479ba356d09b004a4069b834d8103e88660f9901e45125e12d21cde07a107a701ea40f40985a0300875503e70080f4305218d8ea9416610c248f8e07d703f9c1fee05a405a7030f830b41b6c07e7223ed0d58869806dd01b981bb411d805cd01655157617a23ee61f76428087e090e140f5b43009e5e846d27df108ec08ee03872389cf70479790c0207ac03d883d9c3dc03d7e3e101002129c08bb083904004d01810f810fc08fb4c8fa1ab11ab68d5e428081a601a6e069e036a036e81bb40d36037c0207d10cc08da4ed7877d117ce058502c90476126e00c4f05e7a2ed83e901f41442d8381d0e088706426c8287c125e051904c3251dc4cfc2cbd14de0f5b4567218040cf897bc0c1308da4eb687ce00c12860103d601ec43aa4185a3e590d1e4348231dc18fe0c7603371f2c832c232dd18ee0641063b033783aa8203e0a0a6d062334353e0800861242a70281c11f69a8d0c8f81ab11ab48d5e434c01a680d3c0d3f06a78363c1b5e0dba036d01be008d2841204372289814ce9f0d430f0319cd9f41849189c859105d7854fc2f4c23ed0d58869806a38353c08d2841208ad0400443d9438823d011f83a5884fa02808281c0a0a0a0e02980233c3a981e514433878ec10de085f0219012101ffc1edf4f6301d981e8c07a107a701ea40f5087a542be01e993d061e9230b46db211b48ffe0381039980f020f0e03b083c180f12078843c2a15f00f0c8784455f829f814ec1ecb023c245a432742c6cc12c18f8193e11e21ffc057c0fb9040042cc218491ffc1e92443d8207d1a5e8699434e234ed0d30069a069d01a781b4c06d406dd01ba41bb40ddf036d01b481b8e05650f4c016540fec07f8038901d200eea0f7f03e803f681f8c8afb4c2d01f7136d89b66029d017a515b68b6e031485fc82cc218490a9c0591430f018c895ac779cf47c32dd0c82337a11b48ffe0f03a15f03b5e1e8203d603d6c0f620f5e47afa1ec130b46db60c021e634f38a2f9c0c128690463f832d80cdc1e74078fa1e6909b2092f3a5b0a760f2f26db038741f810fb48e1f074383de81f9e07cc03c8a2afc14fc185a02ea82a593aa44c9e3afe9d640f2f01e453af63cde14ec0be70304a34790d208c77063f831d80cdc1b6c0eaa01d081f2c203e1ffc0fff071b838ec1c8c0724039401ca91cac0df7039121c851c7c857c0727a1c9914ec0be70300861680c129d542b0904004433810f810fc1a0304378217c08640484040fa34bd1a6c8698069b81b501b740dda06f78779cf0b43ff81e4c8f3a47b32287c09b2092f028c8129009688658432ca31dc18f40661065f013412312263a1ffc1df442be01e213c161ea20b30861242f4a17a1177e05e12c8b08da47ff077d10af8071203a403dfc1fb40f26479d23d9909b2092f028c81804094804b4432c231dc0c9c0cce023c222e8278416610c248afb42caa16300b200abb062722f3d189e0ba602eb072f4eed42cbd09220492049301d850ecc8ecf476321d9109b20a1f028c875644c342cbd3b860f1703c323c180f12077e477fa1e011dfc8be7050f81804135e0609468f2347d18ee0c7a0342032f80b44849a131d1d7f4ede01e841e9c07a903d3229d8ec8c2cbd3ac81da10ed7876c10a6a0a76074383f3c0f60938042a119fb8ec99d918597a18450ba007ea47b3a3c9d1e768be703008129009b205190304a44684cdc23690c2285090285028581e5c87ac478d213600c0204a40497826392b9213ba1f9e8be73b150b2f4ec0a14d814de0f5b43008618856fc23690c228aff02c081608159c8556467d218f86734754830b475de1ebc8f1f43cd21e91094804d9050f824bcebb47550eb9c12d1131c9c710cb31d700382839bc407c23693ac8080f422301cd10e6c8739426c824bc0a320601025217ce846d2216c1c0e870443832287c09b2092f028c81290098c947713370c77063d01a481a3e556e108c05420a950c76463da31dc0c7c0d1e0693955b87ff03ffc0ef80f8e07d703f9c1fee07f9472da1ed91eae878c42be0219c0fd88fbf43cb229d817ce0601026c824bc30b406094db601a411f9c8c7f043f032d81e7e84a40969061247ff86f250af80afa031d074790c420e5b4c8f8689137968698036c85918200216611ffe054e0e192647c1c760e46039201c990e500e56072d0393d14ec1cde0de7a1a601a5e06a106bb835fc0d880d9a03670367c0de406f606fb02a6c39f085e102af220f808808546451f0171431a410010c248c4e4517016280b2a86de46dfa34dc0d3c06a906cb011a514ce845102290207d09c01ce4041f055e820022f18177e0a3f4302010784f7c16480b201cd44de506e082a082ffc16fe8609468b231dc68f416610c248fff0e1a872dc1c7c84fe0e5e21a600dec0c4e4517072a814ce86c9469b81aa408d28abb02f422f3d16ce1c7042de0b5b86a78363c08d284820e55147982cc218492d2405e942f422efc16b685d602dc0313912ee86f6434c0d668200216610c248fff071f213f838c41c6b062727251177e0b5b42eb017a50b680c5a437ca1be90d30069a069781aa0e32410010b30861247ff817a1179e8ba605b382ebc0c520b5b471fa16f009b21c700234a353d0d508698034d034bc0d4206be040fa110110be0826051d813b00e448721430082f9c143e092f2f7f0c7a197d0fff044b811480e428be738bf0400437b237bd0d300d3706a7834d808d28451103f0400420406f28e2ac3ffc189e0baf071fa287c125e192c02732556d2f78199a0b30861242a7035dc1afe06c4037b0313938820469435421a680d4006fa021b22ebc0bd28bcf462d22efc822c166108a404e0055d817a1179e8b6705ada2e180b8209ef043f8a3f8377234dc0d5261ee0c249c210e0aa37690ddc8dde434c034dc1a7406d9035481b281b7c04694483051e531b416560c2486e04370a1a600d340d4f06c786f3d0db4046942c8a319ca3cc184937fa9a2442408241c0d300469436c81aa50b228d37063381b24533c3ffc1c760e46039201c990e500e56072d0393d1c9c9b5e1c7d061247ff86f2c1c760e46039201c990e500e56072d0393d1c9c8abf053f029d82cd20e3e4b49017a1379e8698069781b1037ba04694354a34dc0d9206de02caa4659090a590a0c24890602caa1b791b7e8d37034f01ad01b2c09764cda851e5134e0c66147f0d4f06dd011a5120c16562a5686983449061247ff03ffc0fec07f803fc81c480e90077507bf81f401fb4072a4da086a34323e1a244d0c01e2109020907024203f190d300469436881bd80d5086a946ab2355d2026069a069b81a781a7c0da7036481bd41b5c0a6742b286e4c15f687dc455f829f836cc166942f4a17a10a740c660a700adb8ac0817a52d0817a236e608fb47ff01f7109fc0aee0c2d06ddc11ae9a24435421a600d340d2f03688369c0aca10380240812101f8c9b6c429d029d815ae1fa6348c84810697a6434236410010d58869806a78235d10766a5e14ec0abf053f054882cc218490bd29b5b0bd10abf053f06d210a7459a60c24854e02cb26d002cac29f814ec0abf2cd30c570627228bd177c0bae16b7051604cb831390c642f3e1a1e168a0cd88cde463b8190418ec0cb70407a2118094a25ba0b308afb42b2829f82cd28adb42da133982591b3c83161368883d91f0858b859586f79013820026a3436261a180d8e26cb50d300d4706a78689031b20469446ba10480af8115a0ffc06ac037b0404c344485740d8f01de80fa807f107fb01f79323e1a87453f07e588f80647cd0fc1ff81ffc0fee07f7a6a0411f69a24434c06230cfb416610ffc0ffe0d4f8404c35f60fee07f7a6a0411f69a464697a34ed0d30069e06b30371c2d24097744bb217a50bd085b802e20b5b83ff06a3c1ff40e2e074d01de80f8807d403f881fe81fec1aba047da1001165e85984308a18490ffc054e0d23220ec3536843204338241c09080d2f42ba015f028ec8794434c0681d1fac87de46b30363c0dd206f90d3ea29d814ce8541028f0279c189c84b94627824b80b6c05d9062d22f7832580c3b431a817f8181c8d1e468fa31dc18f4068403449925820022cbd0b3087fe03562356d334a8698069b835980dcc0d36041d86a6d103e8574057d020980fbc84b94d3ea2e180a84054105cba203d0b5c4a8e0df09a41034f0357847dc6a5c11f696df4d209013820021ab11ab68698069b8353c1a6c191408d9063a08f81a1286ed262250d300d2f03560691847dc68f1342469f60d300d37037001ad0cfb4356d334a8d37037116928200216610c2487fe03fd069390d588d5a46ada3579334a8698034d034dc0d3c0d4f06b3035ec1b0c0d8f06dd01b980d4c0d36037c069182026083b040fa22fd104c04120433012e508d889e604f382e1815f40a6745cba16d033e689d602c6028bd0c58165611f69a410809869150d300d2f348d046c44830b2e8d1e840086dd012100b2a858c33e7040046f7a34dc1a6c083b341107fe0c448647c31d81a180d0f81f100ff407aa43f2a2afc345408d746a7a1a600d5806f608099a2283ff015f01fac89fa053b061682a44353cc3dc18d861dc235d0d528d372de7063a0b4906324309e05e949b821a60b0141b810dc48698069b8353c1ab661f20800883b0d03a5a490dc48dc7469b81a781ab60d3b206d0432103f19a50c64823ed086451da0dc48dc7469b81a781ab60d3b207105e845b38bcf845d990c845f012b84f7c31dc1a3c18262d2409764819897783ff03ff81ff40ffb0717038bc1d340e9b077b01f100f8a07d503f881fc81fec0fef478b266b114ee0a7607eb26708101e84150ce683af90a0a057c0200250fd0d300d2f035601bd8103e9013020905b7483342cbd13fc08b60c55a2ffc0b44868549dd8d0e84ff0108830b42a5a165e863c463f2190118f40c7f0320819f819ec0d0f02b20168917fe2b7e0800859844bb225dd12bc04ae05ada24fc40fc22dcc8641ff8331c0ebe44ff199c8407a1088116c231a0d588d5b434c034dc1acc0d3604bb240d04bbc1088407c2cbd30b4054a42110203d18ec8c7b4320231dc0c7c0641068f0349c1a1e597e08008b2f42cc218450ffc05050c8522afc0fca991f4457064300f6898c9445f0655c11f686ac46ada35790d300d37034f035981af60d8606c7834d80dc406f8040fa404c082408660413012e513cc09e705c30299d16b685ae02da027580f548a2f44fd0313c315685fe05ff830ed0b448d27431f06868200216610c22861243ff015383246869806b30363c0dd206f90483810c810ce0484040fa1e511a6c8d3b469b81a781bde0dc708098299d13ce051e025ca3139125c05b6062782d6d0bb205bc062d22f7832580c3b431a817f82a94303a165e86924693a31dc0c7c06880343016890ba82d9a1a5e06ac20710976441f88bf8200210f8322608fb43562356d0d300d3706a7834d808d28412103f0400421901204103e84694697a1a606a7c27dc0c0262ae165e861143ff015210cd88cda4c2d231dc18f405280523827e80cf00cfb034201a480d2c07aa4c76222b815cc857042ff02ffc0c0c0564461da16890b0c0ba70c5106124c6ca1a601a5e06ac036c81bd811f6901305138114808d286a9469b81b242070152b4533a319c2c8c10010a9c0d3f06a78359808d284810209023ed10dc8d5b424e034dc09728d36020f081f8c62062753154869802be143f8200222f8317a8698069781ab081b425785adc10010a9c0d3f06b30363c12ee89764413040b9206889e7049d834d910dc8d370483837bc2026299e30c42b9a0800989d434c0351c1a9e0d660234a25dd12ec8481020901159127c40ba0d581035312707fe0c4ba26e809bc3c5a0ffc0fff0396226ec71f410011a5e06ac040fa23ed095c0976435aa34e80d5461ee080086ee469b81aa408d28448042f037690ddc8698069b81ab00d5208fb424084698200218490bd285e8431901645220c06d9436d236dd189c8698034d034e818ae0d4f06c7835681a8c0a67447da1354090214ba08830cfb433f231dc18f40d1e06930556d0c6c182a165e86114336219b918ee0c7f034201a480d20155b4613965e8309217a50bd0863202c8a44180db286dc462721a600d3c0c5706c78363814ce84d5147f04fa02808281c0a0a0a0e052d05cc02f76857c0c0422afc14fc18280c17060951d9e98220ee10b2f4308a1738173c07ea453b163e8597a14d42a123d6e303e078043c32180411740a762a0f1811453b03f5c0f6087a6445d014680c020ae6433f25ec118f40439031e080f8597a18452cd2854845eb02f5c0cdc8609463f869083b703d790f48878443ed222e80a34060105f3816610c24854e042f85f310d3006e60374821bc2fc808fb46ad21a681aec06da02c8a18780c640bcf42f422d9c173485da45c3025f8099004d62e71040043092219c08640f1f4497813642f9c8947025201e6910f6081f434ca34d90d340d3706bb01b681adc059144bd97b1827824cec667418490d5806d9047da164510ce0632078fa2f3d143e092f026c82e98131c8609465f231e868fc21bc10be1794424803b680ec48768445d018042f3a1dba0c64135a165e8cfb433f233f90d008c77063d018f80c820d1e0342832980cd2048a427822958129e060845f305a2855f829f815cc8cfb433f231dc18f4066c031e1328820022cbd0b30861242a705be811f686ac46ad2356d0d30069a069b836e80dd20d76036d034d80dc40b2e42c8a161418b6061e031902f3d0bd08ba605b38176916b6897e0433013200b780b86040fa1358082a1738455f829f821148a6e02a605cf114ee1759424881248124c076143b2228dc09b0099b425a2198518ee1962165e87fe07ff8203d18ec863c463da190118ee0c7a031f01904190e066c0331019d41a340cbb068782a590ab885de425e0168908488a37026c0266d09481ed6155c85484339231e866d43b6c1f740f5e43c221e690c0208ba028d170482ba021bc2e540aee076d83ee8b94c2bb83b7416610c24854e0b7d03d790f0888fb42bb018041174051a0356235691ab687da434c01a681a6e0dba0374835d80db406e20597216450b10063205e7a17a116ce0b5b42ed22e1812fc04c8026b01e6909b004a402782333d0cd08c7a031f032e8198c04bc133704810242010c8165c9476036f2547c23541b78833418490a9c16df4356235690d30069a069f8353c1b1e06da023621645090206320633821b9179e899714cf08fb4b521066836f2547c236410011ffc15470b50a14d00ed807d147d383ebc081807ca455f829f82d9485050783a2bb8b34c5b210ae8511e0a90866c466d219b918ee0c7a063f819700ce80692065f019c80d201553434c01a840d5808fb489a02f3d174c16a542be03e690882885f043382668155c8f1e44bd016182ab68a4e052384c582cb21b791a6e06a928810ffe0b4101fd80ff0077503bb01f400fb88abf053f02bb82cd211010a8605a3c3c4416610b9005ca16b70598443781571176c0bcf42f422d9c0b900b5b4a8e94348413853e82cc25394309410010b309654424801250092a0eda03bc03be80edc8abf053f0596415dc11010aa9a1a600d5808fb4b3481d89097286b4469b81b78a8f42cbd09fc05484336219b918ee0c7f034201a480d20155b431b01829182c8bff05ef85a2828081da111740aee030095078ad2017a50bd08ba609b822ed80d3006ac036881b800dec08fb42b2856cc2bda5906189c85d616b70c4e46330a678b0f22afc15dc539e11b48b2f4308a15210cd88cda4337231dc18f40c7f033a019e019f60692034b01a400ab885594487029b80a980ae642b822f5c0bfc0564461da16180be00636060b2291c314416610c2487c9076d83ee81f7c07da42bb0580416b685d605d705721189c8f1f45ff817880f348876051b826bc2c040784425302dfd09a08d17431f0cc68282952b830921780177c079a462722ebc1e3e89af0a95a217c0a020a07028283d790f488784445d01804143e092f28f90b2f42cc218490a6c0a7e054383b6c1f740fbe03ed2572016b685e005df01e69189c8a3705d783c7d135e152b442f813e80a020a07028283d790f488784445d01804143e092f02520263909e091f50cbd0b2f4308a18490b5c05d605d701689189c8f1f434221a1918b60c77031f01a541a4e0c3b42c3017c00c6c05120c5105984309250b10af80589045302dbc0b2c8b5b46dda2ef80d340c4e46d3818a42b6416610a9c15954a16215f00b6a059646dd236ed0d30069a035601b3011f684320a7d0b2f4a9fa560109f405010503814d814fc0544076d81f691ebc87a442bb0180417ce0609468f231dc18ec203e292a16622a7e84fa02808281c2aa48abf0577015210cd8866e463b831fc0ce8069203480554d0d3006ac047da2cbd0b30861142a7021bc10ce048402ae21655173c0bb606dda2f3d0d340b67037501769189e0b2f4308a555418768bd605eb8609831a817f830544dc089ac1f691ebc87a442bb02f9c0c0208ba0304a2b991a3c8c7719f70b2f429a946c8597a14d814fc0edb07dd03ef8953c16610c24952b434c0363c1b74137002caa2f3d090811d843160170011f6861e0533a356909aa069a03760bc78200234bc0d5808fb4240810c80908081f42caa20ec0dbc8469469b86a98242059587ff01fd80ff0077503e801f7128d80abf053f053bd0acc05484336231dc18ec0678067d93af87ff014041ecc8601045d02b990a9090ff19f705984309215380dc086e246e321a601a6e0d3a06d301ba41ab606d2047da159410ce0484024082b6d0c520b6e0bb50ffe03f4a529411f694d902f422ed8a73c52e840fc21bc2202157229be0b5b45c382ef8183c8629189d0598430922db80bac0c1e43180c4e82a4219b119b4866e463b831e818fe0674067d81a100d2406720348010011ffc085f02190219c09020f264a5ca1b811b8e8698034f0353c0da80d3b057da207d141c083b08d308da4597a52cc0b449055448712d382cc218451ffc05ae02ea02d6d155c85c802c301e211876863502ff013f8305416610d588d5b46af21a601a6e069e036a037980dc406f8057da21bc10be0a0e0a49a1724171e2d6e0b3086114309217a50bd08ba605db015710ce88675463b831e80ce20d2605572161818768c5b0627218a40bac0c1e45c38b5b85732263926e233ee119e048214cf11190cbd0400441d822fd103e86a6434d069985b7816d42f4c20ec235420ec45fc3ff80a7414640a2921dd928580771453b076e8200216611ffc053903e8a1f2914ec0f9a42be016591b748dbb434c01a680d580da7047da1204a1043ff8283e8a7e0a2687dc824093c98a1603b6c1f740fbe03ed214f0953c16591b7486de434c034dc0d5806a9285d048108d9040046a7811b111ae88a60209020ec11f6881f46ada34dc69b41b810dc48698069b8353c1ab6046c424088fb82be016591b748dbb434c01a680d5806d106d3823ed0aca08a602c48ad7899304eb9176c13d707ff0505c0fb88a7627910b2f42cc24d9c2802869806dd04dc00b2a859642f4a21bc0ae805c0083024a5c16b68675433b23b6c1f740fbe02d712db820022cbd0b308612469781ab01bae06f6047da31390b140595436f234dc0d52086f042f812040864086708302207d0ce88415041d821ec18ee046945e3a1978140e050502de017000bd28ba609c021244124c0761476321364262415982790857c02cb236e91b768698034d01ab00da20da7047da1594114c048415af08da47ff01fe00eea07dc457704ed820c0890e021c8203d0c788c7e463d031fc0cfc0cf602b20570833aa19d918f4063e031e019e419fc056425bf059847ff02f3d0bd08ba605b384e9825c04d8608008598430924d9c16b685bc02e404dc10d300d2f035601b440dec08fb42b2831390b14062905d7816551b7686de434d034dc1b4e06a9042f8120408640adb040fa105410760469450384e011db68a760ee10b2f49bd229d814ee0fd703f512a483c223c7d0f4884d9050f824bc101e898e463b231dc32f418490a9c0daf06dd016550b2c8484062b015f058bc1b810dc48698069b836e8232c165608008ffe03fb01fe00eea1339437021b891b8e8698069b81a781a9e0d5b069d823ed0902043204338207d1e4c8415041d821ec08d28f3a427d01404140e050504d78203d1ecc87a843c4231d90948092f063b8196025a42cbd0b308ffe05ada1f710b7805c8055f829dc0b44878843422343d18ee0641033601900152c8846101f04004597a16610c248ffe02a701878256012d103fb01fe00eea12dd097782f3d0bd08b6703ee229dc15dc1303434c01ba40bb488670433023ed1ab68d37069b01b88103e8b5b420a816f095242cbd0b308ffe0370037d816b685bc02e0816890c68868546872147818f40c7f07b3219f819ec060102b20adf87ff02ed80bc40f3a443b041810cea8676463d018f80c780679067f0159025be8aee0fb90570422e080f87ff029d83ee431e80c7c063c0342833f8101e85a2422e02ffc5734219c47dc10010b30854e02caa36e91b7686de46dfa1a600d340d37034f034bc0d5806ea03548365811f689070240810c810ce081f441d811a90ae8057c095902f3d0bd08b670bb5125a453b12a082a7047650d300daf06dd0476109080b1642be05968597a1510150e080f42d1219010c82343e0c248bb606330178814ce879a4280821d824a23d7a14ec077107cd01dc00fd40b1b053f047b0251a91da1b1f0598430924970232c8d370371049790b140c560316023ed0bd28bcf435623569176c05c0034c01a6816b686b80376017280b6c0bc743c3221bc10be099a026a8134820c08a674266019d10cea8a0703c8a31dc18f407a6426c8287c125e065e065d025e84c34184920c447620c24861e23b7061245db031980bc40a67479ba140410ec07b0483021804117406764573218f867f4109823328d2f434ca34d90d30069a069b8363c1b5e06a2245b08da481d841042088104e0835241e02222111408e7a137823d611f40917a48c02300165a0b18460a207c8abf2443059542cb215f008d011964309215380c3c0b1742428299d147c110611b4861148f8a16000b18047842caa16590ed2057402be029f823d806124242047700b3085e945e7a1700176c05484336231dc18ec0684068b0480c20f44762135e267e0b308612430f046591a6e06e205ada16b80b94105e43c0a2ffc16fe84a8101f0c77199d08da43e103f7823c429f88f4416610c2485d102e90bcf8242107b846d21c200e2211e211b4861248e5816550b2c857402be047502264047843840475518ac11d8434c01ab0832c15381b5e0484162f1101226b040046ed21a600d58085e20cb08da43ff01f100fe211e211b4861148cf811e10a140a170384029f88e0c162447dc1624597410010c24917946ed2377920f68698069d034bc0d5806d903650164518ce086f08332241c086408670533a15d0103e8f1a42808141410f607ac43c0a3cb909b2054842520266d223219b211b48611457f8160814fc46220d301ab2080084260214081f83092356c1bde411e18ac0632189d066c466d231dc18f40674033901565154c8bb620f9086f042f81569154e8674463b8671846d245ed0af8103e453b03de81f9e11e2165c858521b108da4308a44590ae8057c057d040f9157e0a7e0899011e10ed207c1030c03de922ce8c770336054882cc2184918ec0674034201a30226a913402f422d9c0a90866e466f231fc0c820690065b8451016b686e04370a1b890d30069a069b8363c0dcc06da06ad82e690a0a08fb42c8a241c18ce299e0ffc05bc02e4041790f0285f2027f03059101e852a0423025b9094a041902ef055c85e7a2ed810de157211b48611457f816040b04112a055322e9888c419c50ce48c77063d019240ce80cfb066d015690ae08adf42a4a10580c02117a0930261e1a6e1ad21a3c8c770cc30bcf45db1102859721614887423691dac0ee708f108da47b783e7823c440f90c248abf087f029f822061106208f0be70f430dee434d01b682c8c217c870c15650a908674463b866c846d218451abc869e037c021bc10be10ef023c21608154e8671463b819d014fc156a14fc061248708313918ac058805e7a3de9176c055c433a231dc0cd805790a910612431902f3d174c0aae4339231e819b40aee0a910400446d216610c2487fe02a70428808f0870803b483b581ede07c203e2242a820ea103e453b029dc1ef4858802c4841e520f606980374841991ab68d5e469b81a781a6c06f80627218c80bd08bcf45b382d6d0bb485bc043304161103e8d0f420a908c8200210980850103e440fa29d81a6c909a1ef508da4308a1ff80b04071103b903f78212e1fc61a6e058906ad88fb881f22afc14ec0fcf42c40162420f6108a4832215001a1e880f432086408309221bc10be106642ad235790ce8869e063b81be00ce20c4e42aaa18c8174c2f3e1bb48698035608fb846d21cf01d1c11e2080086e0437121a601a6e0d4f06ad8217820cc84480224846a846d23ffc1c8c072808f10b2e424208fb853b829fc82f41a600dec313a0ab88a9e157508da4597a416008f087ee07f305a28597a1f040f8c168a0b3085bc053f82d6d0ab88b6705db0bcf846d22bf80f7c11e20c24859542af21784189c858a11f705b416b708da47c703f9c23c423690a100f7e08f108da47db01ee823c423691edc0f9b08f10400421f0207d086423ee2062100208008d2f08178209840fc1078200410010b3084ae04af0207d16b68d3b434f0dc782002363d0d300d2f043d8219840fc23690ffc07c403ea01fc4101e8478463da18f864fc23691ffc0f7f07ed0478830921ff81ffc100807f703fbd0ff207c007ed831b80c70313a0c2487fe0637818e40c740ffb03e281fc81fec313a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17647 21742 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17647 21742 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 8] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 8] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [52, 32] (by decide)), ⟨(m.upC 48 0 [52, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 52] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 1 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 2 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩, ⟨(m.conC 10 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 6 1 3 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 10 1 2 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 11 1 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 30 1 4 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 43 1 5 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 46 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 1 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩, ⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩, ⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 200, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b100 b107

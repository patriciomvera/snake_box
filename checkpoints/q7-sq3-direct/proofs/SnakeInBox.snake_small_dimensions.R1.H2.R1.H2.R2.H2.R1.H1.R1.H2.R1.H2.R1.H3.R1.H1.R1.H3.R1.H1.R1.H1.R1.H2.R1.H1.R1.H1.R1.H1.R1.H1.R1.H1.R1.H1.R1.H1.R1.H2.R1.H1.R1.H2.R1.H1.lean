import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95118293082253))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 97316511015053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801122309))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48930482233353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 101715094462601) (leaf 101715094446217)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 125906229469349)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 91882494582086001678942224))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802102669463) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259986953) (leaf 57729796874309)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 44535388921869) (leaf 59928820162629)))) (.fork (.fork (leaf 44535388872717) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 135804250415303) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202699579599)))) (.fork (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961617)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 132507057660081) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8523833451) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210959) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4342087) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4342105) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4276581))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825564750)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe548142950295822f2b22769d3212a086b2388d47ff152050a540a5608bcac89da74c84a821ac944b11c2550c0a0ead07a28941514909dc0528029494e99161e54752a20cf8eaa17812a009f4546903fc8396c1d760f0e07cb01f640fdc4b080ee10ffe11f828f90a8b6a185689603fec0e640762078b83e781f760ff6299b8ee687ff950bc0e6c0738073d839f81d1c071925840e6f87ff03ffca85e54312a2001cd80e700e7b073f01d081d0e8746474701c64a78e53f242c8d1cea4bb53f7aa17950c0a862543827c734f1ca25853f8a7e553c02a17950c0a86204a82a172295e9dfd48703af54fd8787d4c9c3fd55011a2580ad603fc8396c1d760f0e07cb03e5c0fb207ee07ef03f1da6e0885629e015024a82a85d80ff222f1c1bf4a17806af8367cec3d50291b3e86d246af81ad00d8c06c5047734f00103c845a3b1153c0232906b246b301c4820240b1ea74d0ffe07fd81cc80ec40f1707cf03eec1fcc07f850c2b4fc90b234f368d200b278d2b0ffe07ff81e31a2581ce61ffc0fff29e014e990a520a560809232f8a0ea8710438923fec0e640762078b81e301f3c0f9f07dd83f981fce0ff607fb81d191abe0d6610c2a36181b3e06b229e6a22e8214c1de90234b4c68a4463cde1ffc0ee664bb213d00b1804a896110fff29e00295c0a540916283aa1d169dfd4cd83ed43ff81ffe53b4699382458091423e4039b01ce01cf60e7ea6470fff03fc81fe81cb60ebb078703e580fb207ee0743b3e39947684890254537087ff03ffca6cc0fee07f781fe10ff207fa072d81cb81d76075e078703c3c1f2c0f9703ec81f680fdc0fde0743ac89c9f1cca3b683aa12a00ad007ea69b694dc110ac537f0a3988d7808d2d380290ea419c6cfc4c6cff254ded0bb01fe445e3cb82a9ba2357c1abc1bcc4362a1ad00da446521b0c046a4234a11f299041dc109e8058c961104ee027d027ac13de077047bf31b0c3db43ff8a254521c299394cd8a66484ee0527941d5a0f423e411f834d5da2580fe7a68f0ffe07ff81cd80e700e7b073f01d100e8c8e8e038c815a40e80d3480737b249a4bb422ea968c3ff8a258218547fd81cc80ec40f1703c603e781f3e0fbb07fb14cdc1dcc84fa298b0f37a36cc69087ff03ffc0fbcd12c1cff0fff299601ce40e7c0e8603a2d21887ff144b00f180f9f07fbd22687ff03ffc0ffcd12c1d1f0746474701c668e74367c1b9c04b04296220ec099075ea1ffc531644ef05c083e04150817760ffe298781ee109f0530aa44d0ffe298301f0109ec521848092905c0e20c4f70e2552fa4294829582024a417283aa1c410e24a3f046af8359840011ae61ffc5226452781490a0ea856511f822b3c084852ed694a06f7410ee1ebaa5cc88c72973913cc11dcd2a9a5390b3b21e510f1296c94b7508ca081e46af2357c0df2523916af122346af836180882233e0b4c08ee444f048901b0c06ca0467a110847fc3ff81ffe0736039c01ce41cf6073e073f039fc0e840e8603a201d140e8c8e8e074781c64197c521842770293c0a4804fa027b013e0a0eaa3e8473d21cf10aca23f04567015a48b5e8bbb294d2231c08b452a142d302bf824480b5e42a8837581bce50894ad90579a94e023b91b1c86b106bb087b859d84ab45abd49b911de0b3b044f14a34a0fa233e19cec53f465f832d80d3206a9053544938633a15441b0c8d8743622357c0d620d66038801ae41b2c071506fb023fd16ae8b3f02d103239191e086e45f5010900ca0c53f03090125009588a2e028d14339197f48a2a45a04240633a3ffc0aa208ee4363236391b1e86c946af81ac41acc0d6b035c036180d980dae037c8383c0e2806f6035901bf81c4e08cf440f210d8a49485a602d103239191e509c229f86a6873b42d7918ce8b576843a2cd816740ae702a0148b0191c858442e0295ed0ca805f4025f22e3c304435790d608d5f0358836181bb406f60467b421d15ce083e1a2685848a3999228e9d2281c8a7e8cb6a1310680035350d187ff144b01fcf486216bcd21d42ec08e01171e1d58095d1d5809610ffe07ff83b19a25839ba1ffc51e9689603fec0e640762078b83e781f760fe6290283b998d2084f40254013449610d07542c621858633b47c11b0c8d8743622357c0d620d66036301c401b2c0df6195b223b91676089e05aba1688191c850c022008ffa8f704298de641ac91acc0d8f0b63a1104ea2c3ff81ffe0736039c039ec1cfc074203a201d191d1c071928e734715a33484d2089d341d50dfc8dff4603018141acc0d6b11a10363c1ad4240e3a8b0fff0737b270509e804a8026912c21a0ea858c95df519b4269141d50ad251b946c321b151abe06b406af01b48481c4652a362240e0234a75150d8c881e46af820fd98ec35790d648d5f06b3037581bce06f906c781c4811dc8b3b044f02d5d08d085a20633a1544191cd089457f029b9186e15e61ffe073a44f394648a08885250268144d916764c2e1ffe056511f8215a40e80afc42893a14880a4a099e02680301c181c0e7768bba2cec113c517946af835788c548d87435881ae41b2d44b60d7006ca8c6f0c6747ff9456d0b4408ee4363236391b1e86c946af81ac41acc0d6b06c301c501b7e06b2036e0389c3798d08f0647210841cf48c8f20bd86f758a7e1cf2a2769473047722d791ffe06c646c72363d1abe06b106b3036181b760dbf038c01b700dfc1bcc432cb423c0842061e0312839e909ac05c04deea1704a10a073c461d0227c4dfc319d7a900c8e459d044ec5abc2d6d0df286fa46af81ac40d8c06b906cb023b9113d18de134c0ad7a0eb321b158b5075958b072e8633abf1013ce5097447782cec113c510b288c011a91b0c86c446af835980e21443e18cec62268822357c106e0710023421b111acc06e806fb014b192dc2d5e14360520285c21084a2060468422d048923114319d1ffe055106c32361d0d8886c546af81ac41acc06b406db836f80e2006b906cb0375c0de807150374037d81ade08ff631ba2d5d10b6ccbe059f81960191c8c8f21f3019410e7884d50309030dc14dc467642bf090f01cf4c53f2867232fc0d0006a6024a012b10a3404ac44ab2147a262c31990d3206a9229bab7e00c78c533429a012540c4044a04256225598d1c8d4e451d8146815740660233f21a04138c136218ce85510235236191b0e86c446af81ac41acc0da7038801ae41b2c0d9a06d781c541bec08ff45aba1960191c886e45f510f980ca08c37049b077184bd42fa80ca084be461b8936830a14a2847721b191b1e8d5f06b3036180d641922379908b602342227c103c84d5020e04ea82d302bf82bc42d5d15ce2c1e19ce8ceb465f819880d52453746a78b7e0999467fd1abe06b649b10ffe07ff83fdd1fde8ad70e8b0b5e4633a3ff81ffe504442de02de816f60bd60322019141cbe0731075f81d840f120f9a07db81fc01fee8ffa07f7a1d15197c091608632383d1c2c8d5f06b5835781afc5048079b30d640ee490a623092221d161e059416f80279c0fca8bbb8c3d2d8e19e281dc99dc21f961ffe5020452b90b84a06807fa03af03c3c1f2e07da07ef03a1d9f1cb4ed4ff22243c98dc3ff81ffe09160245116c90e6c0738073d839f81cfe074203a323a381d1e071924e0acf140e80858c027a49d0a74e13dbc9f1ccf7227bbb3de8197c5009280a21df80f8a46b11e4f0fff2807940311d5e50061cff0fff03a61401839cd1ac48d308e9ba00d078603ec11ac43cc42d799f34cfa442070245c091c091e048f83bec1dfe078503c501e3808140eeb66d313dd10b28085727c0213b80a420524027b013e01dee877a67ec823b99eb086c646c721b251abe06b106b5836b80df20e0f06bb036d81c4e3ec55fd1918e021f442cd0df286fa46fb237dd1abe06b106b301ad00db40710037a0381c0e2a06c406ef01af80e1408874435811f811ee0eee4467a2668140e049227dc21760182c854e5213016002bcc319d484424824255224e8127c0778426522ff8191c8411040f93e990c2406504300815e50b00153a3d50925b136d0b5e67cfa297c0a6405919c1f4da6235893668976a85949ee94f84234ab0d640f2a4da627ba2b68120508dff46b5835a832473e3691d93dda9ee44f7767bd11a55197c435903ca936989f053dd21dd6c3591d9f343a5dab1028845d13dd99ee44f77465f13d45102e040c2358872087ff4f758787ce2883c64e1a83c091ac43cb42d790b7c0b7e8d650ffe07ff812a09e968a5a039401ca80eac0eaf077f03e1c0f8a0faf03ec01f690fbc87e003f0839fd197c4f4e27a7a215a7a8c154411dc86c646af81ae00d78086f110f130c42c8c68ba74e8eda8277013e896103b6a08640ffe07ff93af09d98cef7039b039b80e700739073d81cf81cfc0742074301d100e8c8e8e074781c64678a0740677d93bf59e12240e2793a44e91bf486fe63568357c1acc0d8606c781645c4653c6c3b140c16678e2357c1b3e06f9196b21bf91acc07129dfd07109e2f4f0e46af81c409e2c46ad9e1f070946b301b100da204b0440f220fc90342c9df62c2d791b3e0e0f0258a172860b435790d648d6a46af835981ad606f9070781c481bfe113a02c8bec587ff93b84737c3ffc09dc04fa24680e6f85af2319d1ffc4edc45bf03218190e073403b201d981e3607d107df83fa80ff807fe677033b90163e3f3e0a844ee102c88774845d4ba9a72481dd19c968542975346fa59e2936980fc40e5603c001f180eb00fce07d381d641f8c0f8e03c08b6389d3a3b6e1ffe07f903fd0396c1d76075e078703c3c1f2c0f9703ec81fb81fbc0e8756c713a743b843ffc0a521012647b81c410e248d5f06b30367c0d6406fe275701d781e1f298a1ffc0fff065f03fec0e640762076303c5c0f180f9e07cf83eec1fcc0fe703a32b6381dcc84f495dd0ffe07ff82c3c9c56ce436748210381c7c078c478f01ce5197d39121ffc0fff273d01ff81ccc0ec607cf81f781fce0746637d2b63820248ee6438821c490b180d5f06b30376c0d6406fe94c30b5e47ff832f89cce8a5f029801ca81d5e07c503ec01f841cfece6c256e87d4a7350163076d413e810ac468b2617043207ff9394c0e6c0e6e039c039ec0e7c0e7e074301d101d1c0e8f038c8cf140e80858c0737a13e88d5ad4b218cece4446430321c0ecc4e4903ba216301f9e8bcf79a704fa042b05abc2444458211dd4da69b570ffe07ff81fe10ff40e5b039703aec0ebc0f0e078783e581f2e07d903ed01fb81fbc0e8756c701dc19c589012614392c987e3c163251dd382c9c4e48ec22b9079987ff93869197c4e1e439503abc0f8a07d8270b8e7f87ff91ac40e7487209c1d0ffe03ff01f7a34a42d799c1c8a5f029901f840f2ac359076d319ec985d1ac41e744da69b610b5e47ff03ffc081c0917024702478123e0e3b071f03a580e980efb03bf03bfc0f0a07860787a1e280f18878e078f010280e728eeb465f1369886b207814767a215c9bc0468b047721b191abe0d86037c8981108d48b5a666721588a18c13b809ec04f8077ba1de915ee45f70443a219815b44dd2458d2c9fd25101a5218cc8ada1a9622c690df28df6434a21a550d2c8d5f06b3032fc0cc00cc6036301b1019ae0d06034c81aa40cf206a804772b7e011de089e043584235119e8eee450f011481334183c87d146b103cc03c9c0f2c8e9b8d7133c52520929100eb207818e5508d64633215089b0e89fa04fd813f813fc0ea7077d81f249b3246b11e4d0b1b0b63917dc781a47270c8f844e8182c860a4443b291817be0bef0433010e01e7cadd1080b07a882d73359114b6052e075703bfc0f8807d607d703ed81f7c4d6542540b7e909e8058c237d83ea90acc309644f7827ac0f648f7766b6a176252443199151e8689468b232fc0cc406a906a7b22ca3588794a6a8a203808880e96075303adc9aa4ad8e03a42163009e846fb164c21084163621dd089d12919a77d1ac474d42d7918cecbf1448b81238123c091f0248038ec0e98077e03c281e180f14078e0205016e416ee4c674587932dc999c0eee6673134a011dc86c646c721b251abe06b106b5837380df23ff347070389c16b68b5a4657119d4b4b4319d9a328d5f06e701be47fe68b5b45ad232b80b3c08fe0647214b10e22bd498ceb06ba037201c180e2027a14633a15440df48df646fba1bf10d620d66035a035ac0dbc0dd7037a0381c0e040e1e038501ba814dc4679463d014300b3c052c667d01630767d1a2d084208560775b323599daa426030c81825182c877a430021762673c18c9137c3f7a02ec01de90a2a84f17a83055102771322509f409f71fe811c9c6354352c437ca1be91bec8d5f0358835981bae07020537017a8182ca426263082bd9113c419a997408ee4363236390d928d5f0358835ac1b5c06f90707835d81b6c0e271f62afe8c21f4319d17d4097708488c8e8435828587f9c12f28c524ca76655023b910d60a16025e236b91b5e8d5f035881c400df4d5220d8c8d5f037c903b8633a1544991084ee1315aff408e4e05a12635331b416b48d5f037d237d90e2006b106b3032391bae06f403810167814dc4c89427d027dc0bd40c1652130227857b525c0767c98ad18cecc6a46af81b180dc807101aa421be91bee86fc435881ad01ad60e07038501ba898da0c8e4286014b10b180ecf444f021e808d088b60a2b0c67463d017f9243c1be47fe68ac716b54bff0775b0d641d9ecc2c4210cc5e8633a15440c9c2fba0c5009e705dd931041e0ca5d742b304b310b220689468b232fc0cc4069903548353c6a58adf803172316d46c606fa5e0883bdd0d62077a427b01b78113ec79218cecc2f081e21be51bec8d5f06b301c400e0405ea060b218290bfc0bff064721de117d404cc9805070a435a037dc81e530891c1e870a470b2357c0d680d6b0363037dc1afd2fd20c5009e705dd930040bd40c164305330341e0c859112fbb17dc0df2888746af81b18228084f6027c03bdd8d721dea18ce85fe05ff81de10998103c437ca357c0e200c8e45f509ab077741c0597f21c0a97e484fa042b012b91b3e86d146af835980d8c0d7b06fb0221d0b22412e97523b3e977a8e36039281cb0977cb0964292027bc13d64bd652030647d948c0d5e4359235a91abe0d6606b58383c0e240dff060b2182917be0bef0cb8b2f0a38d8cfac68824bc44707a1c210e12870a46af81ac41acc06b406af01c401b3407150368837de592c30590c148bdf05f78cbc110eecf8a8d6238fe975046b103cd03ba81e5e0798079383a6e5d945af82f1e84f20f234baa65d7a13b932152eb00b22468b2b6110a642c896c7a34aa13d2468416b909504b6742460246812360e97077d01e10970285d8089d22f1c480c0dfa437f237fd1abe0d6606b581af01b1e0d6a0443a405810cc04380777b2e0913de09eb03bca3bd90a1c4b84086d877684cb8281c936c85e10ccd29180eecc71a435e235f992148d5f06b5827bc13d60dfa0388038580ef28ef6460b21829140e0bdf05f7865c41dde89970287012d9220c130696ac8b0f25afa23a896c2058c0e93169444d7163182c612d6109f408560b1a8c228432648361dae0edf8e554b5025a2a1d500f94163525930ed782ca83ae80fe221935845218a009dc04fa04f7827ac912e3b7e11ac8c666593a2cb8165e075c07ef81fd05beead8e027a11bec0fd08566238d92918108e2ce865982105817decdd659d0853a055da347d0d208cbf033001a240d34b4da96351c8e09e92486202c0b5e4633a43083af605ac44afa1688126e8c8e45cbc6e684470223c0ec04b0a03a4a13e810ac11710467236190d8a8d5f035a037e80da4113a660b08ba027a490785af23ff81ffe4afb45bd01cc41fee8fef43a2a32f815ae33c524ba87e587ff03ffc08644aee440d81d791d8c8e6e465f02b5c678a4a330eb305690e810b5e47ff03ffc95b88a5f029801f140fb007da43ef239fd15ae0916065f12b7893a01f52163e0bcf82f30ffe07ff92b451e1e878c439ca2b5c122c0cbe19e2924843c0c3ff81ffe4a7042a1128cc1fdc07f847cb83f781d0eca8625609236969da890f098d913a82b2815a00fd4ca9107bf227ac952e07b6655aa243c110c129811dd4aad255721760178e2178118027a7d1fed28d654c41084323e8442183e2357959108d5f034ca34d91b9c0cbf0330819a019b42d7f046321128926a147342962289ce1544a6254ac211c5decc1f20f6ca38f4423924d649a48f2959108847034ca34d95b8e8cbf03308229c0cd00cda3aed0529052b84049924287104389215a0181e0d5f06b301fa9946a0d9f035903df9323e46c311e5212c50f6cac884423ca0b87ff929610a521012438821c491abe0d6606cf8376c0d6406fe2530a32f891d63a1e1ffc0fff03fc21d190fcca185021602c7c8d884bc21ffc0fff251db290494a00746448b0861637d43ffc94884a4b03a0215a59e2c2458430a33c58e47471a458dc5f799f5ad528c8fc3ffc1d0cca3c1f8d0ffe07ff83e7d0e7c8f8e50c2b3c587ff03ffc0ff08e8747e3a2b59a2f41c4952d08e321ffc0fff24e801ff81d8c078c07cf81f781fce0ff603a331a41122c04d12490a159447e08acf236c83ff88e660b1b2366928212024871043892357c1acc0d9f03590647c0962a38c03e028fc98d862c88442381ee15b8e8498022aad0284238319d1ffc307c564421a651a6cadc7465f819840cd00d1b069703368924e2d7f03e0223190894044c03dc324d493b0238f51c60367d0da086d146af81ac41acc06c606cb01c540dd0052c4513823b9191c90a5047790f99191e08ff45ef8167010cc0a6a0ab3191f42210357928e69c2a46af82cec0b44f5b21ffe0cbe24b8039b80e72073e073f83a180e880e8f24e0b26fd0a50492611f8492187ff90d6439d43ffc095004d224bd21214148c05261c47a1b191b1c8d8f4364a357c0d620d6606b58367c1b760e060707836fc0dec0e0e035901b700dfc0e27089d0211c1636499e11f8049cc3a0c3ffc0ab4307c564421a651a6cadc7465f8198408a40668066d02319924e044a0226039e90e78929864c1030590c14b4520cb8890984658344444ad09da82d40207916bc883a020e0161912bc8c4e22ff492142b288fc1159d25b686b28fa21ffc0fff07fba3fbd0e8a8916056bc9218286159ba3578211c11ac8c6647ff03ffc60f8ac8842ec81a650d348d3656e3a32fc0cc006610334033ec0d08068503448346c0d4c0ccf0339033e80d4a0cda0677835585afe492716fc023190898040016742128008b08a6a0ea48104812d40482048301521096430c5051fa266d09888ab702fd02ab90aac8c970c790508645b0c67436821b450d620d66038a81ba00a588a2704772323987cc8bea645b2e2411ad0fff04f7827ac0e78c6c31cf505ae47ff03ffc920e8b6705eb01cc00ec0078a07cd81f700fe20ff643fe03fb90e8889a6065f124215ae4309644f7827ae392c1af163e6471e86b21e6a1ffc48da4294829582024871043892357c1acc0d9f035901bf891ee48f443ed232f83ef43ff80ffc8cbe0ff50fff2474a32f80e5c075e078783a1d91d643590f33191f0ff2119487ff03ffc1ff60e66076301e300e8cc6904c8f840900b1807ec44238c1f10bb046521ffc0fff246801ff80fbc0ff703fc21d198d2084d18df548a721ac81e601e4e0e9b039003cd80f2a117903cca3ce81dd6079c02c6018a0917e084761e10847058d8d4b18e4e06f946fb2357c1acc06e224562138863dcc8ad42ec0b221653c3466177eace8983e325c827e21e49135c2ebd11e5325c8254013480c50058c240ca27bc13d64897439501f600fb487e003f081ef11eccc6c3642f0fff241f12221182e0e6a03b281e381fd60ffa074731bec1fb4856615d6217616fa410c81ffe487f475d01e181fbc87f203fb11c94743521811dee877a63618211c6524486e564421a651a6cadc7465f81984114e0668066d07524846cd8bc08002d8558790335d19b6bb6f4226032fc198c32e65446a1a981aaef0461ffe485843b301fe91d1e87c243dd31b0d8fac3ffc909e0e6e0743a1d140e788e7a63618211d9635211c1fde075e1a5a23df90f6caf50236187eaa42021d840ea48751458d91b0c63123ada8e4a8b1b728b0b5e4633a3ffc08ec0e4e03aa01df81f2e87ce03e903e980c84073e43d8a3dd98d8607c8458d8168416b486f946fba357c0d6806c106f5837e81c342fd44385044e80b6c060a462782b180878045c3cd90c676405a11d813fe0500072701d500efc07c507cba1f381f4c31f14210929d87ff91ffc1cdc0739073f83a181d0e8745074703a3c0e3446ad711d0b5e63eca297c0a64072a075781f600fb48fba03f001f848fc6ac88434ca34d9197e06610334033685afe08470463211281636352c58d501be5745c15e2642e8b1b1a962c6a88bee06f946af81b1860f8842183730b5e42a891d990bb00bc723b591e41091c091e024801d300f0c0f0f478b01e381e3c46ae058d8d4b10df286fa46fb2357c0d620d660363036f80de006f2038a81b440aa004ae42108100060f80f0658790168414d447ab02a5229bc659c88ee42cf47a6868b31e740cc40ef746a7a36382b22cb390c02050c20bd819410ef4861219733b6f8344a3459197e0662066b81aa40cd40d4f16bf8998108c4861e022904eca3c721fd913bd1e290ebc876103b3471b85af2319d8ee68c17060f0307c0c20061103fd22c6c8e6e93d406c723f6d0d62056611a6035d81b7e07c25e0a228980944275a8ede90c6569aac7cc707c90182274b15010bc2271840b823ac0e5c87310735c71b821911d791d74078607ef21fc80fec308a4327474023a922068111c044903af21d840eca08471a948c76460f83ada8e908f0f478b0aa711b3e86d146af835980e200df661db0b5e4633ad3b5575085ee18450c61d0842b54216bc8c6745bf030780c20076605b781fe98e6a0b1b1ca8163c86c7aa5a08cd4299c8dca2c8823570211c5fd6889a059b8e4b98114f0348bee113a8e350e0f62fa870aa38811c508e3886bc435f2357c0d68071006fbb0eda38d2fa6489d42c6c2d8e352c4c8f8d53c5a42221e0fe207e947b5b1b0c3df4319d0b4246fb42cd019044326a277037ca37dd1abe06b40360837ac1c34070a030522b1817f4043c0627811705874bd41a20c3ff81ffe0ffb0399039980ec40ec6078b81e301f3c0f9f07dd83f981fce0ff603a331a515b1c0ee6458dc6de82e50650834ca34d9197e0661033403368108ec3861ffc46c803f3213d00b191b621ffd1b521ffc13d403f631b4113de09eb03dc31b0c3e045b1c323e46cb42ec0211d83e446685b2ca3281bed054202160877477ec85e5433d058c11e52b2210d328d36465f819840cd00cda0423ad858212152296d0240a11bfea1dd46b5835a8c91c3ce986b246738c2104f40423b29287ff81be51bec8df746af835980d680d5e06fd01b440e14113a060b2cb590842240e1967839bd0e8084f402c630f087ff81ce986b31a468c201da21ffc0f3763481199630843ff886b23cde18cc86a906ada667a342236190d888d5f06b301c401bec9e86237a846a46fba23dc0d6806be110f08d6466b8337d05f42cec635519da18ce8c8e5f792485844f05788563813243004319d1ffc0fff2332a3218190e0e6b03b301ff91d1e8cbe02c8854dc13cf0d9a08640ffe07ff919490a521012465f01c411c4e8ec607cf83f9c0e8c8d5f06b58905c237606c908db88ee87ff03ffc8c8c463e44fd01d501f3e873e42c885af82f1e84f10f630fff075d01f241d0ca19342c88989d09dc5abe1ffc0fff230e839b80e8c8b278c6d393618cf05514f59352c437ca37d91abe0d66036301b1013ce19ff0ea2a14902b34d0fe27e211a21b0c86c446af835980d8c071006fb3548835b0361810b6883708d142c36a830ffe02c8918611d4e35a01d8d16c70853118488b02122208dc11b48b5f0279cb78c3ff81ffe0ece077323b7c1dae0eda03ba01db01dce0ed603a401dc40e3807490737a38dc197c45af456b81508723885d817709178a2f941af10d7c8d5f035a037dd915c99057fa016c712fbac6a80ab406f9437d237dd1abe06b1035a01b181bd6070606ebbc9885879171513ce45d744358221d0d788d5f06fd01c408ba7175a6a7e1da610d60887513686be82d282d7918ce85a206472d511142e086b05f50f540110e85c046bf24c9d3f6c319d11dc86c646c7a1b251abe0d6606b58383c0e2806fe07138279c473e85a502d1032396a888a1729ed0fff024502458737c3ff81ffe45a6077321dd01db68e6f465f015a5dae43ff81ffe458f03a323a3c0e808cbe02b4816506f203b9f46fd21bf91abe0d6604f3836180df20d8f05ada2d697118956c687f0ffe10c2915fc0fcc885702ca1160d0a5210124d61a1c41237649568b0297ea2dde2d6e09dc153d687f0cbe0945115e909dc1537687f16af05adb15d4244416ef11dd085703e303f3dac943ff81ffe0fee03fc21fe40ff40e5b039703aec0ebc0f0e07cb03e5c0fb207da03f703f781d0e877042449154d0a521012438821c491abe0d6606c301ac8214c0b1e2bc343e542b282b580ad00fc743f5313c017760b1e227da13b80a420524027b013e01efc87b66240a1620088314e219ce8cbf034c81aa48a6eadf8029a4493a29688ee863321a640d52452f0c7905ae45af814d02f3c15260b5c92b729df0c6743632363d0d928d5f06b3035ac1b0c06b2037f0389c8a0c0c8e4647855350894081e420b0109011ac8c6645351141d197e0cce068301a640d5244c3431e2b7e011ae0867050f822b83796983c48a5066486739b3789f88233d0894450042120710ce8d43d1d8900886a0946074403d64110411dc86c646c7a357c1acc0d8603591bcc86c7a35980d644fc611de09e7022082c78177605ae47ff1118909ec04f807bf21ed988ca44802240a109014d444c3465f8339c0d000689068d834b81a7e06a602a4a14e4092809564256214780a3444c54314818500c2c059c05f302dad0aaa8ab7055b1354862ba271c26c416b918cc8cd7066f81a640d520d5b080aab7e0143c4493024a025590958c4a0449f028ec0a340d4e45b5a5e780cc0061602a4a1a041a7404d842e222718138e05f0031e21680194e8aba090905ae44ab212b1127c051a05b5a185826628c57434f2271c0cc4068209b105ae4633219d119d68676433001988198c0d3a06a78345c0a92853905b5a12500c2c05c44a9d0c5782121d50846b22668140e0492021206a6937b6a44d1a258e04819ce86744675233ad0a1c101556fc032fc0cc006610331034180cf2068606a790fad0900f85e2b288b16059ba35da21d910f93e0685090227036191b0e86c44e060357c0d620d66035d0369c1b6e0dfa038001c401b3406de070381c540dd0052c45af2319d884a860219f6270dd0be80656028a01701087ca1863b170424220d310e438841814886e8d5f06c31db786d3836dc0e200424220d27c0d0a12044e06c3a1b11381806b106b3036680dbc07150374014b118cec3e6064721450144e04b4026b0e648137e84de461d049a846b21ed93a86982a044f011a90d888d660374014b114361c9007a3a2668140e04920d4d26f6d19ce86744675233ad489a344b065f819800cc20662080aab7e00cfc0d06034c8356c0cf2068103430353c147e8480024090fac09a81933426c217e80c52329e18cc983c021a018f10be4677e0c390a6669da85d804f390f19084243ce447782c78693684f80f81a14242396124f46c321b111abe0d6606af037bc0dd010240928852c9a1f823b92b608d8f46b301bf820501d571f8f43b307e3a215c20508dfa437f237fd1abe0d6606b581af01b0c0d8f06b50221d11dc88f708dc07558467c1508872a0b1e21b3223bc693684f80227014248738439e46af835781bde10a608e58dc71249e86c449288359892b43618870c7c0e10d61d2b46af2357c0d780887614c24f4a1c9a46a8896d0d95161e438021b3223bc113c349b427c0142443a88d5f06c3043dd08d090a6445b0359d4efe86b485214366447782858113c086b21bc874ada4dc2d790aa20d5e435821ac938548d5f0358835980bfc0b4703808383c1bcc06f10304a15400be811a70ac9343f2d311d50427c02c7843a88d5f06c310d74113e11a2116c087a07bf2908c3d642d7918ce8ffe07ff822e813cc42de452b829180a4c052a217090c501fdc0fef03fc21fe40ff40e5b075d81d781e1c0f0f07cb03e5c0fb207da03f703f781d0e890f047721b191b1c8d8f436421b251abe06b106b301ad01ad60dae070781c600dfc06d6071390a7869da85d8081403f1d084a058c18a68f4c40fd4c318618d0323917d432350c1305fe05a3990c87a3a21e813343dfa0f590ffe07ff8245809100736073701ce00e720e7b039f039f81cfe0742074301d100e8a0746474703a3c0e3208ee4363236391b1e86c946af81ac41acc0d6b037c8383c0e3006fe071390bb90ad223f0614d07408633a3ffc773e074042128f4c40e828b1b02d082d5916740c8e42ff190c87ff81c69122c1cba086408d647ff03ffc8566840402028101808e00719471b038ec0e4a072803960396d1cbc0e5f03992399c0e6809a6065f02b5c71aa85d8058dc2c29c5f8e56a15e839592050bba60c91a1dd82c60e2fd7950352c437ca37dd1abe06b4036301af96e9c3ff81ffe422207f703fbc0ff087f903fd03aec0ebc0f0e078783e581f2e07d903ed01fb81fbc0e87591390a3d15ac056807e3a1fa9084af4c6167c194210ee128c440f211401abc9c2a46af81451279c36e826b508f0108c424f07e3b0a1c202434ed42ec427f838821c491abe0d6606ed81ac80dfc19232ca134ed481422f181bf48dfb437f237f91bfe8d5f0358835980d680d6b035e01b301b760ddb07030383c1aec06f606c781c481b740d6a0c918221d2048101621282319d103c883e041d82a6d11dc88fb047b821ac093434445213018700ae806094647232b8583d09343db42eec0b19092611dc843e4477820d8cf2c16b970bc3d3119490100061e40a6a1885a32fc19ae0671068701aa589742c3c8448058e07e3ae17817763d31194901fa98462087a0f59344b12228913484588a6a5ff923704673a32fc0ce20d0e0ea4840553242c49e084a058e1f8f0c6747ff03ffc83cc859502cc016640b340eb7075d01e100f0c07c907d701f600fe207f207f3a3fac0fec0e86465f02b5c134c2193437ca1be91abe06b106af037ac1bf406f420fea10941f8c8b1f83d10b1b20f403f1916bc858c1c2f02eec7a623e9303f4a3dad10f40f5752228231908c4844a0229015e5160e8c3a3a5919230814373285af23ff81ffe416e452d0297c0a60053205bf81d581d5e0efe07c381f141f5e07dc07dd01f790fc007e1040b016e016ec0e7f465f02b5c134c417820e321640836e0b1f0fa941b61a962c6a80df28df646fba357c1acc06b40363035b80d7c042e0443a43e44774f4c590bd05e50bb005e61c0b8319d7f9c352c58d50c85d0df286fa46fb21bf10ab40d5f0358835981ad606c106f581c180e2006c006cd01c540dc406ea20c80182583260c8e42d102c19160e862608b90c67459d03268577c319d0c02417e0647218011674417b02bc23d9908940451423e0f5480f4084c91b0f214b109c413f218ce85a2032a0b06828501871f04505cc54d41084084a07d4458f82a6d1bb68dde46af835981becc8ae18ce8ffe07ff8ffc913f409ff0280014040a040ea603aa03be80efc07c403e503e6c0f9c0f9f43e903e9811cc0642039f2c88c197c0ad7058d82d7980868bef20a521084084a0f8e5a1d2174a09bc2d79825885d802e9104e80f62c13707c7216307a6231f143e4227a817fe0f76521187a99f49a16301f1c902846fd237ed1bfe8d5f0358835ac0df20e0e06b50cad0835c2d79811cc0db193fa2eec0d32869a469b23e39197e066003308d0e90cd0066e0348033683246884f16bf835790d608d6a46af81ac41ad60d7f06dd81b841b9c0ddb06f381be41c1e06c206df81bd81c1c0dff0b3d22d6d16b48c16459b02cfc158e07c86077a26b83a408451207981701175427a904eda1149af4c2d790b9005c91a1e0a9a85af21ec54c5cc05e45fd817010be805c802e48172808700f3f454d2138114de044a02b0215856a028aa66d93404b45af302ec0f528bfb206283e396874992346af235a973500d5f06b582d691bb60e0f0387037fc182c85c042e43854846b2c3910d328d366023032fc0cc20f76433403369f3b425f8099840a707c72c3910d32869a469b30118197e0660033083dd919ce0cfa067781438127404a9496704c185af2d0e93246884f06af21ac11abe06b106e701be40e1c06c2037b038382cf48b5b45ad227b808b80ac7030028cb017560c5e45730585a02a2d0e93246884f06af21ac11ad48d5f0358835ac1b5c0dbb06e701be41c1e0d7606ff8305917be0b5e603001ea5296a0bfb03d8a98b90b8085f402e4017281e7e84e044cd074e94ec224825c360112819ce86744230232fc0cc008a7066b819e5a83425f8656810fa16bc87b144f50117065680600519602eac0b0a857215350f8e42c60f4c47d2631f143e421ec517fe09ea808b07b15a28213e41c3c9b502cf509ee4ad30f7651cb87a9a003b0071807e88468079060a5a1d2b700707c176020508dfa46ffa357c1ad606bc06dd8376c0df20e0f06b502d6d0c1299230443a219812ec081e441f021dc1536943103d4a29980aec04cc027001ec508980494095835a787c721094802285d802c60fa4c63e2b85e03d8a27a8773c3dda0c148e0f43852357c0d6806c606fb82d690b423d31496f0f3f44cd0ffcd1abe0d5e06fd0ffd41f1c84251ffb818290e1486b406fb82d690b42d2e20bb0058c62a519230814343a87033fd685af23ff81ffe3ec3448b81238123c091f024803a580e980efb077f81e140f140f1603c621e381e3c040a02dc82ddc0e72b21f065f02b5c108c0b1b7f930c67437c8383c16b686094327248587032ff30703c36b91b5e8d5f035881be9915c15446a58b1aa037ca1be91bec8df7437e2357c0d620d66035a035ac0d7406da06df01bc00de407060388036581b5e06de06eb8381c0e2a0d6e035f01c280dd405501f91a17607f32bfa4025e221ac833428588334319d7f3a860105ff025e9142e323a18ce8609426522fa8ddc43bb913343f711243a182547540c8f059d02f7c484c3f7807832fe1c0ef094ad026521de90a4226fa18cca44d16bf8fdf41dee9d3a5fa7a339d0bf40cbf5fb537ca03bd227a84df4189013dc18c20b42262b42b2229e8085c15be1a9688878633a2fbc0c023f4844bf091345afe3f5942ff098ad191c8b3b0286019410c38077a4d4d2339d19d48cbf033081aa40d0c2df87c2f0c67430028cb00ca20caf1fa783bdd13ac89ea0c99877a8e9d2143812740ce7465f819f00870261e18cc8c6743bc22ff8191c8c8f059d0fcb13a748ce74675233ad197e066103310335c0d52068606a78b5fc0c788a1f03100b7e018ae8a3f430902819f04441990a180650430e01de96c3cb5ab42250219847fc319d182c860a45ef8fbe17e0e077845ff03239193c0c9a05f503bb913343f0903bd2281c092414ad593fa1a651a6c8cbf0330819e019de528e09c0845020cd0c6742a8825f809983efc11380909817dc8eee463d0e1b1f73c319d17d40c8e42ff043e8633ae1787de28bea0647217f817fc10fa18ce855111380909817dc8eee463d026687dc6897e1be5018010ef4b3e54c5707785f6803bdd144c052c44f501de97d268492193fa17680d32869a577e832fc0cc00ce7033901284254c920964fe8699469b232fc0cc206780677824980868096612dd0c165acf860a87ff03ffc7d248444044703a5c1d4e0eae03ae01d800ec20ec643b281d981cdc8cbe056b8269872388b1b1f55a10940eb2be99773f0b5e58d50fa64205007595e9883ad90b420b5a437ca37dd1abe06b403880e9f50e1405b605c7263686fd21bf91abe0d66037c81c49876ce179db7c3ff81ffe3d5f039b01ce01cf60e7e03a101d100e8a0746474703a3c197c3e7b4210810940e808569058f85b1c781a10286e530fff1f09217607c2a3e757c273d403a9d0fff02b48e3552d8e3c0d04cb014880a4a0a4f04cf013401cee8e7645af2319d1ffe327f42ee01a650d348d36469ba32fc0cc006610331019a019ce068506a301a981a0e0cda06ab033fc5afe2df81ed58d4b16e5286f9437d237d91abe06b106b3036dc1b7c0710071781b001b3406de038a837787c2e073c44d38f8ad0c543e2d073d2f724191c861c1f0422f9c64e005c04270a313808a0dec20a1c093a09cd0b5e4633a1189118c845202250f8740c58861e1a5f2187018740c8e495cbd6f830901861688885f2050701245bde43199140ef5d21ffe0b1f17e2074087ff8f6340e78bdaa058d83ffc7c0e856911f82f4c43a042ce832843ffc2d8e3c0d1efc81d017a62058c1eb5a2658133c04d0073ba39d90800946216bc8c6747ff840a0773e8996029101494149e099e0268039dd1ceca44d16bf8d4b16e5286f9437d237d91abe06b106b3036dc1b7c0deb0388038bc0d800d9a036f01c541bbc3dc1073d2f724191c8b3a030e0194117be0be719380170109c28c4e02280dec1c0442d790b440626032ca17f00b80853609778a9a8287024e837ba8ce7433a233a9197e06600330824980868067e068301aa40cf2068604d38b7e009cab64044538141882b42c5d870cf6487b308fff1ad8816281cf4b27604f50d4a1132c099a02660ee7d1cec8e7746fd21420144c8e1a1ffe074042c48e645133c3bb21cef0fff02b2815a447e0bd3e0e810fff1eb901d010ad20c6647ff82c7c781a3b9f44cb0267809a00e77473b2281c35348ce7467529134197e066116bf81aa40d0c2df81be526abc51fc15087ad23d317ad70c674388038bcefc41be45abc8fc00b18e6461ffe099e0268039dd1cec84921eb081131b0f424e80898e49a1ffc3d2f50c2a8f9047e08ad7021283fec0ec40f1707cf03eec1fecf4c610d60936097d0b5e42e282e3c470684be471721ad036cc1ac470741c411c4e8d5f06b581be40d92163b16af097e37b73d3d446bbc5e82c4b5a6846b2c3910a8c0699469b232fc0cc20cc7066d011c5112e08676b4f0bbb02c6307c87ff0f389148e0a4e0294829582024865e065f01c410e2287124713a3fec0ffc0762078b83e781f760fe607fb0357c0d620d6606b581af01b760ddb0380836fc0dec06b2036e01b247a0c8b0f058f83ff80fcc842505ddbd0087ff0f3fc0fcc842505dd8163060f8e49e324608874b27a176016bc8ffe040f223b92376083e043b8107811de08f7054da1eb9171c05e945d30161513b40574026b01f01137e07b8442309134488af17a16bc8c6747ff0ea6078363c1545878f2b9183c0c1f030801ff91f9e89a61e650f3452c84648e26dc3bfb46af8357811dc8b3b1dfe0b5b9e5b8f2f811dc8b3b05ada1be91bee86b1035a01bd00d7c10f80af30d8e46c7a1ac41acc06f603590e54840f4648d0a980d5e43592357c1acc0de706c7858ec577c3ff8790a07e643f282698794e96c7324516c71a962c6a80df286fa46fba98e01abe06b1035a01b181bd6070606eb8381c0d7c070a0443a58ec103cbc8a043b820f81076060953f688cb00b0c85a20c0115be0477221ac11ee242615ed0ffe1e40a3fdd134ce516753a8b5e5e2ea1494781a16c70c918d4b1635406f9437d237d91abe06b106b301b181bd60d9606ef0cad410fe3c6545d3017010b8c05360577a2bfc54dc4ab50a7c083b054da23b90b0a8aea11ff044c6a033c5b4b63992390ee8f0382d8e352c437ca1be91bec8df7437e2357c0d620d66035a035ac0d8c0db706df01b901bd60d9a036f01b881bbc06be03750221d785a0b5e5cd402079107c083b020f02a6d11dc8536047b823ec10d605c0424d02e983cd8858542d1015d19f242d790a420524040f220f81076041e054da23b90a6c08f704358170109340ba619eba16150ae8d1121ffc0789078ba3c6c0f0089a676b9084678132186021f220ec276416b918cc9b8e6c453c0b16bd0dfa4b6286fe82f0017902e043ff8778c85d81e0222699e0043ff877942df41df801ff81fee07e6458fba9d9dfc881e835e01be4826437d91acc0dde220b16c70c918207926dc053e099d2d9685af2319d779c8c1e060f818400fa20fbf07f501ff01f9e88d6593fae1780d328d3656e3a32fc0cc20452033403368163e08c64225011303a92047144538edad16760b5b42bca437037d4e4710fcab3d55dd3192387ff03afc0ec4876472393b5544d30ef010eb08ebf03b23b5c9dde23edc1f7e3b5c1f4f3bb8460b83fe876b83f3a774e07c603f101f901f9e07e5776124451226a4f99b3d8edbc773c0f6747bd227a81636352c53f6113b9dc83b6d86af235a91abe0d6b0707837fc218c1028723908d652110ec51478c0462446327524114e04e40413811c509588cd7428f23bb85af2319d183c0c1f03e883fa80ff83b775b3d8edbc7708a42376f13b78522281189118c8452022502c9876d6853e059d8b4196b662d6e10ee3d7a103c8d5e43592357c1acc06f906c782c7cb1e411306c5e231a76b88b1f728b0b5e4633a18440f8487ba44f5023b90d8c8d8e46af81ac41b760dbf04dfa14804ebce47120508dff46b5835a832460b1f43bb0ffe07fd81ff80ec40f9e07dd83f981fec0ff703f32d9ec76220b5e47ff0ec500f80bb1b4673a33ad197e06620354819a81a9e0b2616fc023190c5c844a022601848753ab52c43dc21be50df48df646af81ac41acc0d5e0363036dc1b2c0d9a036f037783246081e4477214f816760509054da23fd68888b8e0435849a87ff0ea8812ae895644cd013300928eb22484423c61452095687ff0eadc7586046244632ec21484607ae458fb9a9846b216b918cc8c6747ff01f01759e0b1f1d6a2339d19d68cbf0331033380ce20cee033e01a640d520d4f1a96211615bf02660431721be50df4844c048301208173e330346af81ac40f7084a145b5a19440ca406c60388036680dbc09ea0266026190b820c8e4477212c90a18096a4f493ad142660209c25643ff873521eba1ffc32761a9422658133404cc022601e990f5c87b84284027a96e6416b90cd08cd651e309114197e0cc6033881aa40d5004a145cfa66082d723ff81276093f020c0c78c0f5cadc7023121f01099c0b6b43352d8bc0cc407b84675827a83aaa07a642842dcc87ff02658133e04ac449307a69a9621be51abe0d5e0c91b72987ff01508084a3a7b44cb0267c099c09a607fd81ff80ec40f1707cf03eec1fcc0ff607fb81e990f5c858c05dd8911449ec244d127c8c7b53242946216bc94f03a6705ae47ff0e8a90810048c048d0246c0e94077c078381e200f120f17478d03c6c100e0b661c8e2176012ac8ce74675a19d9197e066206630199819ae067c068701a840d52066a06a78345c5afe058c046b23ff81ffe08c64231211287478b9bc12238115808e28876077b223bc112e07795954244940a1009ea05fb0e8fc3a3814b214360a2602620eef96fc0caa10c5c86121d16a14f10acc0a97453302c6c6354352c457b21be51676419e720c85661ceb87829c9f220180b5c8c665d0ca305c0c180c1a0307018e00c72063a076383fe8723885d802c6326a82d723199737a8bd605eb82f6818ec0c77075f01ff00b6005b10635831b8723885d8057b8163073d6b9fc1ceca66a863be8fd643352198810f40ceb0d568f5a8344a1a291a2c8cbf03300198819ae06a406a3819a81a9e1d4e16bf8b4e8188c30e1030c0c5a9cea0e7650d12868a468b232fc0cc00662066b81a381a5e066a16bf829a83a9208c65870816718a7c2a590acce73e163622781807352c9ce20e73d0acc0a6a0ea4b9cb87eb2cac90b422278601f1d945ab881a290cc0068e0697816702aac19a10cd48cbf0331034381a2c1d1b3b290402737705664d6d0bbb1cd3a3e680fa2058c058d84f501f1e85660eca21a251a2e8cbf066301a640cec237003d42d4b120301be611ac8c665cc9a1658165c0b2f03f803fa808dc063606378e4710b182f8244b50e65815eee6560acc8f820fd085a15f2b0b1b73130a163b1908d642d72c97108000a6a02b308f2160c62a5e0800395c05af2319d27a8395e460f0307c0c20061105b783f6d0acc058c046b28f2148741d94446b812180d128d16468baa1e872a00cbf03310331816b68cd70335019d816761d4e02312255911dc87c24229012701b1c89db43588dbf82c60c0fd917c43191c1e870a46af81ad01abc0df7040f22d6d106c430a1076083e5a0d0551037ca1be91abe06b103630375c0de808ee459d829b8577c43191c1e870a46af81ad00d8c0df72c790ffe07fd81d881f3c0fbb07f303fd81636e4b60d8c86c946af835ac0df20e2705adac9f05ad432fd842c16301776040007ff04f50607e1fb220481fb211ac89564673a33ad197e0662066b819a86a0288d726330fff1c818e3551c74071e03a503a5c0e70891616d001e0113ce390d458781631c84ce429251639071d9d39081ac78ece845d01095c8242559250c2a5a6ac2caa20b5c8fff052d814b814bc0e4f039481d541d5c0f8603eb039f9122c2da007d3a279c177638ef1c6b21631c7642c3c71d805910ed908d642128d4a40a948faa4344a1a291a2c8566065f819800cc40cd7068f81a380cd42d7f136a8231908e28478023d05568bc7876c846b23ffc717c8404042f011c00e328e36072f0399c122c2da0072b22c6c13ce38c042c60e30111740bbb1ab0b8bf8bc78e379914072182d7231991ffe389e4306030680c1c0638031c818e81cd40ec703b283a39122c2da007e72e295161e2df404f38e29c0b223b9e1174042564d5389f445d02798084a058c16fa326a9ac78ee787ff8dc6c0e6c0e6e073d81d080e88071a04f383ffc71160e765a2d8d53c711c848811dd0b1b6a5905911cdf11bd11dd0fff04b502668709884851c3222c3c70d80e6f5c368d4b1635406f9437d237dd1abe06b1035a01b181bae0e07038503059484c38700ea2058ec57b42d790aa205c914dd37906e672d7f445f81178117c0cd75a9a032fc64fed98a70b00fff1c2bae1781cdeb790709d2d7f466d219841a6c0846193fb67b858f83ffc0e80b85070a305c9062f2160454d4bf11ba643ffc08481d0265fab3596e510fff02a88dea1161e37f90b9c8e0cd0842373303a0210941cdeb52c437ca1be91abe06b1036301ae41b2c1d4542920d0fd1676089e4f590fff1c0c8dccc0e80858c0737ae0a808d4889e26170c6647ff81490687e84f817e202cec0e789d3a4ac8a339d0ca20cbf035486f6d0c7885f26f95352c4d0006f98707a1c291abe06b406fbb2b7834ca34d9197e06610673819e019de04a9449d025996e74c9fc46e0867443300249808680679040f212e5106e083a05030161515348aea67d10fff0523014980a50048a0244039bd11dc86c646c72363d0d928d5f0358835981ad606cc06dd8376c1c0c0e0f06df838380d6406dc037f0389c0b180c164305249cc32e2074045ef8909832dc8e7751960108464e037ca039e226f909ac881e441b81071a1ec1248140e37bc193f812b169fa8ce7467521440197e0661035481a185bf028fe0d328d36465f8198419ce0678034283558095284b656fc025fc51fc11286a68881e59380114508a4041c090909be87ff8ddd95f88327f43a021a65164c0cbf0334019e06f3684211b92b73387ff8de510a50048a1bae039bd328a1cf21ffe37335bc7839bd2ac855961ffe08c64225011300e78b52c437ca1be91bee8d5f035881ad01b6e0d9a036f0381c0e140c1645ef89098124c0434025cac9c0140cd1121ffe373e13b0892081cf4a584039e227a81636374c5bae055906e6695650737a23190894352c437d297d50d620b3a0285018700e2a33e80ca10fff02930122809100e6f4477223190d8c844a06af81b301b760e06070783059484ccf9a1ffe0740535ba96a5091008ee43632363d0d928d5f06b3035ac1c1e06fe68810fff02108dcdd164c0b2703a021094737c3ffc6e4a3733135b874099acb729837ca37d91bee8d5f06b301ad01bf40dde038532f29a96237d91acc0dde25e10fff0245012201cde88ee421281b191b1eb2f70e8104f808d5091602190d6710888088e04478112008920ea703ae01d806b4489e6058d821186c7807515b5422eec64fe85da03aca1a650d348d36469ba32fc0cc0066103310331c0cd0066e067381a14199e067003390341c1a1e0690066d0355819fe2d7f16fc0269c6d7c858a1b10018a81d3cb1aa04cd0d7101d6c88d6463321000124c0434053b812a56da03534444b011c56da204a14288010e4147e8484450735f6850f09ce845d8105514cc36c842bc2d405166c050611ed08d646332128508b08510021c8241c147e90484507112c846b2319918ceadc75b0c8c6a81d3cb64204cd0752408e289060453828fd0ea48a060507027a84efe863c46af81944824cd9ac6a520eb65b3d81000607e07595b440da2d19ce86744675a9088197e0660033101d4919dc06990354819e40cd40d4f04f50231908243619074f226693cec12b1133436191d3d049104930209c1d3c88c6428408f18488a0752474fa27a8144c236609bd05ae451f028ec5afeb2e6466ba3369197e0661067381a981a6c04ac44aba316d170e960e6c400e9e58d5026686c84366056bfa335d197e0926067384ac86332319d124c043402562339d0ce88cea465f819800cc206a9033c81a185bf036404503028380c788651064721c411abe06cc06dd838181c1e0c1652130c9c027042ce80c3815e6147e8c664990a6abc25ccd7d46c0e044c1b0f03a796c40328516f4013506c5e08c6451b012504d7c16b918cc8668466b232fc198c0699035481aa05bf01b8e1330218b90c788c3e2293058c1b0c87598d4d21248140e0ce74d26067485af2d53c61da87104388a1c491abe06b106b30383c0dec06fe060b218290be805c0453d82ea9681cc9fd0d328d36469ba32fc0cc20662033401a0019b40cff16bf81350089808c6462b0125026d4168031e4d78964fe8699469b232fc0cc206680340033685b0a8c561af401131a9a42359114e08bb0238a1410092826da089835c71ae62d7744844d70e08bc31aa1ae1a339d0ce88cbf03300335c0cc80cde1a80a219c0a0835a7447b22998166c15e208c0ad7f466ba32fc19ced70e0cd486620675b5c3994f32b485af274e837ba0e9e474fad53c61da871043892357c1acc0e0f037f030590c1485f4274706f946af8deb82c50115864ec327f1a9428f191b3c26683534849205039321824a0415993b0d5a40a7030e4152d0749531b8d5e8b4a4319d16b6909e16b52da01abca2c3c6b2c89e602c6355f846b2d64511bc074844f3978f9ac78279dabb423596aa234410b5f0279c2ee6178f4b78a11b011b60f3e43d821084214c9a9a46af2339d1abe0cbf037c8335c86b413c4bc7cd5d413ce355e6a850ed66a8508ba04f30d57d084ad58e14ce0a974344a3459197e0662066b819a9870c1a251a2c8cbf03310335c0cd493e66a84b5605770b3eb99548f3e83e33542876b2d5441e7c899a1a2083e3d6aac2da00f8d05910bb985af849ec84212de333eb5aa510a6837ca37dd1abe06b40385346686af2c8c1a9f4319d16b68b5a45a3103383b4a2669a9c49909a9b42eec4bb8899a4d5906b246b5235981ad6071206ffb452876da2eed3564d4215b40bb860d328d36465f819840cd00cda16bf8460847b8af685adac3b516766b0a653cca660b5cb516127ca19a10cd48cd6465f81988198c06a9067581aa05bf009575330244940c5c8b9f660705ae466ba336d197e0cc6067381a981aae09575330244ad5bf00b9f0898862e99f58b681a77c23590868047142830249825cc23595afe047144538460846b21248140e1a9a4a56a339d0ce8a44d065f8198008e28cee033c821a8eadcb4845a1c221e1ffc0fff07f703fbc0ff087f9072d81cb81d76075e078703e580fb207ee0743ad2d10a500489048781dc111dc86c646c7a1b2568b60d5f06b3035ac1e8e8d9f06ed8383c0d6406fe0713813d0182c860a4939865c40f5889971a5a81e6569700fc74c91b33e8270a26fd092204d64254a12704ed415081776058c6885191f65ad345d44778d2b5695e04f40ee12d8e04f387999a4301dc15b1c07995a440cfac689c85421a4f2472d218404f803db22eec3aac637a0c14b4410212349a8c8a07b69a46a142409f03494458782eed2b5c319d3e06924f46c3232b81abe0def0b4907b65a44a2c3c177664521776750e084c33ef214d08ba1a300d1910a84346c03cca163068de991f46af21ac91ad4b2a506af835981ad607ea470781c481bfe05661a290100166a4cfac6882040059d104a817708cfac6882058c05dda5d786fd01c41a2943f1d680c884f19f7992382108211da274cf147e3ccfc1106ccdd20d8c8d8f4364a357c1acc0d6b070781bf81c4e0c165971860a827c830d83194d0187e3c2d79175c15060d528d56465f8198419ce0d361872237082702d0ec270c109537dcca948124389c939c14840a48903613d4276a15f615ea13d4135a18ceb4064280014041df407c407cba3e6c0fa406420793a2c9866b2081e429f015391bbc8d6603848182908700bef02d7220f808780877041d8107865a287a946af813301b7c0706030028cb00b9809db07bb227781274050e04c3a19f119f48cbf03300339c0d340b6b424b0c9fc2554b68018ceb3f0429f0163866b2054e46eda37791abe0d6606f5837bc0e0c07090812046e00c148877119601619195c1692103cb37546af2c8c19f1490999f44b7b8110e886b66e90d9a036f0c9c0270c1140270414b109c281f2103c86b04359235a9654a06b106b3035ac1aec071206ffaee2827e213544edc319d0c88064503b083fbd218c89160707a1c291c2c8d5f035a035ac0d8c0df706bf276c85af2319d1ffe04a805e78cea916f605ee05ef01d8416dc0fef43a2a4319122c042c0707a1c255cca8d5f06b3026b80d8c06d10f9d0257d083ccdd61ffe338b19c221d500efc0f97447301cf9122c042c02a882c7c66b2081e429f015390ddc8dde46efa1ac41acc0d6b035c835ec0e120da60443a305910de841e04bb095f87ff81e181fbc8e86448b010b065c2864e1ffe333d03af03c3c1d0e842c19bc214a0121e08ee43632cc886c7ccd4913de058e66c723270c150551047721b191b1e86c946af835981ad606b8035e0383c0dfc0e270443a30590c14b2e310df136e19ac823b932da164f46ef235980e120c164cc3860a86af235a91abe0d6b06ed8383c1bfecbca575091c717078ae74253811c10443a182911dc88fb0296213243af604b046cfa36991abe0d6b06fd0377c0b1c65ba16bc8fff199621238123c074c039ca24580858095f46cfa1b451abe0d660363035ec1bec9db21ffe331c473722458085832e1058f8c3b50e20b2f70e250d5f06b30367c1c1e06fe660b0d9f0961330e4244014a011dc86c646c7a357c1acc0d9f070781ac80dfc0c165967b2d699832cb3d1abc86b246af835980df20d8f660932e165fb32d6182d0b262c7905ae463321a640d520b6b4613063c858f82d6d16b485a21915a42951abe0d6606ed8383c0dfc0c164cb7060a846b2217c086004310390a391d0e488e464503814396e8c28f85afea3c70c5d0b5e495e0c67837ca37d91bee8d5f06b301ad01bf40dde0385030594ebc182a16bc84b04258a9ea40b9417021bb60b260a9d042a103d0c6742a881bc00de4071002a8032390bfc15921ffe074058782c971591089eb04f781a651a6c8e7a439e232fc0cc20668066d2d85859302d6d1676419a0b420b1f16b532b057c10f2f82d72319964dc860c060d018380c70c9aa500c3c9a0f008eea5403077686af21ac91ad48d5f06b3035ac1c1eb61a0df28df746af81ad00e14bf42652eb29061dd30ee459d02c6c16b4b27b651332761644314d97cfa383d0e148d5f035a01c401bee0c67459d03239168c89ae0d008681465f8198019ae06695ba505ae42ed017705b5c2ce9918c1c411abe0e06070782b1d243c1a651a6c8cbf0330819a019b493e616bc85ca0935325c43d221e6913349d02630e8c5a435321aa1197e0cc6066b833585a9e07b944f7827a80f389d4e0f830fff02a88c8bc0e8285a118b721484646c073a57e12c9011c1e870a46af81ad00d8c06f0037901c401c5e0df70477215404f42b23f42ff0196515f415926020be7e18ce8e0f43852357c0d68071006fb832390b3c16b209508f024fda0bff02e0212d09eec2d186474357c707cc7d0609604005a051b8e483306c6038809e844774266935bc3ff81ffe07f844d30e8787ff03ffc1f3e89a60e7d0ffe07ff81e31134c1ce61ffc0fff038d2269873342d7918ce8ffe0298014c40a640eaf03e283ead1f7407de45bb02c6c0b420b5a437ca1bf11abe0d6b036301bc81bd60e1a038801ba80ac88b064583a17f8189e84e80274823b9489c323a1fb68b1b27a90d5f06af191f87ff01d50630e3e7e47fec786217688ef047721b190d928d5f06b581be41c4ec3b60a10137a08aa23c608c5079244f50791820c8106808c48a3b16bfa4c484abc3199177605d9164423a6d0d32869a469b2b71d197e06600330819a019f60684034281a241a3606a60339033e80d2006a5066d033bc1aac2d7f16fc0231949f231a4420c81154105c0b1b18c48a5f81d6c854845330c6a80af486120316231190ca40ca620910de7437a2357c0d620710037d30ed846b23ff81ffe0a6a0ea48113008241065458d856ed120c0482045382cd80940318916742a6341d6c896a02ab21521156e04b2186281310133628fe0b4223b316b505ae46332c5b90c180c1a031c816c862fc85d85b7d0c5a43532353d0d508cbf03310331819ae0d0e068b0335849f2040015d62159814d4c06618ce8fff1878227fc0a040e4e03e5023980e7c967a46e72373d0dd28d5f035881ad01abc06c606fd036bc0e1431510793a2eec62a493dd17ea0c1f125bca01479fc647c94e4ae758a7410482ac4bd41878c16b914d41193453b0c4f9197e0cd7034c81aa416d6adf8127ca3359198c06a8625f08d642d7219a00d4c1d491223811c519b48cdb4330833181a6c0d5705b5ab7e0433e44ae624e866a466b21988198c0d1603542fed8ea702319104e311c029e08eb51a2e8cc6033b08dc00942255a0b5cb11111d6a34591a2e866206630353c0cec266045cf895682d722e780ba0266044ab28ec46a7c16b90cd00ce7034481a980a94a370187ea19b119b6866006630343c1aae998a0b5cad7f0ea702319104e095642e8014f10942868846630ce685352ff896c5ae0f857b810c9875c16842d64319d16364c0e5f80301718462176061642ce844b530e082d722ed817742dae5afe9fbe11ac8bbb02ec8b2210d32869a469b2b71d197e06600330819a00d0806a60352833681aac2d7f16fc0231908981d490238a229c618a2ef5058db0c086332283d0c680c960623062c87ff81ce91cf4873c53f60126011dc86c6494c2357c0d6c0d9f042d2251c4af423591ffe0bbb164421a650d348d3656e3abbf4197e06600330822980832082e033401a4019b4047156bf823bc118c8479177a81d050acc0b1b089db0959845309085ad22cfc20cc856046afaedd858d82d6d4bee8b3b6117040061111473323f06f955cd8df687ff8b3a160f8c1320b5c8c66466b81a440d522d7f02b6018f11134c0aa18cc85660f4f88ff43b28868943452345914d40cbf03300198819ae06a90347034bc0cd42d7f16fc023193a92062e444d010484ca815663d480689468b2345d11ae0486065f81988198c287a066b819c41a3e066a033b025593a9c046251b801285120e0482029ca5aa83a0a2c6c4ae6b018437ca37dd1abe06b4036301af811dc886b041b0887846b216b90acc1e9f0eca28f2847909ea40344a345d11ae0cbf06630a1e80ce206a9033b025594cc0a37005cf84a184632b5f919ac8615066302dad0d500c3e4cc105ae433401a240d4c288d446321529147c0b9e4bbd053c0a950b1b4ae905a117e9217605ff684a817e28bfb05f84a26b45af2319d0df286fa46af81ac41b4e0dfa0388036bc5fa885c50304a2ffc0bfc04b406472285c9eecbf657e7c3ffc47782fec0e7505ae434ca1a691a6c8cbf0330019840d1206a60687835584cc4152a16364f4e5fc48cbf066b81a445afe056c044d023195b442b7a0d12054a42d72552d0c2a0b6b45cf02269446c1aa431e41a655b8e8cbf020c81a242a542d794f5617025f8a23a006fd2fc6834ca1a69197e0660067381a241a1e1a1c029e23ad838812739136870a87ff82eec39d43ffc500a39da11ac8c6647ff815440b2c0b2e0597811b80c6c0c6f03a12bd250ab405a117a78bd481e5eaf8244b50be545f3e8e0f43852357c0d680d5e036301bc00de4071006fb81540475640de16bc8c67460b2182917d405f402ff02fe8191ca3a10b81227817c0a21e81eaca4450d56a133012760ce7465f833b80cf804b217b522fbc098284c24517820b82314a0143d143ffc12d42f66043d03d59488a04cc17b522fbc5ed68cbf03330333819dc067c043b012c809848986449d028bc08b0118a19ce8dc216bc860942e288e80e99c16b91ffc0699434d27a91197e0660067381a241a360d3f068788eb50a788a8605af8174017cc09564413055895ce8bd2d235444ea0bb00bbb0797aae745750af060c1507e842b30bc9c59d0896a05350bce50bb00bbb164423cbd0d32aba8465f82f7c1a3615560b5c8ffe0f4f876510d148d164330019880d1c06a00335015590aaa841205f3223190b840a3e0c5d05ae429d0bc403d3e1d9451f001a251a2c8f2f465f81988573a0d1f034c819a821388abb42af214d0105c0b6b423122e6894d4176017762c884797a1a69573a0660030521a4017de2aee18ceae0f42d088ecc0bfc191f42d621ac90c9c6f820d328d36465f819840cd00cda16bfad3a8ea9ac8897328bb2108422edc1770a2138323eab9d035821ac91ad4860a4358835981ad60d760389037fc24e61971087d0836040f210b94810357a1c1eb7d609dc2ed90797aebd846b227bc47fe8f6e07b501d401c8e058c16442b71d0d328d364453832fc0cc20668066d23c9846b2b8385d662eb842770baf513de23ff47b701d401c8eb8be11ac8e9a03cd038fc5c621e465d162dd7074d01e685d641e4612d4b97e1e3eade20443ab7c010d60438030524a3017de0790446b213d00bb2058c164421a650d348d36465f819800cc206680339033e819b40cef16bf812c8108e046257478752408e288a704832dca820b01060473c8a1b098911c715ce8b83c5baa088743052b97c10cc043805f783d1d0e9c07a4039081e8509e8058c1644215980d32869a469b232fc0cc00661033401a4019b42d7f04238b21d08c4853a022a815810f3c8b3f11b9226b85af2319d0bdc0f3647b7a27bd5d4410045c902e23474d23aed0ea089ef08e38b83c110e875a427a016305910886602b30b2610d328a8e02a2032fc22440d1b5a5d05ae463322f5c0bd80bda05ed81e691edc89ef08e38b83c110e8fd6427a0163010cc043802b3010005a04854416e4a424855f427a80f24ac8842c601a651a6c8cbf0330819a019b42d7f04238118946e6b602108e04f402ec8b2210b180699469b232fc0cc2067806778b8585028757217be0c164707a357c1abc10240ccc2cd788d52d4e846b231990b2c0b2f07ef81fc01e5e8f6a44f78aea1238e2c8845ef8221d0d328866065f8346c0ab08545155f079456c7076c89520c668797ab63876f42fbc305416b918cc85b4031c2dbe8707a429c86dc2d7918ce86bc46bf2357c1ad6b76a0cfc8cfe465f819840cd00cda5ba50b5e4633a1af11afc91c706af835ac1e3e8dfa03880385895f438fd0e4291c708e08436c443cb5fc4634265c2194910612df0926021a096b880c8289829641280262419e4082012e20d328d36465f819840cd00cda16bf846286af83578c91c16b918cc8ffe07ff82da8182e060c060d018380c72063a0733839a80eca078e03e901f801fd60ffa07fda1fe51d1c8cbe048b0269815ae2d9316d00fce8334a1980693c2c7c5b2821dd09b70b6590df28df646af835981abc4cde16b4908416b715643247054216c683b9d5b1c0bbb0f390856251b08ba027a2d6e8c8fa1ac91ad48d6606b581c49203c23595afe08c642312225c114e11c64c40235a11340adf4693a19800cd21d49046b22268118c8adf424307610693427d8573a24030c8f996785dd81e715a9e07b944f78ae745750860a42000211c5ab8191f040f24704238e0887421e0436d67941ac91ad48d6606b581c481bfe2d540939ad028633a75b517d40caf191d0b1b4bef08475a972b9d0305217f8934c11305a828669466b21980198c0681035401365146e18b211ac88c64ea481218147c047151e3a95f846b26484118c889708e32c883b290b5e4633a2de816f605ee05b70ae795d44ae745750860a45ef82fbc0870055942b022cd8167e05ac437ca47146fb42c6c4bee86f9437d237dd1abe06b1035a01b181bae06f4070381c2811dc8c16459d823dc484c15be15ed06bc435f2357c0d6806c606fb823b916767e3a16bc8c6743082a96954b875e87ff03ffc59302cf2439803fd90ff80fee43a221e91197c0ad704d3010d0596628060f350ffe07ff8b3a11ff68e8e47ed23d39134c0566166babac87ff03ffc59a8856502b30395c1fb607ea43d0a1d050fd889a6065f0b35c08682cb31402ac9985dd8b2650868b0de11acacc245dd8b22122f22c99434ca34d9590e8cbf03308b28c0cd00cda0433810d008240f3e50110ffe07ff8b2c90e4c0f9647cf21f441cf68f3e456b832f8134c043416598a014793412a1643c2359594484a808bc8b21d59461d944344a3459197e0662066b819a83a920412501104340f4508d646332b2654bae8b2e0597811b818de23e00fd1117950dd08d642d721114088c0ebe076381d6908c285660334219a9197e0662034c834583666911a0b5d05ae47ff03ffc586e07a0077701c881e8c0f47479f81e991e9e0e9e03d2895ec1e9c0f3e03d201e881cec87a1465f0159814d42c3e14130b18d13d609ef1240a3ced176e05d9022602dad3a241056573a2c53054ba7a7c47fa068a4330019900d1c0d2f020aa15651134044c059b0b1082ce416b90bb00bb702ec8305916d68bdf034ca32fc198e0d1b020aa15651134044c059b082f11e768b1b0647897d45adc23590b5c882715ff07651176e05d9502105ae46332a93d17ae0bdf02f9017c4579a849107ff03ffc58368e6a03b281e380fc00ffb43fca3a391fb48cbe056b81598575885d815d4227bc125c1ee61ffc0fff15f08b01d0e4c0ea7077d83e1c1f2c8f9a07cf21f441cf68ad7065f024b80f6089ef15d42901913ac3ffc14d4092e15f30aff83b2885d915f901d0940a4235918cc868a468b219800cc4068e03350752450f485960597855687ff017600bb22814472d01d700f0a0faf03f723f9947c80cbe575109ef11ffa3da8469885d950290ffe07ff815940acc0e5707ed81fa91d6c0fd703a0a3c181f5607ec465f0af4113de092e0f692ba845e38901913543ff81ffe2a8515d0215940acc0aa7072b83f6c0fd48eb607eb81d051e0c0fab03f6232f8576c2ba842ec02f1c480c217844d509eb04f783ded0f68a82611dd21130114e041555ca902b82d7231990c180c1a4df90c164707a1c251abe0d6606af01b44323e465214d428265729217844f30e0f4384a357c1acc0d5e06fd01b44323e468e250e331e11ac85ae46332ae1056bc85960597815591a36868e465f819800d32068a05b5a1764eca416b918cc8ffe07ff8305c0c180c1a0307039a80eca078e03f003fe81ff687f9474729bf1197c0ad702ec030591c1e870946af835981abc0dfa03688647c234689ef03dca281c089804d8420aa1a090cc419960b5c8c6655aa232fc0d3206a905b5a18f10bb20c3e3b3d08d642d723199198e066803448346c1a5c04154eca215210894089a0226017600bb20a6f02ce02dad0aac869a469b219800cc20672067d01ab819b40d1a06ab011c5153e863c424302adc0ab80ab60328814480cb40ca74231218780c40045211ff8128043440ffe1577aab753c922b16158d22b5c1d8c078c03ef2af387ff839b80e720e7f56250ffe07ff81c6915ae399a1ffe2af3456b81cf81d0c07450747839dd1cf484a205130276946768dbe46dfa1b811abe06b106b301ad80d7006ca06cf837380d600d8e06fd81c440dcc085a554708ee87ff03ffc0ffc0f9f55930fff039701d781e1e07da0743a1eb11efc84a20513027691b7c8dbf46af81ac41b3e06b00c8f84b087ff0ab49148e1012465f01c450f5c87c04358812881b7e276a1ffc0fff155f01ff81ccc0ec603c603e7c0fbc0fe707fb81d190f5c87c042510289813b4a33b46dfa4410c8fc30591c1e87084384a1c291abe06b106b301ad01abc06c606df01b901bd60dfa038801ae41b2c06d10374837dc4c5c2193154b8aa6455382aa202192a9585af2319d0c220f5e43e1228984ebc2d79091c091e12bd0b5e42992a96822482c6c2c2c23b9103caa8e47bfa3d6d094c0a2613b50c6742a8832390b3c050c047fa14b110dc991f24b308d642d7231991ffc0fff04fd827f80e4c0ea7077d83e1c1f2c8f9a07cf21f400fa20e7b47c7a2b5c197c056605350a96d0bb005d9060b22dad1c1e8709434ca357c1acc0cbf06af037e80da20cc70c8f810552346844c04f787b0854ba7a7c0d1486600332019e41a8e041544b5a22680898051e464708d642d723199529c2a3e44fd827f80f9807d007c7a12e10acc0678508e232fc176e05d9480905ae46332a56c544c8bda05ed831d81fac85661514219e10cf28cf6467ba32fc0cc0066206630335c0cd20698068f276a825c214684b7423590b5c8c6645350a6a454348596059781fd04ff4855845dba8c3863323ff81ffe29e414f32305c1cd4076503c701f480fc00feb07fd031a81ff687f9474723f69197c0ad702b30a7e053e686684334a3359197e06600663033b80cf206a80eada28dd4afc1218147c0a3b14afa45294024235908c488c6444d011300f7289ef105e232fc19ae047144538a5b43e0c16b92232a74611ac8699469b232fc0cc20cc7033c0346c1a5c0cda067783468082a84714eada2268090c29b3050720ba94dda32fc0cd00678034481a980a948a9742b30a719146c758e08c4a98d0815a19b119b6866006630343c1aae053c42be2660846b2335c19dc068c109b011c5090c282742b30a635153e06694330019e40d1c0d2f0eadaa6382ac423590b5c85b202ec89fe852cc8cbf066b833b80d1806a90238a121853108566054f8a6350cd286600332019e40d1c0d2f020aa756d0ab0889a0507059c846321189089808a711ffa97e8633276513d3e068a533021980187c0679031e22838eadc3ff81ffe056502b30395c1fb607ea43e401fa41d6c0fd703a0a3c181f5607ec47bda32f8163627ec04772363d23828d660359191f82d721a240d4c054a45cf084e90a3c316e0b5c8c66430603068316416b918cc850614a8812e50970899705ed82599520c33ba0cf2866003349d49846b216b918cc8491147a211b011b4050604870a414527a8bda07eb2159814d41d4954680aae82d7231991ffc0fff140a2183018340ffb43fca3a391fb4a8f5465f02b5c0acc0cbf137e233b80cf805d805350209c125c1d4943dca19a50cd48cd644f7819800cc40cc6066f019e40d1c0d160354023d9155c8548431622cd8156e055c028c0147812de8b1b04b322d6d130e8df6424e035980da2257a197ea3d60b5c85b102d90176451ea8cbf0354829a83a92866a466b21988198c0d160354099842a5419a0ea4ca28c11ac8c665473a27ec13fc08270497841190d328cbf0334019e143dc16b918cca8cf45ed031d818d60fd642b30a361197e0d1b069702ab9155e8a670b3908d6466b811c514d40827024302ab9118ca4090d1d08d642d72319951828596059781fd00fd0a7fa42b302edc155e8b6b49440d1b846b216b918cca81443060306818360c6a07ed2159851508cbf066b811c514d408270243023190cd2866003470349c1a5e0559456f859c833401a980c588a3e041388c682d7216c40b64288a07c781fa050f405d905350209c0a948b9e1446a32fc19ae06a90815a9981090c06a844632331866b419a00d4c129a118d08d646332159850f289fb04ff017643b28868a468b2209c0cc00662033c819a846da25be50ea235a11ac85d913fd076510d128d164413832fc0cc40cd703352808863323ff80f328720079d03a6c1e6c0f37479381e6047d00f2e479783c7d1e4c0e9a03cd01e70197c0566021a029a8509485d9029c87a7c3b28a3f808a3a1a25197e06a91330230f80c7886484a8305ae46332319d502828261413a2f7c0be405f111fc22dad0bb00699469b23059197e06610707a1c21198e0d5606af81ac4082a863c436301c400e2a044c0328832390f2288ee42cf01430f5fc9fe141242258476a75260b5ca81805b5a2edc3d3e1d944f5421a29184c06600347034bd05d41a653ac48cbf050720bc846b216b9104e092f05b5a1a651a6c8cbf0330819a019b41d49046321218238c2eec13349d7611ac8c664336019e40d1c096e4535027f80ab2859608e307e842b3212382d729fb9176e0b6b434ca7589197e0a3603340226846347a91059c91405af442cd18ce86f9437d237d91bee86fc46af81ac41acc06b406b5835781b6e0dbe06fd01c400d720d9606cd01b781c0e0715036881c280dd427cc450b014b1144e0c8e42cf14f693e5222dc956c2d794f7a05c053e2097d409aa9f0a0b3c050c487f0c6746472921d195e062613af0b5e42a8816d8189c27a902762276909aa852012faa16784f4c913a08cea2579323e09b7043708ff82d082fe8e99c2d790ba805d60c15050912faa126808a0061c09c30c6745ad22d6d0b44428a08900449020481d654eea05ae458f89e250b980a7b062702dad0b0a85f106f5a12e51abe0a06050389dfc3a8c96104cc08751430f09de50a40277f46af81b381b7c90f616bc86cc06dd81379137e8b97093509d74370235981aee10fa0b5c897e12c1225980a2c0506050709ac043042dae110e8b1f209708d64238a1218118c8414044d02ab90aac85f20b39066a4331033ace9cc2c7ccb74150811ac85ae5381a15684e80880e040781114088c08de046f83af81d8e04614334219a919ac8cbf0331033180d320ceb068b01aa012ae9d5505b5a2e7d35ac201811ac85ae538509c750918091b03be03c1c100e0b6602562339d0ce88ceb433b232fc0cc0066206630335c1a1c067903350345c4e3e04715223814f0152c854a4553815504b7421a80a0c25ae11ac85ae463329c3c086809260256219d10cc0067904b7225ad17ae09fb4d5908d642d72319913fc0bdb4d5905ae46332183018340926025624550675c16b918cca6fb4306030681fb485660f4f8c5a936609bbc4de4867646630345c4de68566259907824d9f05ae44aba2469368423590b5c8a5b0297029781f0c07d607d5215290acc0689434523459197e066003310335c1a3e068e033509b5408e2886a04870155908f4231a11ac8486023121208120e157a49ec0f8f07eb01fa12d4c23590b5c880e040781114088c0ebe03ad211850acc06684335232fc0cc4069906758345812ae9d55054b217405b5c1005356414e054b4998118b686a9465b032fd327c17c4124e1d554936096e82d7298144c4626090200029a80848043404930152909588ce7433a233ad197e066003310335c0cf80d0e034601aa41ab606640347034bc1a740d4703350353c082aa6891333299910b223b7a11ac85ae463328ec0112c044c133d21658165e063602ac217c416d6861805cf0c5a846b216b918cc8a9f132f011c50a78848602e802e6c173c046242410241c120c09870990a28dc141c0ca70c7905ae532982a7c4cbc053c45cf031992548316e11ac85ae4633229d84c3c0b6b42f8817110ab0847a0325059c87ff03ffc0f0a0faf4bfb05ae4673835180d4c1a9a0eaa8255d16d685d005cf8152918b48a670c3105912f1f0fff076f83b3c1db407720737a1d240edca5f750ea86f982c8874985af23ff8089207610763215e90b8085c624e707b14b3d227a87bb41d300efc078602d09d1f87ff03ffc1fce978f1d0d0d174663019d930341218121c11c60b5c8424021a024980a9484ac453b0339d0ce88b6b465f819800be2068c033201a381a7405c4454f8105515b615620d328cbf067381090e9cc109127b415440d7006bc06c301be4110e91bd10df0fe643a125ce076f4488811dc991523690b5a42d125e38633a1be50df48df7437e2357c0d6206b406b581b180e200e07038501ba811dc8c8e5243a14248974319d16b48b5b459d095b084242dad0c2a18ba1ffc0fff07a3a39d94a801e9a11ac85ae47ff03ffc4afe25a903d003bb80e440f47473b21e991e9e07a1448b02698197c0566096621a251a2c8d17465f81988198c0cd703388347c0d32066a033b08dc04a809d4e11e42121808c488c644530241c0904082704ab212850ba005ce0ac10ffe07ff8266849ec0e57075b03c181f560fdb03f481f200fd48fd703a0a1fb1122c09a6065f095ad4aeca56a0633a96100f6885090285092dd0d8c86c946af835ac1c0c0e0f07138921d191c8cae473f253718cd0b9f16d70434049304c84256495ed133424f611f807ea87ff03ffc1e8e8e76456b87a683b72920927bc4ab416b48b5b42d10319d16760b3a125ba6b04647410c92b448e54e9d41890e914235918cc8ffe07ff894fc0f400eee07a3a39d90f4c8f4f03d0a15984a80a3c84eca27a7c47fa08d7024301a291a2c8d17433001988198c068e0697819a80cec08c645350209c0824089a0256215650a3c059c4325062e9260876984cd094d549ec0c665241a920813d407b44c99a18d1231c94c84a62a4f61f5724f61e0d0fff1278894b449ec1d061ffc24f2127b03f6c0fd207c803f521fb10f54a48212228913449ee076e527c82c6c4a308416128ca91fc21f4940021f416b914d404340493012b119ce86744675a19d9197e06600331033181a1c066406a78345c082aa3ad444b011300a78a47c45cf1160835d235d91abe06b1035e01be41b1c413211aca44746e905912e2705661215148a841b1d7a86e7052c87ff24ed87ff025f849cea4d743af23b190ecc0eb65232093043a4c3ffc1d0e87415232039bd49040e7a4513022d80a5886e846b3035b80d882223441b085b87ff021dc496a15f10b3d014b109920a261241a159848c82486525c09300498e24820f810c675243a31ec191e24c10a448f7e82c897388633a1c29239686b402cc016641fbc8df70b5912241c0d07e903e408ee9259892c1241c159848c824ae4513092002964319d490c90a646af21ac91ace8d5f06b301ad00d980dbb06e7038181c1e071206dd059e80a5884c9028a0922d18f6063e064781358491a860945ef82f9c484c14ad024d026f922ac3ff829121f0218ce8ffe124381ff8800c4319242c92083b542d790aa2436a1ef6a4223a7524520ed31a001b9d0d76435881ac0c9142359488a244d0238a1218118c8a6a021a02498113404ac4673a19d12b628cbf033001a300d1c0d2f06a382a7c0b38061842f8855882b3232682d726a6932668ce74675a56c50cb40cbf0331018580d320d4f05b5a30f862dc1ed11ebe8566291307a151e5079e8304a174860b414302964335d19b48cbf03308339c1a6c8dc2090c045408c506684335232fc0cc406990675a37085f388e0c60b4253827641070106e13b20acc1d944344a34591a2e8cbf03310331819ae06990335019d83a9c237003e1228987af4345d124c0cc6033b04ac85af2319d0aa2446237ba8c664673a33ad197e0662034c81aa41a9e1d38031e2188096043ff81ffe1012465f01c490e8c8ee646b301ac8853410a040f413d813ee04f8027d152c8330066986af86b686ff92738c8fa407089d41a645b5c35791abe0e0f0863191e84f5827bc7afc319947f0235c465b01924317416b918cc85f102f907651468e4b221ffc23ca0f810ffe07ff88fac0e8c8ace0e830ffe056b82b3c3f643ff81ffe073a456b8f3787ff03ffc1fcc8ad70e850ffe07ff810943b288689468b2345d197e06620663019981a3e06990350819a80cec237011b6010e80abc8abf429c8bf782b3234c91b9847182b3237e89350cd7866b2760d198c065a031001aa062dc3ff81ffe0746439d28ecd135c49a862dc29a80868044c049701185082a92d20cd306f951d30df783310ceb844d010d0124c4ac608480a6a0a950a7f103d0b5e4305218250b8a89c21abe06b406fd01c400e144a66257e1c4a1abe06f944d70551040f235791abe06b806e708d7c437c109437ba8ce74675a32fc0cc40cd703351d4e8258a12c1093240860e20871246af835981b3e06b2233b052c46af8dce82c88ee685af217180b8a194242f02322460108d64212827983b288689468b232fc0cc40cd7033507524238c277cea4c1be5234237da0b5c9a1c02662361851d88c6829d01579105e082e04aba28ec231414b10dbc86b11b9f1d934e9c1e188256212585b5c14202964419c6c341090a44c16b918cc8ffe0eca21a250d148d16465f819800cc406a903500353c0c788be642e1156e91a48767914d47f9e18cc86343bd70689465f81a640d521aac16d70d8643622357c1acc0dfa0384844e83044319d094404b046cfa1b451abe0d6606db836f80e2006e80275232390a58850a09ab0b5e4633a1950175418021acc761a2448383e124c1d94494304ac830c062e87ff03fec1e2e0f9e07cf83eec1fcc0fe707fb81fe143ac07ec518821508456e22b34290018a1187c89c50cf416b916bc8ffe02a10159845d0128d10f3089c41dcc85c042e608739170c1ea416d705ae47ff0899d0918227907fd83e781f3e0fbb07f303f9c1fec0ff703fc28a510aca056a0567886150fd8a2b71159a14800c500b5e4633a154445328d5f06af01ae80d8c0da706db836f80dc80dfa0388023b90b808ba602ea012b90da086d1436921ac41acc06b406cb036bc1c0e07150362840580968043e4220020ec097805f6115da13b1144e04d548528323911fe89ba0ca10ffe03e0213c03bde88922024865e03882357d14cc18a016bc8ffe114ca357c1abc06c606fd023b90b8085cc02ea012b90da286d246b301ad00dd006c502962142408f8111603dc23b9909e47d5e16bc8d9f0380812b90ba817a21ffc128d0773287580fd885ae45af23ff844e2219e42e0215980b9805d402572367d0da28d5f06b301b181af608ee4443a21ac0f4c9ea404978b6b913a226a90ea8e0f87ef22b5d0f6489c91fde8ad74403113a50f0218d8633a1544193c2fba0d680df7058d8b5a889d2879843ac8636434285421103a159443320b5e47ff07e2c3fc88acf056b83fec1e2e0f9e07cf83eec1fcc0ff607fb817010b980ba605d381750095c8d9f436821b491abe06b1035a035780d7406c606d3837ac0e200daf070381b142024220f080b012d00f5c88ee447781100087c883b1111088bd140c0a1603d32265c25cc3ff80aa204bc03d3217d8132e04b9428c8281c0f709fae077321644234c16b90cf0867a467b233dd197e06610331033180d320d3b034c0347816d68a6a02e2215650c2a0c260b390866080b012d01ffc08ee421a01e99142c12f2440a21f13fc90ffe10f8887e51fee8cbe08632383d0e128d5f06b3035780da2761e16bc8ffe10eb087980b80913a02e603f990e7437fd43c00d6b06b5040910c6c3ff81fce9f8b465f037e92564864e16bca1e002e021750095c90181b3f0dff46b5835a880b437e90dfc8d5f06b301be40e24101220a521d346af8357881242d791b3e04ae42ea046a82e042d791ffc055110c687e2c0b80913a05d302e9c0ba80ffb078b83e781f3e0fbb07fb01fb1095c928d02b30367d0da086d147732357c0d620d66027a035780d8c0deb03880381c1af608ee48090221d237008fb043587d5c0f4c85f60fd707b884cb898790c8086650cf4309831742d791ffc05c0489d017843f3437e91bfe8d5f06b58367c1ad4761e18ce859802cc85ac87ff03fdd179e1f961bf48dfb46af81ac41b3e0d7602572107821f43ff815ae056a0fcd08d646332335c0d520d5b0238a18f1187c05a002fc213b85af2319d0aa2049104ad87fdd0bdc0bdf1057a1814179e113a48e3818101bf48dfb46ffa221d1abe06b106b58219812ec0438035c036180d980dce06eb0379c0df20e06070781b941ad4081e4adf024dd10de967a05f721058087808770284876cc11ce08ef047b811f818f40c8f064d014b10a2a8a1b02710838042122134107a8fc7832d0ca7833c01a9809728a3718b706990535a0b3907c084c1161e0b5b37732100107d216b918cc8566108e0848c4224860c060d03b9d3d3e04f418b508d6463321658165e0ede4557a84503474235918cc89fb04ff03cf91dac84b8433ca19800d14765241f68af6458d83d1d0ee087ac44cb813d041a6767a0b5c8c6642f602f6c0f488f5a44cb82619220c25ba0fb28faa487121598167e836641f220f50fd5056641ef20f51cb720f4475da2c6c829483b909e80770487122cfc15ee832e0b5c8ada057b22c6c15ee0f4743b821eb1132e1ea40ecf22dad41728534417b05ae448d0246c1dde877644cb849ac4b7416b914b6052e052f02a3d210c157a0b5c8c6645cf82e68187c0987431e2553067d423590a380a3a028c813d00ed284b9433c232fc199c0cd7066f822bc090811c6197e0d1b0697016702acc19c40cf806a402500261d0bf4311a0b5c8b6b4fc6a1854cf7c3ff81ff60f1707cf03e7c1f760fe607f383fd80ff0a014101781f991ffc2025101981fb10acc0b5e4633a3ff80aa20628103ba357c1b9c07010703017a117d685f642e602e9818f40c9e024c014b10f7084f2103d823b925180d8e46c7a75e90d620d66041d836fc0dca06dc0f1c851587ff07d5c1dcc8591386f0b5e47ff035780d8c0dbe0372037e80b8085cc05d302e9c40988440103201ee109e42035077328030ef543ff80aa2049802fb220791c0e8705441d821dc0d6206b404772361c1b9e0d970284877a80a588ee6427a077bd144e04ec4f469e8882d723ff80aa2128d0773213d0406a849802fb2381d0e0886b106b307a7c3d4808ee46bd01bb01bd40b6b4443a29b80a687ac21ffc1f570f710acf021e048900aa280a216bc855102b5017840b808dfa46af81af01c0c2005110f0b5e47ff02c3c403607e642b5017840b808dfa4959105287ff0163040080ee64906a7ff80880803a0aa21012465d81c4117d68d5f1c0d08ee4f832361d0d8886b106b3036581b3406e83ec709760bed06c646c7a357c1acc0d8603591de982a881260113e05f642352381d0d62361e3e528d5f06af01b181b4e0db706df01b900de006f206f5837e80e2010120fc587f84ff241880108e1d93152f0ffe07f7844e83fc42d791ffc1f88424c02079107c043c041d87e641ff60f1707cf03e7c1f760fe607fb03fdc0f4c87ec4477217010a1205cc02f082e980fcc85660fdd22c3c0b181f0647732361d241a844e059d81ac408800d9611ff0ffe0fdb03b9909e87eba241a9dea4227011001b0e86b106cb02cec47fc16b918ce85510f4f87a9016d685340f3627aa10b440612064722c6c08a00b3b032821c591acc06ec06f5029b857b42d7918ce913a456b82f780c8a06094385243080d680df7058d8b5b82d727a985b5c3ff80fe4113a1fcf0b5e47ff015443e74113a02e023fec1e2e0f9e07cf83eec1fcc0fe707fb01ee10b9805e102e902e98174e04d502a801f9909e41f5e42c6077a51dcc8d874362248350d620d6606cb036680dd00440047727ced1676089e029008ff847723ff83e960ee64fab81fb1159e7b020b5c8c6642b307a7c3d480b6b430b018b90cb40cb6031e27a8c354c483508801dea46c3a1b110d620d6606cd01ba03e768520040f224dd234a08770e4505158f7b052c85af2319d1ffc0bde0322019141fee8ad70304a1c211c2c86b106b5836681afc0887486d893787ff01ae00d780d86036501b301b5c0dce06eb0379c0df20701070781c503e2c8ff747f7a32f815ae431a1ffc1de507fd83c5c1f3c0f9f07dd83f981fce0ff603fc278e13e0407e64f7ba2c3c1ffc058c0edb8ee68227046a85af215a80bc2088742e0211f80dfc8d66038904048163e2d6e0a847bd6142c24de16bc8ffe0314017a10b9805d205d302e9c3dc884f20278013d00f7087c0477321138116c233a1ffc1ed1077324835159e05910235211a511ee047c0227024dd2bc2883b04bda1ac93af48d660263117e87ff0154411740a6e0f5f215940acc07ec421e020790d6086b24358835981bcc06f102a8016842b241870328416b93d3e1ea405b5a14d03d600887456787975093005090f35879243d3814b21ffc08f70435811f80f4c9ea8430902c6c57b418b9196c7a86251e06153d430699465f81a24eca43199232255be1a9e8662068b1d948633a221d3cba9e860f43a289c3d1a08ff44dd826dc0ca004ec4647236fd0d621c460b5205a60852a16191acc37ba136e23fe3cf677be18ce8877028a020790d648d66038904294191c88ff44dd86508633a1b950dcc86b106b301c441bdc1e6c45a7019600b4c05854647223fd15d619421636161a1076081e435821ac90d620d6606bb01b081b6c06d5021f2117112ce0a2609950937450b025ed3c96883b040f21ac11ace86b1035a035d80d840dbf06dd010f908b884d5026309d68f21814b120248b4f02d501c450d6206f60b0d04c6025a21b510daa86b106b3036fc0dca06dc0ef7a135427642d791ffc08ee46c72363d0d9086c94358835980d680d6b06df81b940dec0718035901b700dfc06d6071381701202405e102e902e98174e07e64ef4877a81dcc84f40f0b881e831012c88633a3ff82518083b021e012d00fd885660efb0221d3bfe9e024290077bd144e04ec4647213700ca085a902d305868633a14b10a1477e218ce84d5049ba13b012f69def050b832390b4419660aa2086f424c012e809aa052c427603ff80a2a87c043288764ceca41644af0c3ff8161e058c0de60ee68633a2efc179e113a46fda1bf91bfe86b106b3035ac1b7e06e5037b01be01c1c0d8f036a81c481ad410120b3d0772811dc859802cc83f7915ae16b211ce1dc5450b071b0ec64131825a47674110e856502b402b5c1fdc07f907cb01fb81f8e9db64587816300ee0889e08d51db203b8224dd089c445a09e8081e4633a20ec10ee09374284814b124a21da7432b1d928633a32390a2a8c8f0ecf2187809d889b7059f08ff89641d94847d820790a589d954633a32bc204808770c0104400c13084729151d4218cd083e041d82c390b0c8571022808ff8435897b841f0baf8707a7614384c22784674408825741b448ca4357cebac32fc956431990cd08cd6465f833180d3206a903541d3b820f02079087c86b043588d768ea4901586b301b4409608b5e46af037e8103c84a50b810508024c014b11b9c86e846af835981abc06d10c8f84b1851d84b9834ca34d9197e0661033c033bc086804b9425c2265c4b3420fc40f41094163c1dc213340927095906994ea4232fc33441ed909e2750e11ac84250ea4811c5114e6482121c466e3484890e044b88c682352227847746edc3db41a251a2c8cbf033101a640d520d4f0e9c063c84cd02498256416b9196c0c5b431721888898c2d790aa206f00379037e80aa00564453f05c08853013e0110e922206bda23b91acc044e0362046a829626d40e24c747427e423b92a222d6a09f054b220ce373a0acc14f23980058c03b8213d81efc9d0f443581100a9641a65197e331e12744b5e16bc9cca0e6d87388214c1cf546af8369c39828daf4358835e80e1008874304215a017de0bfe02fe01fa90f5885c04266024e80b821ce312af0b5e435e036b81c1e0887425f218210ad0049105f782ff80bf807ea43d621701099805c1025624520a77c35790d648d5f06b3036b81c1e06d5393d0b5e4e6c273506af4429816bc9cd308332357cdaac227839968d5f06d3873051b5e86b106c390fb86c310fb86fd21bf91bfe8d5f06b3035ac1b5c06d506b5070344bdc311c394e8d5f0366036b81c1e070e0e56a1bf91acc0d8f036a8436c12f684be425a22ff80c1085e2126d0b5e48968182118bc85fc030d05c083630369c1bf4112d086d872751acc06d80384871d44bdc2d791b360e1e062f218680b8085fc030421c210d6208ee46d7824d8ccbc7109389488ef04358285838d4721a0db006e804bda712c29642d790b180770444f07030332e897b4e39a42991abc86b24e2aa357c1acc0b8f070781b540c108bfe0969046a46c321b111abe0d6606d381ba0096884c60a5905f402c601dc13228889e02b40703038aa10a60235236191b0e86c446af81ac41acc06ba06d3836680dd01b0821990d5e43592357c1acc06cc06e701b54126c052c425e2145025a47118ddcc1bf81c3c112d0c63106706c30548cdf846f00de74319d0b1807704e11070dc20cc8d5f0366024d838048bea37830c67443582858113c1c2a0853011a91b0c8d8746af81ac40e200d9638470c6746af21ac91abe0d66036501c4831c223fe16bc8c6742db017040be81c06443582858113c1c0c04bda703d1abe0d860365011a911fe90a6459f1bc486af0369c3356207a1b5c8daf46af81ac41abc0d8737bd0b5e4df7a2e3c20ce0c6746c3036b81b9c0e0f0dfda285cde0c14b1097c897a4df824299088406b24304a3598131c06d50969132808d3106646af836181b9c0e0f03042305917de056803f526f580c008e0e435883638477435980e24323a214c11aa0998093a12af0a0704cd012483534843426431bce4673a32fc29de0f7e427b02898116c6f2611dc9b3e1b1f13f108d30494053504158633a14b108d28a170853232390d648d660e251ac2191d0ce7433a232fc0cc006990354834e8da7c16303b84145064746aac0ee084890d8aa15940ad00ad603f523f1d36301a9a07a3a6a7d0d12868a468b232fc0cc00662066b8347c0d3206a9069d0353c36f804400dc606e65149c6cbe370a8a1706332319d11dc86c946b58389c191c8651031e232d80c2818ba11dc8d8f4364a35981ad606fe07139b4f8dc1a419c6d7412f9092204ac426601eb120ce0dce367908d64477821ac142c047142d726cbc36c01b5d45f78180834760b6b4d0e014e40f588bfe06332319d0870098f02b0225ed0b400dae431e2357c191e41261bfe8d6b06b51b378dada6d5c707c6cfc369e06084dab2357cda8c2d790d980dae025f22e3c49b43578d9bc3598374416b916bc8c664633a2f7c0be80bea02e0232390b98065105b5a18f1092a0534061785c48389235980d646cde12f684c602962548809ec3dfa0928081e4256221dcd1ac2a5d152c8534029c8b6b8523814a420248606038821c450e248e2646af81ac41acc06b40a91036b81b7e06dc036b03df912f684d5025a21314116c13aa0cec8cc6068b9a9f8d83223bc36128529080921c410e248d5f06b301ac8214c11bb236f0b1e32290877049b11438d672548c0aa2106646af81ae00d780dae06e30383c110e906a46b301ac80db806e0037f01354358608ee46c721b210d9286b1035a035ac1c1c06d607138207910ee041e021e021bd096807ea4d6fa40a035b23f1e16bc8c67490e8305927ba0bea25750b5e4633a17480b8086004a9104f750ca80caf07bf214904eb441991abe0e0f0835235980d6406dc037001bf809aa1abf4809223b91c4e8d6b0d930b5e430521825205005c507e3a17010ba80ba6040f210f0107607ea4a9103df909ec13b20be405110c7904cc24230c3e0c7908ba0d3186a61112e090e0463219a10cd48cbf033101a6419d66a720aca0ad60a450fc782d726a00d2bc2668092412b233281a1a0d2383d1d34841a7602d722d7935000b6b42e6023b90d8c8d8f4364a357c1acc0d6b070781bf81c4e05c04809017d0304c12540958851e028d018580c5c8d4e433001a04089826da0b5c9a7205b5a4c6cd1dc68700f589a3307e3a23b90d8c8d8f4364a357c1acc0d6b070781bf81c4e1028347905ae44778243c33280f47443586868342e9a340d210691c34760b6b424a0113009588956451d81468127c08c64334219a5197e0660033f01a0409a826be19ce8ceb465f81988089865460d328d36465f819840cd00cda328f101232e30b5e42e0812540b8084ac45fd813303d6467f8cc8c6891197e0cd7080aa113032b0848602b3023190fd4866a45ff819880f588ceb34390ce70344868700f588bff03f5215980a722a5a0998049e12af0565056b065607e3c68392024871043892357c1acc06bc035906488443c68103322088746bf235ac1c2c06094305240a033e83f1e33fc19fb03052383d1abe0d5e32450dff46b5835a8c91440a01f8e99f40304a1c251acc0d6e32490b5e45ef817140b8085cc33d905c446a72198069d465610acc07ea443d01eb109980494335319910ce101829182c8bdf042319de850399ce8ceb2676832dc058c1f8f0dde46b3035ec332c221e329a19cd0443a219810d60f47450382668092412e60d788d7b46af835980e200dde0939865b80fd48fc742b3195885af240a01f8e84250ccb0221d0d788d7a46af81ac41abc0da706cd036bc333c060942e282079126c199407a3a28580978887709690566259504ac42d72339d0ce88cbf033001a641a740b6b430b014d02e242d790c0205d202e022e3c332e6656082c207a142c12fa10d60f47450382668092465121bf48d5f035e0221d10d60f474503826680924084632890b5e46eda1bb91bbc8ddf46af81ac41acc0d6b035d01c401b340d7b06d3065c424e608874435810f9083c095f42e509378633a4c4417fc323a22022d7a1bf48dff46af835ac1bb60d6a2c9f0bce04fb064780c148c16440f2107809608d9f43692357c0d680dfa03880387c89bc113014d40a974344a3459197e0662066b819a8202a8486118d0678433ca32fc0cc00cd7033484055090c044c118d04ac4673a19d119d68cbf03300198819ae067e0340819a8202a844c0243026bd08c088a709a90c66450382668092404ac4673a19d1197e0660033f01aa40d0204d4031e2185026c420d82174213c40f420d840f42298090c118a109c207a1abc86b246b52357c1acc0d6b038701c481bfe4952245e48aa31bc88fa023f023f831c019060443a554835e42d790c148609432ca17140c4a170218ce855102108215810ae0426085321e651f8e8d5e435821ac91ad48d5f0358835981ad606ca0366036b81b9c07010703035d81bb40de6037b01be00e3006d5037881c481bfe05500c09814b1306e0b3e191d0e0f4aaa90c28c5ca357c1abc0def085304a340f3298d04384a38591acc0d6b0362035f887ec6308249e98c4023521b111acc0d7b037404090110e9251047d852c847b848bc443c149009ec089e08a92219810d6081e421c021dc94242d7918ce86bc06c301b280d980dae06e7037581bce070107030383c0e2818810443a4a3410cc086b047b823ec0870079947a3a11a9119e8a0704cd012480a4204f608dc246ec250886b04359235a912fc06b106b3035ac26420db6036a837fc09548967024e0132917fc0bfb064721701262285c605f38650846b2319918ce855102108215810ae0426085321e651f8e95be035821ac91ad486b106b3035ac1aec0dda06f301bd80df00718036a81bc40e240dff02a8060a83026052c4c1b8286c191c8c8f0a7b03d1d140e099a0249012b119ce86744675233ad197e066003308198819ae067e068301a640d52068103430353c202a863c432d028fd0900183c026a026bd09b0844a03090af682d721880139e8c57449f114985af2319d0aa20c7a0657814500c148609425a01714126c0bee443584bc86332319d140c050c050b032391e8e865104cd0124809588ce7433a232fc0cc006a9033c81a040c78861402f9026d9082412e611ac8c6642908149009ec09f70232011941efc8bbb0bf6823fd10cc086b07a3a281c1334049202562339d0ce89321465f8198012fc050e049d0335c1a0c06a9033c84a11202a84b94241017c8139e86200c790b5e4633a2cd8087017db059f032392b8a97de0968810f90b0c8bfe031284cd4305417f80cb28aff0ac90c67459f85f5518f4064e0b8a05a482d722d7918ce8c8e4328832b80c14860942e282f7c168e05c043f5210f90b9805660a91225f82934179e02a4a5eb1197e0ce703400346c0aaa8559455b81048092809564256214780a3409af44db2271c0c28061609aa0b6b82d7231990d3206a905b5a18f109280616065b014140b88864c469da19846ad416b90d12868a468b2345d197e06600331033180d3206a9069d0353c0cec133116d717890b9c21d801f3607f10b5f17018633a17602ee6847604ff814000ea807ce047305af82ef68856042b85378793c4a8d095017750296237392cee1ba209ec09f728e50c674ba8a16600b340eba03f90239c18fc0b5b4b5f01be50df48df646fba5abd1abe06b106b301ad00a4809f706af0369c1bf406b906d78375c0de8070c06ef01af80e1410a60b2888878633a5d0c2d7c16f14853235790d648d5f06b301be41c1e0b5a45ada4318aabc2238111e07610b4a226b82c6297390467a215c17761d662c0a319e2dd6171344470223c08900474047501d8408120752427b011a11b0c86c446af835980d740dbe038801ba01bec070905ad22d6d2e340c6744eba14b10caa0c9f191d0c67432c02898191c843e432702b1c304c319d2d7c16f60b80a27fc0a000f76427b014b11b9c86e846af835981abc06c40853011a508b2207a2de290a646af21ac91abe0d66037c8383c16b48b5b486315538633a16600f7c8b5b427b16af8946854dcb77411f8b4cc5a6109ec09f726ed05ae427105b3d14b6052e052f03ab80f880fae07db85af82d808421042b842991f4e8d5e46af81be41c1e0b5a45ada40f0167e0b3607d521598213840962cf616940b5f03dac1ede07b10b60242991abc86b246af835980df20b5a4aa98b5b8946854dc999c319d09f016af05ad216642d5a967a46e721ba11abe0d6606af01b10214c089f08d506f94af30df68633a5a612a6c050905ad22d6d08fc059e0b4ca42991abc86b246af835981b9c0e0f0389014b1218c0658191d117c237b1473085315b086472327c2964319d111c088f0224011d011d4076103a8a13e008d08d8646c3a1b111abe06b106b301c400dbc0df605ad22d6d2b368c67464f8326c4dfc26b8b39c319d13fe05000a590d5f06b3035780d88578618ce86280b22a16600b340646075d01fc811ce0c7e05ada1be50df48df646fba357c0d620d66035a035781b4e0dfa035c836bc1bae06f4038601b101bbc06be038504298110e96460b27240a02676153a0aa2081e4adf021bd10ee0aef425a04f7461dc1490af0c58e91d2e0efa2c690d5e43592357c1acc06f906c782d6d167623ba2c2416310b1a21f381e4e8856254715370a9184a34aef42238111e047403b08102408e40e9b427d0215822e2046a46c32361d0d8886c546af81ac41acc06b4035d037e80e200dc7037401b482274121d0939814b1096084c8087d0c674254056b02be015fd44470223c08e8075943b08215c256c08cf46c321b111abe0d660388037d80e1210a116b515df4633a27fc0a00072503e701f481f1c952c0a3b850800a5892241b9d0c6742a10578113fe050003aa054b00a588dce43742357c1acc0d5e036204298237011a62bb415230833256bd1abe052421ef0b5e4633a2238089207610adda2ce82b8a8d5f0388032390b440b5a437d237dd0d6206b406eb81bd00e18070a2b810b5e46eb0379c1c1e0e170adf055e02bd42d790aa2110314dd0b5e42a882d6d0df486b106eb81bd00af2857845cb0a6e8aba8c66891108ee8477248890a4254b208e408e60a9b02d6916b688fe02cf0566918ce90a646af21ac91abe0d66070781c48218c05a2191d0fff0a9b81d142b0085a2059d9591861702c5814ce55b618ce8b5b437ca1be91bee8d5f035881ad01bf40710035c836580e2a070a0647222782aee23fe16b486f946fb2357c1acc0d5e036202278aa6c4f7c61dc154429ec21ba19ce8ceb465f819880d520d4f031e2196831744de8aa5c23e80b4410a546b301b101bbc06fe28470429103d0c6746af21ac91ad48d5f06b3035ac0df20e0f06ff82d6916b690280852a32b83054357c1abc429a0b4442961abe0d7b46af035980d8813f1119f06600d550c664a9f84a3c0c5c865a031e21aa51aac8cbf0330834980d244c8a0d4c93261a9d0ffe07ff854e03a3418800be018f20b2210b3437ca37d91bee8d5f06b301ad01abc06c4035f0429887ec3ff81ffe147242108119808ca152107cf81d1928e6429a0acc524616bc8c6747ff8154428ee1512460f0184016de0e8f4853235791abe0dd606f393d7841b1510885386f98a3da42991abc86b04359235a91abe06b106b3035ac1b5c06f90707835d81b3c0db606c781c481bfe10c60a7d03c9c477453e00f6223ba29d20f9711dd0b5e45f5019410c128c1642e3017482e0416b90d320d3e05b5a18880a724d3218ce8b5a45ada2cfc29ba85d8030523059195c064e064722eec7c74535829b48f9b11dd14d8477d08ee847721c94a6ac1f10477416b916bc8c674477227e80a0407d207c7240f00f908566021c021f8087c897e0a5aa527009948bfb03008170112f605c1079fa2668092404ac4673a32fc1a3e069908218b6b85af21829182c8bfb05ef8170127ba0f3f450382668092404ac4673a19d1197e06600677019e412cc12da1334049202f9012b10c9891a60ce90b5e42ea094f82d723ff80a680a8705b5a1a690cc00690035110908a44a32d80c28062e46a7a19881a2c0a6a152f05ae463324b350c400622031e21aa51aac8cbf033081a241a6c0a97429a0b6b87ff81cf81d0e874526170fff042b810a40e7c43ca26341aca0b5c8c6747ff03ffc26ec89fa028101c941df407c407cba3e6c0f9c0f9f43e903e9818fe0642039f23c9d0f628f7642c8850ed0bb00bbb02ed017701f1c8b6b434d2198019f41443421c021dc107c07a942a7213301274050e04c3a377917de0d660384860a840f235791abe0ddb037c82d6916b69338285513f44a10050b5255a0b5b4911a357c1bb613384908102886ed81be415368aee16b712ad05ad220791abc8d6a46af835ac1b0c0ddb06ff8233d205005820a9d05ae4a018221d0870043c043b821980f9087a94266024e80a1c049402552339d0ce88cbf0330033b80cf80699033c8261d098085f9025922dad140e05f1097306bc46bda1af91abe0d66035a037e80d880dde06fb840a016b6854e499c01080467c3e3927ac88c727e1045a103d083b095682d6915fc05510911a357c0d7006bc06d7037581bce0e0f070b8221d27b293dd10df05c802e30c1685af217d0182c8b8f12f50551061d829b82bd410e027a485a1021e12ae85af21f210acc13b546af81af01b0c06f907078221d119e8b5b443302b9c166c13a2040f21ac10d620d7606ed01bd81c36043e496881615189e8bfb05d3060a86af037ac1c34138d0443a2198103c887709d121ea5166c093a05ada37d91acc12d7436201128467c2fec2e0421dc0f5284cc049d0143809280a6a0212012a919ce8674433b232fc0cc00cc6033e01a381a2e098742ab22adc2a4c2d791af686be46bf235980d680d6b0362037dc1c2c08cf45ada2b9c103c883e02c2a313d174c0baa0c150c2e053384aa8113615c21ffc137247fba41a086343ff826d407fe098607f88363243c51abe0ddb220b0b5e4633a3ffc267c8c1f030802dbc0b74064003fd23a3d269685940879823b91b1c8d8f4358835980dec06b2099d8585863321a691a6c8660033081ab81aac12b80c79093e0ba308ee4363236391abe06b1037c81c041c1e0e0e02f5018292518103c0c010fff099984c30743c20f840f437d921c8153a15dc2a7a1bbc102825e1060942e285ea8994130d830a0c57863321858092a05c44256217c00a3c063c43100c57822d10f286b58e16865f819800d220d2702b6056e8673a19d1197e06600677019e486bc1bf91acc41aa11ac8494096ba109010ce09564238a4a1c673c2d790c148c1645fd912f897fa164411dc8c67436321b251abe0d6b037c8389c16b48b5b42d102ce864741e651efc87b64977217601776128a07e3a23b90d8c8d8f46af835981bb606b202a7214f840f423b90d8c8d8f46af835980d780d8606ed81ac80dfc0887458f0233d10cc044a040f24a30107c07ac449d04b5c1f8e90280a9d049405350109012ac92af082b06600cc90b5e490a04aac2a0c124825944b2014d40424152f0422029d0a96863321a251a2c8cbf033101aa41a9e063c432d0c5b86b306fe83052305917d405f40647217f02e04287c653c17e05b5c165020508dfa48312357c37cc10550958925a0cc90b5a491206f9866b847185d5860a86932349d197e0660035483538948419688dac319d13fe050007d303c9d09f4052c46e724714374428f862dc44e8939c1b191b1e8d5f06b30367c0d6406fe089d119d8895a32d8184e18ba09f4483610ee43ca0b223c3a0b2205921f8f0cbf0d330cbf19af067646630d1787a3a1eb11efc8a0704cd012480a1c093a02552339d0ce88cbf0330019f00cf20987484a04b985af2319d182c860a45fd017f8898449ac4b5c497033a44418260432fc35342d7918ce913a060b2182917f405c045f381728191c84b143882357c6cfc198033cc4528340c198033a444e80960919d230106e80a590d5f236f112d060b244dc3054319d0cb0169216bc8c6748770488811dc922f0443a48a8231008fb08c2a11a5236e883e043b81b111abe0d660372037ac0e0c07100374016190a588656064721455189c05c0430002f9c304c35ed244a8d66022d01b10234c221d237088f706af2460423541af11abe0d5e103d06c646af8361808d2883b21e30b5e4633a30590c148c9e0647228690bf805f40b810b5e45d3854184ed04d6849d895786ffa20791ad635aa239611f308d884805240a8d5f06c302c9c234c1b180e20101202c891b487ff03fbc0ff091c10477246dd1abe11c708d1a221d0da488f7035a01b1446742d791ffc11bb0809047781fde07f848dc235791ad48d5f06b58367c1bfe113a0258a12c1182c860a42e5017582e04475011dc91d146bda1af91acc06b40362037dc0b2246f60d8c8d5f035e0221d107605910878845012376404a1c1e917146af835788dc41af11af68d5f06b3037e80da2468e1b1e919a46b301bf889d411a911f42d6e0e248d660359020ec40f41af01b0c4586196c18f208d286c446b3114286fd21bf91abe0d66035e036181b1e458a1bfe8d6b06b5102485d385ea833006ac822c8251c276444e8204612c21abe0d6606af01b4409608947103d0896118d06c646c7a357c1acc0d9f0359040882584457c108e152a0b5c86a946ab232fc0cc2069c069b02dad0be21712110e843c0879223dc103c88ce46af2357c6c34251828ac12642e041c48202414b2110e86c446b30d7b87ff045d509a209a61e6f0ffe07ff81d1909a41cea0e128d66036202339111c04320707a1c251c2c8d5f06b3035ac0d8c06c406bf023b921f0233a196c316e0b5c8c664344a3459197e0662034c81aa41a9e112b46351135862d219886a7c221d0d788d7a46af81ac40d8c0d96047f88ee83300d4e830b0b6b865f8ce782aca2a3d0d1c86600d1504b409790d7b06fb104c84772412d11ee0df64891846a883386f985af22efc178e170216bc911518cf0cb6062da18b90c420c2616d70c8e45f385c08657852c88840b5e82fd063c82d723199224a063c43060306862d41968187e316e1acc1b120b5c8d1f4348232fc0cc00689034d02a3d0bb20bb716d70c9a02e40bee8884881e888781701175405fc062fa326864742d7918ce85c805f38317d0ca8323a1076233a0bc405de0b81108f0cf1083e0a9d06b10d6105c905c70c16854f215390b920bab0b810887447b820791076233e11ee438e11ee221e1b0c046a4234a2278107608ee440f2363d1acc1aca1bf486fe46af835980d780d8606c78221d08d488f711dd0d661bbd047e0af10dfa437f2357c1acc06f9085285ac835886f4843588ee8304a18290b8a2fba12cc25ae205c1031081d0415920ca108a0846842ed134c10c9217b052c428a043e84cb8986846b23e680fe011c616bc8c6742f702f78304c385920d08d6b023f035f8443c42dc0b222d6a11ac8ffe07cf03f98238c235921640471439310b1859d8b5b872d016440b440b5b4852a35980d6410a60849a42111c1e8d5f0d8d0426103d0c6746c781c48819c167864742d6d182c860a4327032b864741a250d148cbf03300347c0d1c0abb42aaa2fbc834c1644847419803484196029642fdc2b0432fc33e4421c5adc23591df6078508e308d647c383ebc238c41f08424347d197e1a2618ce85a204772167808fc0c8e4443a4068388436391b1e86c94358835981ad60e0e03590389c16bc8c6742d1032390c9c0c164304a1748202c18021b1e23ba17be18261c1e8d5f036308ee846b23a9c0eb811c61bf486fe46af835980d780d8606c78221d0864104b44470223c467c23591ffe0e7b03a1047186fd21bf91abe0d66035e0363c110e8b5b423f08ee83880c8e82b0215482b0c16b90f9807d016d70b5e42e6014e40b80856042e282fbc304c16440b422d6a11ac859503e484718633a16b10ac885fe064721678477423590fa20fea08e308d644fd01f28238c23591f1e07e808e30b5e45e302ef82e0415982a4c10f040f43578083c207a16bc89470252020790b808d6a46b58dff86af86bc86e72357c1abc0877103d08d647cb01fb8238c319d1ffc100807f781fe10ff40f9707ef032dc1974323a18ce8ffe032e032ec197c07fe07cf83f9c1fee323a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17558 21653 == neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17558 21653 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), ⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 57] (by decide)), ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 0 4 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 0 0 (by decide)), (m.bitC 43 0 1 (by decide))⟩, ⟨(m.bitC 43 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 49 0 2 (by decide))⟩⟩, ⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 0 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩, ⟨(m.bitC 42 1 1 (by decide)), ⟨(m.bitC 42 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 2 (by decide)), (m.bitC 53 1 3 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 2 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 65, 77, 96, 121, 131, 132, 143, 155, 158, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107

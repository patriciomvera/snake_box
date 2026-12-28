import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120453641))) (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 51132727140421) (.fork (leaf 51132727140365) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676))) (.fork (leaf 121509793849541) (.fork (leaf 121509793800333) (leaf 130306960629901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327135043605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 123710025212121) (.fork (leaf 141302345490653) (leaf 123710025179345)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4211055) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505997) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4489661) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17390b7587bac3e960ccb0b9d826ec3fb60a1318e4c7acc1a061f7c9f64c5a3418192ec997b885eca6d931fbb063d87d2c2d9609bb041d8fec279930c0704a84b3263c2208489a64c5cec49931f4b0b754e3263fc216d89464c2b8c189a09129064c20043c121ebd184488fc413e215f116c487d2c193617db0fdd87df44c9215bb05dd8332c3d96097b0ecd881224c933f710bd94e9263d7a17b3065585aac3d561f4b0b658572c1376083b0b3d883c240933909064487ac415621d810ee08ae2618ea1fb50626824d27b1317930fbe4b6261002360912c4c2ac473130bd10ec04a6262d421fb498c4c764c3ce5218999788338c75112e898ec0877043f692689862682c32751317b30e9585cac11561f4b0b658572c3f7608bb0bdd8b42261131e090654822a419112f098bd9832ac3d561f4b0ae585cec1376167b1684c284c6a131eb31284c202c3ce539098f0485ecc2c921e490f398564c52213609840087af43a561e9b04dd85acc3d6637f10b6585a6c10761f7d0f81831d43f6a0c4d19384dfc63c1216ab0644832a467e315d10af848fc610020a6104b0876026be31ebd0bd985d2c159609cb0fa585b2c2b9609bb063d828ec41e12af197b887df265e31ebd0bd9874ac11561f4b0ae585f6c3f7617bb1078c7df47ee31eb317b8c564c3ce537718f0487af43a5609bb04f887acc19521793064487df42d5616cb041d4c5c6137a21610f718c8c25ce31f4b0b6585f6c3f7608bb14d04c9c62d4222718b56824d278e309bd055a821841586178c9c38c26f43b0637b09838c7cac3d961d9a9fd8c7df45f6317930f594dec62f06168a93d8c26f42d2a2db10af185e3413861db896d8c3004137a1fb30f018aac42fe6353104d2827542ab226b18ba082e842d712ab186008778c2f1a084b0bd0831b42d6924b18fcc85ae451631ed90aac4c2c63b26090a9058c306410321da49798c258c10321fd89398c26f43cb208c30fcc4ccc610020acb04b58f6843b0135318fd98297419161e0c9498c5514159e0be91f18c2c643f312e318fa585f6a6c630a131318ce2443b753a318f6987df254631d930f594c8c62d86084a9118c25543ef93c318be8878b2586309ed0eb085acc1732156b0f6582eea406327d10add4ff463e9609ba97e8c26ec3e96161a93e8c332c11b53bd18ba18311257a31fb30bf18c58247a315630b454f7463c0e2111057d8297473a308970b5e4a746180237510b2e8fb842d7a08fb0b8b8225c3ef60a870bbd82bec108e1e070f64830c42e820c511068c268414113f51847d8761c1091375198a88a084157a0a09058b8225c3af60afb04c38781c109229518f148314262a31fb3162882124130e17870ebd87bec162e15d71128c5af414ba30909628c74a42a520c5105048581c60a308fb054348146137a174305a18212a6f231fb304c385e1c3af61efb065382c5c2bae16950b5e82af414ba2be098c8c2ca467c21695052e8269c2d7a1efb064b4aa4610ea3291845d85b2c2b353c918fbe8b2463f4615129a48c2e643a3124918ec887942712316cb045d4a2467d8208489848c57742fe520918fd98761c2d4e1f170f6b8fb8410920abd059482f742d2a0a8b0bf94944611f616a70b4a4a4462f46090a9888c90442d2921118fd98301c3c0e1d7b057d8261c15ae0897042485fcc17ba0abc9a08c23ec2c0d24118ab285fca70230c0104de85e5410aa1ddf0b2e85af47ac20c0c9df0c5dec16cd2be18fc585fca67c31fb305ee82ca42fe61695056b8e7863af60ca694f0c23ec2d4d31e1847d87c5a43c30bdd0bf94fb863e2e1ed71b70c88042d7926e18ebd85f1a75c31d2904244ab86180209bd0ab485cdc181e0caf0437859e459821f991070c23ec3e8d3f618f04825242a92090a93b0c20043d4216a105824cd862f663ca10a894f5865b420b6696b0c332c3dd61d3892b0c20ec72c316cb063d4a5863af60b1698b0c2c2c16c521618aee87b8c2f192e618ff985fca6cc31ebd0bd985d2c7e421f4b04518328c6b012c618eee85e3268c309bd05418560c176528618f5e87df4126a35c10fed4be86100234010f0449e8677821db29dd0c33d416e92ba1840082a042dee29a09ed0c78643b312da18bbd85c5a6b43177b0493496863af6157b0ba04a6863d7a17b313508328c59423dc10f3949a863d7a17b30b098244c11463ca18525879ca59431ebd0bd98328c424138a1840087af42cd21e690a9c4fc863d7a17b30ba582b2c13961f4b0b658572c2e760c7b051d879cc14963dc104898848619c61f7c9f10c782416be0c889b10c7774109126218b6e82af274430abd0b5e8c8863bba165d04244f08613520ba904244d086130e08489210c7824478217b29410c221c150e1d7b047d82b5c3e2e27c1910082af2778309bd0a918588c3c0523c18539832227b830a4b0bd18544a6b830ccb054d49706126217409ce0c581c5b02095098e0c332c3e7521c18448876027d831d7b04c34bb063efa36c18ec0828ec2b9609ca9560c30843cb132c1846485af24583174d19a04f30611f62cc18f6b88804668124c1860082a1c3e8e2f410b04830843f312f41860087dec150e3b418ba08ad062ce20a0899a0c581c3b0e1f1717204b5067d0208fb0b038761c3e2e1ed7110085d345c8309510f2882af42d7a1d291920c2b24109122418652827a46e0208fb0ec387b1c178e16a70f6b8756444020bd90b4a858445703166504244ce062e8208871ec0c75ec2af52d818f088f8026b03173b0b094960613061f989cc0c2d1418460b9898c0c2c942c8a1fe49f40c30043ef60a870504858242ce232818f1885d0245030b470463875ec15f609870b438212418e20a089040c5ee42a713f01853187c942db137018600826f43ef61f470a9387a5c3f321e5904618780c2d060a050f1888406113217409f00c581c5c031d871b00c79444c031d9104244e806109216910ba04c8063f721f589100c90043f653c018428822e417b134019400876024803094b0ea585fca50030acb0b6585aac1911) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b3115a8332c11b6087b1b5ac79cc2f66080b0505820b2656b3be1050348ad62c56166b0f758266c3e761fb50bda8a3243ac21fe30548883142e7217a50e8c4acd65a6a0ae506548aa5461112d358bd98e95416ca3ad5176a8a0d4646a0ccb046d821ec3ce60c0b151ac782c10593235859585aec2b7616f10b5985ac43d621dd2941ac5ecc6faa0ccb043d8bf563e4a1e729beac5ecc133615bb0fda87acc3ac20c0b05bc879cc3f761f4b0415821ac11d61ee91a124bb563c1228d50b248322275ab17b3065587aac3e9615cb04dd859ec3d660c0b0f394a35652aa0ccb0b1582cac2cd61eeb0f9d856ec2be216f1146485acc3ac20a910a9c834143a3129558f0482aac11b60c890ea4830b26cab0a13132ac98c43d653a558bd98a1543fca1d1b0b8d8b1563e9616cb0fdd876ec6f9128558bd982e9410ca17a5120a859e45c2a2315134a831245d2a0ccb0635877ac1036087b0f74825e43ce60b93067c4ba5667ca369586588d2524d2b1e0906448aa56195632958fa5820ac11d61fe1056c4d25618023aa50ebd8301c12a21e51050887644132208490ba08761c662b08fb0fbd48c56722a0ccb04cd8cf9411e21fb49c8ac782415560c6b0644827443dd12e158eb087ed42b360b9b0b658572c11761d6b0509824e43b3124158bd98fb94199615bb0f598764c3ce61fbb13f2c7d2c11d608d895f2c88042d2933e58fff87b6c17b61f3b0b5d856ec519216b3056e826b43ba53ee58675823625dcb08010f5e85ecc3ffe27450534859a43cd21537059b85fdc101e092f0f9787ebc18de166f0eb7824043e02086916e287acc4cca256518c44d5964a1217b292b2c7eec10f61f4b066585cec2c561eeb1464883124ccb1e090bd982b8c578a1f4b0415874ac11d61d1b0b3c8a094624a080b0f39821ec2cf60ccb0ae587bac3d562ca50ff28c804174a0be10ff08254418920a49060385bc43af60cb11d52c261c148e08491152c77743b2217289652c7824124a0b650b92882041912171104e482f243ca216f106038281c2da21d7b0bbd8261c108e08490f08859743d9131258f0485ecc11b20b6506058d0943ce616f1043d8332c2c561eeb11e24d0963c1216490ff083362504b1f6504548c22415560ccb0b1587bac1522208095e2c5ecc678b1fbb18c448f1641020bc905484b7162f6609bb0add876ec3e960ccb0b65832ac3f760ceb0b8d8c2243ce60a63166282d9411b12cc58f9287f92698b1e09043282d9419121e490485483163c120b390e9c820a41521274584008782451b22445067082b843e6e16f71f548e51619c6344518a2c7af42f6616b30f598250c167216eb0f7587d2c199629d9043d89422688b29850bd94911610021e090bd98dfe414c23405112c8d81447e21d5105a882c24141e2189067185bc43eca2a8514c2c26ec3b761f4b0b6587eec1176268585098ea1614c61e729542c7af43ffe16b30f5987b4c12861e43118287d2c145616eb0bcd8596c3bb61f3905ba833744d120a909182c5ecc2e7629d914648202c3ce6087b0665858ac3dd60a910f9c4d8162f66174b056587d2c2d9609bb14ec831ec6a1134058f5e85ecc1626154f0f5988fc413761f4b0ba54dfe63d7a17b3107c8d7e444b20b130aa78cbe43d6535f98400878243d7a0c7d1b7c87544141e2ef990c487bc26df31ebd1c7c8290c2d6632f984dd85eec3e9615cb0655822ac61f138f997848ea2461f3308904f8483e610021e090f5e82d4467722259139c899e43e961d2b0f4d826ec2d661eb305218790c5e121fb5184487f342be126798bd985d2c19561fbb1844890e4751215f11a84878242f661dbb0b6585c6c2ba20c890be487f942c161e7299dcc20043d7a17b30589831f4183e1eb304dd876ec177617bb0fa585b2c3d9615cb0ba5832ac193608bb0ecd822ac611228c90af88574448421eb10558824d45d1127398f0485ecc44b236d914ec87d2c2e960cab1844890e414263a89045d832ec2be216cb0f65876ec3e3615d10f5983224181634398be487f92487308010f0487af42c860a430b5982eec2f761ecb0ae58766c11561fb50af8877046bb315d112ecc760415620c8894ecc7af42e7609bb05098bb66148616b29b6cc7af42f6624d905098290c2d663cd98f39826ec69b31f4b0fdd493662f6638d99c7485cea51b31e090f5e85ecc11460ca30b5187ddc149e1fef050985cec11761f4b0b6585d2c195616eb0b9588fc4611209f10af885744191217c9192cc2f242e7122598bd98faa43e6e0a0f143489c643d6609bb0edd82eec2f761f4b0b6587b2c2b96174b06558326c16761fbb045d8766c115623f11844827c42be232990f3985b8c189a3dc0994cc20043c121ebd05098244c16060c4d0fda85a84126a3f198ec087ac43da20c88938cc20043d7a17b30ac98340c3e0608831b0c88fc4783232190ec085a843f6a2e199c7487a6a6c3317b305658e8662d962a19863d879ca6433080105008bfa2783317b31c7485ecc3a5609f1140ccc22460331eab0f398572c2cf52fe98bd98c3a445d239e90fa587a6c13760c750fda85acc189a35689cf4c782419560c9b1844832242f921eb10ff285c6c2d96159b15c448ba62f660ca90f688d3a62be21d2b1c74c7d2c51d31fbb0f394c3a615ca17b31f348284c2a260c4d10b487d2c3d3609bb0fda85acc6ad316ad049a879cc153631698665821ea42d30b3b0b714f9a61002173b0f9d822ec3e960ccb0b6582dac19d6172b04ac857c43d820cd89434c20043c121ebd0fbe85f6c10760a3b0fa585b2c2b961d2b0b558272c611223f11cd4c27c42be231a98ae88962419113ea99d24886246be208010f0487af42f6627c91e948238415c21e73179487df42fb61f4b1f94c26ec54612f2997648dca62f4627298f59856ec19960ceb0f9282b627a5308010f0487af42f6620c90ea882d443ea21ef11fe487d2c2fb61f7d0f398564c3d6615bb0edd8332c2d9608db045d8f704176a162c9fe4c5ecc137637c998c487aca4f9336c90f5e4ef263d7a) (ReplayFast.packedGroup 6 0x17b30be2820943a713fe38f0485ecc51c60bc50be2820941a1217091a8e8b7743e96082b0e95821ac3cd608eb0f4d85cec13761ef1146485acc3d66239d067187f8c5a4608750b568a18251c7286906718b58a41c708010f0487a043aa20b510f848293c2a9e2ef891b1c7d2c1956308896b1cbc24751225639844857c272c71f711431826ec3b761f4b0b65832ac4cf208bb121c8284a64c71ebd0f8182c0c58c71eb31a31c98c42a2524638fa58e18e137628638fe687aca60c730fd1cb64818e2cca37229fd1c5e4c58452fa386008fb8411f61f7b0ba08284412a20c070f03875ec15f60ad7044b8db826347177b0b834868e11f639c09f51c794412a21d91166449a8e13f208449d51c30043c220a111a4a85994109209870ec3875ec11f60c070fbd879445e4709910ba04dc8e15121d711a4a4ec8e3d7a0bb50f818b28412253d238aaa876025a471ebd0fbe85f6c3fb61f4b0665874ac137616bb0b5987acc3f9a1ef11911c26c4784522238ee985aca784715b10ee94b08e3d6615bb06658236c1059282384558572c2f762fb09fe1c5e4c19052fc384008574c2d5a09f10f7887d942b82349110404b70e747a174a9ae1c7af441860a6111f885d2c119609cb0fa58332c2b96173b04dd858ac3dd60a3b146485acc15221f7d16508250c167120c38f5e8ca0c443a1f650bd28c10c64060ccb0fed87df459423a430fda8790c2a861fd50b59826ec3e960a2b0b758831274871e9b0ecd87d2c3d961e2b0f9582eec13e216b30f6987ec2608708010f5e8c60c3f6a1e9b0ecd87d2c3d9616eb0bed87cac3efa2ca104f8854643e420b3898c1c20043d7a16350b5087df413e217db1541c7d2c3a55328384008c00c3eca17a511818bc0c2fb61f4b0e9587a6c531209f09781c7af43efa2ca10b1a8284c65221fb49181c7af464060ccb0fed87df4594229d9050987d2c11761e2b0b6585cac2b361dbb1a014c80e12560b2b04cd856ec680709f10fda85acc2d5a1fb09801c20043d7a351d0fa5874ac3cd61e9b0b9d826ec53b21fb5146485acc3efa1fdb051d8332c2b96162b0b3587bac13963b9d143082a443b0215d30b56854e43de21d190ae082e6261fb08010f0487af42f660bc50be287f14104a16b70a8785cbc133e1d5f046f834242e120cef1bae8b7746b7a351d0fa5874ac3d36173b04dd8a764519216b30fbe87f6c14760ccb0ae587bac153609cb11f887ed4773a09350b56876045b7b0bd10f784d6f63d7a15bd191e8daf412c223f1194a85d2a5d7b20e10b034daf61002263d17d8826ec2b761dbb05dd85eec3e960ccb0b6587b2c2b96174b0515829ac19361e3b045d8766c11561d81146487ed4152209350a9c85e4c190615c1047487bc43b621d18931ec5bac747b1f4b151ec26ec5f61323d85308ef742dd609eb0fa585b2c3d3609bb048d87aec3f6a16b3051a89d843ba53bdd9dce87ed43b361ecb05dd8bec25bbb0955040087af46a3a1f4b0e9585cec137629d90a8987acc3efa0bb50fed828ec199615cb0f758272c2aaa1d810fe687bc43e420aa10a9c4dd7610020863110e8d4743e96082b0e95821ac3cd608eb0f4d85cec137628c90b5987acc473a0ce3165087f8c3fb60a3b06658572c3dd60a9b04e588fc410ea3b9d0ec0824d43b8216ad0f784ee7610020ca10f50854e2473b08010f5e8244c176a3a9d0fbe8ef243fb60ccb0b1587bac1522269d8450874e2753b08010f5e87b4c13a609430ecc874e43dd609eb066585b2c1196152b198e828043fc23201042987ba2663b08010ec087ec43b821ef09a8ec7af4145616eb0bed87df4594217390e9c8546412860a910b59898c45191221d8f5e897b43e96174b0b7585f6c47e223ed0fbe8b2843f6a1d390ecd8250c3d960bbb0b5948fb63d7a1f7d16508550c3a7125ed840087af43d36173b04dd8a3242d661eb306818ddb43c861f7d0fed828ec199615cb0b158272c47e20c750ff18ef2419420a909bb6c7ed42f6a0a6111f887f8c11960ccb0b1587bac152217389cb6c20043d7a1fff177287a54132a159505ca85df43b6e17b70f878323c2d5e1d9f0fef830fc2c7e1e3f0e9f82cfc1a0208810bde829f42dde08691a068ed345e9a2b2d05318ecb43e961d1b0f4d87d6c13b61fb50b3c8f2b43fca0ca90678883d2795b1e090bd982e942f4a1e73043d859ec199615cb174a87aac18920c889d96ca3a42f652b2d8f0485ecc3ffe22cd0f3988f343e960cab0b6d8776c15763089064483124779a1fe505d285e942c720a13045d859e42d96159b0edd85ed42d660c4d0ee982b746d2a09ac9de6c5c6c2d961dbb151848f361056086b04758746c3d36173b04dd87ed414261eb30eb0858e417261fe50f74832a4719122cd8fdd859ec3e9615cb0e8d85cec3d560a131844858e43fc92f4d8f048eb544e9b172506444ed363c1209c90484822a410ca370d049287c942eb217b30fff879cc3f76087b0fa58332c3d36173b04dd876ac17b632350fda8a32414261eb30b68823c43c720b790b148247c2cf2175d046e82b142b9a08ad12468aa343af609870424878442cba09510f648281c2ef608469546c301c182e0b1704a887c743fea1f3c9246cfdd474ea094b0f32821242d2a39e104c34dc362f661fe50e8d82c6c2e361f4b066585b2c3f760c2b0635833ac2b361dbb0ff087ed43d661d611e0685b643dd2220d85c9879ca781b3a850bd94b03649ea08489a06c5ecc566a0ba314da827241152086516fa87f943a360b1b0fa58332c3f7608db1b5a4b7d62f6609250b05879cc3f76087b0fa58332c3d361eeb191a85ed42da21fe31d3a85ce410921679127ac5c44130e28f58f288c3d63af60c06907ac5e7418593f758fd985494123e3a7504248261c2f0e34750ebd87bec182e0b170aeb888042fe60a5d0ba9832f42d7a26758b6e87c7274eb1e110b2e87b243c1a0c47057d87d9a68eb1fb304c385e1c3af61efb0eeb8575c440217f313dac29742d153bb584a88301c140e1d7b0bbd8261c16ce08490b2e87832536b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f5056c4d81e3fca1d1b0b8d87d2c2d9616eb0b958ddec13e134079ffd87af416062ddc9403c7e3464c62ffb1ffdcc8f470652ffb8ea685e7a6ff7080104f8857c46446398899fdc7a5c3c0523fb8fc982ba46c652dfb8e9a8780a6bf72a910a89497ee3cb2273114fdc748c3c0531fb8b2685b2c2ab53efb860e82b542ce936fb8f03832f475f70afb044b4abee18ce1674997dc59747ba122fb844c85fa43f312cfb860082b5c3dae1d7b047d8301c3ef6095117bdc28442e81377b840082a843e42208095bdc20043c121ebd0bd9884ec3eca2b3b12dd85a0411c20ce1057087ddc70f6327b068185e8c6165327b8bd989c4c3e9609bb0f598202c6125387b9ddd89c4c3e96173b04dd8284c3d661d931f894eeee2f662a3d0fa587eec3ce62ec913944d6ee3c461e0292ddcc22419561eab0fa58572c2e7609bb0b3d87acc3d7a17b31e5d8228c4a113cbb8f5e85ecc14260ca318c44e2ee2bba0abc945dc7ecc2cca1e65042485fcc2f0e1efb0aeb4ecee3af60ad6959dc20043d7a16690f34854dc3e022825184482b8c5ac20aaa909dc20043d7a323b048087c043f7a167d18d54c8ee3d7a17b317ad8ab6c6bb63d5b065185a8c3b7a087d05098e06c2e7608bb0fa585b2c2e5609f10af887b4461d535db84008782419c20ae10fbb85804160235f318d58338c6c623144956dc20043c121ebd0bd98228c7ab60ce1057085804160235f31ca28c6aa5eb708010f5e826541a0208810bde829f440953d5b8f048862413e215f113cd87b4413a20a490b248d7cc70360ce3162d88fcc64b71f4b112dc5ecc78b71fbb1d424b16e53b20a130fa587cec11760ccb0b65831ac66621ee91acd49e6e2f663b1b178d8866c78961e730ec98adaa6b3717db16508e66e2db20a1318cdcc70419d5219b8400878243d7a1f251d6a8db646c320c891cd985ac43d621d810ee0882cc51373f130fbe8284c662617da978dc5d642f663c4b1d424ec6e5036291b1e258946c3e9630eb0bd18ecb24a3717b304dd8d422523708010f5e85ecc2c163b2d0fa5826ec3d660d031f8982f447036360518a287c843b01381b9f358a62a503708010f0487af44dd63ad5064482ac42d621eb114f587d2c2e9630eb0ec0856f43b8232b294f5c5ecc137629d90b5987acc181627329375c5ecc78961e7315b58564c61d61f4b0e8d8a7643fca086519e94c3ae3c120cab0b7585f6c19122ca104328c96256d71eb304dd856ec3b761f4b066585b2c1956097b0b8d8d3143fc93e6b840087af42f661f0104408deac11460ca3050985cec11761f4b0b6582aec2e561dbb04f88c88c2d6537ab8f5e87df4431217db0fed827c43e960ccb0ad8826c4137616bb11114c6ae10021ebd1b1582654495608010f5e82a043eee1f7d10c485f6c48c615f09255c20043d7a298b0b34879a42cde2acb0bd985744462615f10f59874ac3e9633c49695c5ecc3d6609bb0add87d2c19961fbb04bd8242c3ce5362b8400878243d7a204b0534859a43cd215370b378ab2c5d9627cb0fa5874ac11d615f105248c8024f9717b30fdd879cc3b261eb30ae888c4a5b971e270493875ec2ef60987056b82a9c78422be49765c78242f66164904528d3a255971e0913a587acc137617bb0fa58572c195616eb04558322413e2086505e4854e24e9717b30ec98c92c16ca38e90f0485ecc3a5609f10f39821ec2cf60ccb0ae587bac3d56153905e4832225497168b0bf94c92e2f661e731e25c78243f76167b0fa58572c3a361eab1f854812e10021ebd0bd98e62c2d021f770fbe8ce2e2fb6083b0fa585b2c13760c7b1be44e62e4516298b840087af42f661d810ba58d7c43e9608a3065185cec1425228b840087af42f660b950b1f8ac2c41161d9319f94822e3b26370a9f85c322410ca1fe49b85c7824581617b29d85c598c2c992b0b8f0485ecc3d6609bb0add876ec46261f4b066585b2c19561fbb046d85c6c2ba20c89043287f943ce62a350bd94b02e765a1f4b0e95826ec13e216b30f39859ec2b961eab064485ac457e71eb113994cfce71d223f38e958cfc27be708011b30876026be71ebd0ade876f4177a17bd0fde8838c65e235f104f8857c460e637730ad8826c473663f330f59826ec2b761f4b066587eec12f639089bb9c20043c121d811c19823842dc217930bd987ffc3d6609bb0add876ec3e960ccb0b6585f6c3f760c5b0aad822ec53421e730bd18284c15c6164d04ce877d260e71ebd0fff87c0c160632630f59876ec2d96155b045d8284c15c61d5504aa8593273670801058082ac467a521b38abd87dec3af608fb058b87b5c4f812ab38a92823e2656732f104f8857c43da233d30b5887ac410c620b29859cf3643d6520b396998fcce2b2621330b5989cce2f661e730ee9821ec199616ba9e99c2cd42ce92d33840087acc6c6617bb0ae08572c4ca5213384dd87d2c3f762ec89b19c7acc190615bb0665878ea64671fff0ba682d342d7d2c338fff821dc159a0b769c19c782454a63fd304448864a7fa735d305e8820045b861d809de9c794457a730f504734cf4e3c123a4906444f74e149a1fa31da94d74e10021e0919a9876046da6170904548cbc42be136d38f0485ecc5f6209bb0bdd87d2c2b960a2b053585bac193608ab0af887bc415ca0ca910a98209473d13b53863a8ca442a2533538ba58232c3e960ccb0e9587a6c13760a9b114987bc242a717bb12298572c3eca26538455857c274a70ccb062d4a94e189a28c91948831d278a715390e9c82b8c152124538edd82eec2f7616cb0f658572c1176156b0ecd822ac51921fb50f7882a44126a208117e1876c43a3208e916184864e10021e091af88e92465e220c9047082b84592522938fda889c42d652c939d1e85ecc3f762ec91b94879ca61273f1318a28ef227e2717b316508dc4e4ac21e729389c5bac2fb62ca10b9c4cc4e3e96173a9189c26ec2f761f4b0ae5832ac115625629489c20043d7a3fe30ee08e18c3e96174b0b7585f6c3b022ca10fbe85464702639631c7c4e04e3c12) (ReplayFast.packedGroup 6 0x17b90b038254474be177b1a2f877c45cbe17410abd875ec3c4e16570bfc820142fd208d2972fc7d04142232af062f4e97e18020b7b049385d043f8217c10bfc4d17e164e1d5705c287e1419321d32902fcc47c2ce2299f04c88827c18a22b9f86038581c3af608fb04c382a1c3fe20a31194f4a67e13221679164f8da7a7d3f09910f284ba7e2e8608449b4fc7944180e1d7b154fc261c653f2b811d5248a7e3d320ab504304b27e2e921ff10543823ec2c0e309f8b3c87942413f1679044c87944180e1d7b0afd8289c3a4e15570430855e4170a0845055a879943a65311f8600826f477ae082310578783c2d3e1d2f048f832dc2e3e0a9f0b0f859e466de24ef0f2882e4411de17b91e7785d042af61f7b1c73875ec11f617490b0883324110e094705a38329c3dae1ff1110085a543d0a1f990b2c8260c14313cef8fa082844655e0b1e9277c3004180e16070ebd823ec2af60987054385d04102217c11d574cdbe1802095106038281c3c0e1d7b0bbd82bec2af60987052382b5c108e1ea7044b85d044402246f04248599418e222a49237c7ecc186237af0b64879747f5f169517d7c79942fe537af8fd987b24197a15a518484cebe183209d50f104f6be3f661ff30ec987c942fe6090b0aee87a7419793eaf8b4a87b243cca26af8f2e85fca755f1ff1063882122655f16630526829542a263df3045d828d4515f16cb0acd85ed2415f167919cb823ec2c0e1d870b538245c3e2e1f970f6b85f5c3ca209510b8882f84585e1f23047b878fc3b220b9104248207c3c2217b91de7831fa585f22011d6789b3c439e1f370ff7876443f7208490f08857bc779f16630526829542a26173b0f9d87d2c1996179b062d85dd42be921cf8ac88299410920aa50b4a49b3e172216ee9d67c7af4147217b911208e43c6c9e20cf0b1f85ef4749d28cf866d85b2c14b520cf8bd98dd3c2ce63ef69ba7c78242f663a4f1f7b82f14104a1d9104318212415b21e1106758217c19960a4d0f9d8544a6c9f1ebd0ebe8903a749f2601060087af4137a1fb30f088204414620aa5056485d042d2a0cbd0abd85bec3cca175d0ebd87bec2fe6088705a38265c61ee1ff104c982d4c19621e850f0187e6418861f69178787df42fb61f4b0475826ec3d6608e51f3b878242f66082519004bc3e10021ebd0aca82e5417be15df04d68598c149a16db19898544a721f08010f5e829a43cd21d91042487844154a15af0b4a8598c174a0cd91c508932411d5240f8f5e85ecc16261713063985bdc3e661d9104dd856ec10921f4b0665878442f360c5b053f85dd42cc60a4d052a857d27def1ebd0bd98badc7cee08a30b518e89c2e761f3b0fa58332c4e260ceb05b282b6261ef0c0104de85f8c2d4a16950b32821243c220811056485d042d16157b0bb1875ec2fd20a8305a3879627cef0c010f5e826f42f6625b70ff985a942d2a1665042482044146217410abd85bec3af61efb044382d1c132e1ff10f4287e642fd21e0306218dc4c3ef925b78fd985fcc3cca16950552898027d6f0c350ea14bade18021ebd04de876f41206179304aa8a4dc109216650638874a42d2a0cbd0b5282d74142217410abd85bec3af61efb044382d1c132e1ff10f01857e44e6129378600826f42f661fb3040882a942e8216950abd85bec3cca1d7b0f7d85fcc168e09970ff98780c4e621f6904318df5e190638e90b1d4ef5e180209bd0fd9856fc3d7e179f0f5787b7c3a3e09bf0b3c8ce5c11f616070ec385a9c3dae1e5104a8888043b220b9105f08212413de1e110408828c4154a17b9045f85d042d2a16630abd85bec3cca1d7b0f7d85fcc110e0b470f138265c3fe61ff10f42832143f321659040287da42fd215c304c98780c18862b970eaa8d8cc190608e5049d85b642d960aea95cbca26c3d7933978600826f42fc61f7b054387d1c2a4e1d970ba082fa43c621e59139887e643fe21723054288a5e2d060c049e4bc7ecc113a0c9d041f87c7c3e7a0cc518f08fa027e2f0c01046883344101216790543823ec2c0e09509e8bc598c2a252d17851a87ed26a2f09bd150b8ef9c3ffa0af704a7831fc145e1d7f1773859e440c52a178fd9822742d3a1d770fc7820fc3f9e17bf0f3f87c7c101a1f450ff685d9c4fcf08fb1f404ef9e7dce2de70f17824dc17ee3da696f3c979c79ce0ab692f3cc99c2e9e167f11b385dfa43cf1ec515704fb9e3e7e37a69773c26f43ffa0803063f875fc12e216791ab34f39e2bee2ba704bb4d39e110e24e78ebd8749a71cf157b0fbd875ec11f60c0717004bd9e18022281050487e64110e0be912d048d9e12e2167910318d59e75463bb492b3c3004137a1569060785ebc10de08cf0b3c87b143fda22810fcc4c99e180237a71ed38234419a20bf705c78243c2dba1f450ff68a084181137a78ae785f7c2a3e2ba78b6e87d143fda2d269ed3c7ecc2cf23b271f938b3ec440217f3052e8929c2e3e17cf0b5285a2c68ea1dd70424875ec594f166506388ea92494f1fed05678818c2d4a347504244fc9e3f662fa3167d829742fe53b2785e782efc3d8a23278ff685b745a4f09711a93ca08414112527840087af42f6616eb0bed87df4594216a3134e85ce2744f1ebd0bd98228c19460a129e13c7af43ffe15bd04818a01c680e35c705818c98c3e061eb30edd85b2c2ab608bb050982b8c3aaa164c9ae3c20044a8e2fb104dd856ec3b760bbb0bdd87d2c199616cb0f658572c2e960a2b053585bac3ab608db0b8d855ac11561d811e2987f946a8e1d1916de87dc43b6216cd16a3c5e4c2c593547847482e624a8f36070f948218c50463a470a89822ec2d961dbb17d84e91e4e0e30870f788a8f43e9617930f59876ec2d9608bb050982b8c137a1fff0bcd85dd42f261dcd0be887acc6c66161f0add876ec3ed21f45066585b2c18b6155b0b26877d417c2167904a88301c2c0e1d7b047d82a5c3e8e27310f014c21e6ef615b10f7585b3419960b5a9383c5e4c3ffe1eb30add876ec199616cb06758556c11760a130571859347f46)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb7044782abc2b3e0b9f051f824fc2a7e173f0f9f831042c8216fd0efe91b042b9e0b33252854546794217b2b0a8c29342cc60a551da9579463af64e50b728c2c642d714e518bd98301c168e7e90b328c2ac43b014651863a8c1c42be15a518ad882f445f414a518b2585d141332167923c88252c44020ad70b6b875ec2ef60c0706338339c18ae1e513bc887ee4172217e305f19bf04131a09df049e90082ef2315c30411879d413bd47918f5e85ecc9d221eef0bdc9d4442b8608230be18770c13be1f7d0f3a85f6c1076166704b387d2c2d9608fb0f7d823ac18f6160706639fa4612a21e5905f0951029d230a65058c92a44154a16950f5382bec3c0e7dc0a548d52442d2a0ca70f53875ec15f609870f0393246109215910f2855246812215910f288301c2c0e1d7b047d82b1c2f8e1f471258502462fc608492d888261c93821d7b05f682d1c2b2e7b118b9185962b623084904c38561c3af6177b05a385c1c164e1f9905b887be4170975118f0487ecc2fc61eef37e08277c80421d6d060e82fb4d38221890bef9f384f0c209870ac382e1c2f0e1d7b0bbd82bec3df60bfb06038241c2b8e1e2706538759c162e0b970eeb8339c18ae09c70aeb8794412a21d590b8882434a7c21e9d051e82b24131a0be30bc5825cc2d2a092506529cd8482c2090904548f12aa7c31fb3065e85d742bba17f30ff985a942d2a0ba538f08584413d21f310bec82c2c140971e18fff94b8411ea1e11040687cc417462bd11b6c82814572e1f690bc987acc6c661dbb18fd8c98aa5c31ddf058883124fe417ce18fd982724151216653a3082494194a16a539b093d842ef617fb0b6b91d842fe60b1105ee8dbec12a16f619d7d8781a9ec30a070b8b879443a520cbca3b0c5f8c16ce1797155f5ad8612a232b506065cd8610021e9d39309058411ea1fbb0b3d9b9843e9615cb04608772c10561eab0bb087f8461121d210ae885bc282c317b30f398298c93416e618f0487eec2cf61f4b0ae5826ac3d560c891844857441691726185ae8785c2a2e177b057d8281c100e0b1104a85d1862d2a1ea7057d8781c492178618fd985f8c10920c490552946843af60c07065382c5c172e1dd70f28825442d2a17110f0882b242c220ba50f328777c197a175d0b319c6842fe616d70bbd8339c18ae0be32d9087c94133a49a18ec98b4aae3431ff33f90546863f6617e305638239c10ae0ad70eac964842d2a0ba50f3285fcc17c61ff30f2e96c84140e1e070bbd82bec3b8e0b670bcb82f5c112e0cbd0bae876342e2240a10eef9fc842c2209e905ec502863c220c0cbf90c5f8c11ea16630bb18db642d163a4919e98264cca415b218f28825442e221e1104c68777c2eba16631b6c8ae5c749233d30bc99948661121eb1381087acab2431fb30bf182a9c3d4e09a70bbd82bec3df6179705eb8781c192e1e5104a885c443c220ac90b088777c2ec60cbd0b3185d742bba17f30ff985a2c6db209931d248cf4c3d663089043287ac4e04309bb0b1487d2c2b5540219660859d4bf8308fb0b335bf0613da69c13be0c258414c223f11b028a62af7831e6106308a62c6c0a1d80b9e0c2124130e1d7b06039f70617221e50aee0c329c3d4e09a70ebd82bec3df609870f038325c5c8169c195bd87bba93831fb304c385e1c3af61efb065382c5c2bae1695055e85a94cd831edd0bf951b062cf26ac0bd60c29347a2d5ac1912882af2d583784132a0825c418e217df04248261c2f0e1d7b0f7d8329c18ce17570aeb888042c964f412740854743a3a7e4104ef5030614c63daebfa0c31342faa4641048953d063be2167504ef9f904e6821695145d8561412a615b2b9a0c7ecc2d4a1df90bf987f4c2b655d418fd982ecc3b66170b0ac585fcaca83164b154f875ec110e0a090a8e874743fda09df0bef9f90610465680af20c7d2c2d961fbb045d959063ce6664185318544a8c83173b0fa585e6c2cb60b750b865c9063f661e510b948781c17ba0afb0bf987a9c2d4a1694aa20c7da4c8833f010f395110616ba0cbcbc20c7ecc14620aa52740875b42a3a1fed04ef85f7c2c96082321c082544180e0a070f03875ec2ef60afb056b8211c3d4e22011f5750e0617c21e110eef87ee42cc60a4d052a8544c2e761f3b045d87d2c199616cb0bcd8316c2b3615f50bda85f542ee94e818b049da0660a22cc0ab40c7af42f661fb30bf19640418e2084904c38561c2f0e1d7b0bbd87bec180e0b4706538565c106e15d70f28825442e46220105c882f842cb21e590f77858643b0a1e850fb485ee42d2a09250b5285fcc2bba084b0fb18e66c14c608630f39821ec18f60ccb0b65874ec10761f7d0f698fadab20317e315cf8794412a217110ec882e4410921eef04c385e1c2f721d7b0f7d82fec110e0b4706538565c2bae1ff10b91888042cb21e590b0c87da413d215f905fc82c442d2a0ba50f328a2ec68ea1ff305d18dffc3e7234c905094dffe2f663f130f3985e4c12aa0c830fdd87d2c2c7535ff84de87ecc457e089d064e85a742aee178f0fd78797c3fbe0cff057f85bfc13120b73067982afc3cfe1f1f0b258208c198a1679173f859c4113209910f288301c2c0e1d7b047d857ec152e1f47114f87e642fd21e02973fc30042fc63397047d87fec2c0e1767057387e5c14ae1e5104a882e4417de17b914df85d042af60b7b0ebd85dec168e15a70fd38fafc4e6216b505f182632537f1f4105088cabc2f7d3ebf8bf1827a42fd20b110aea8aafe16c6080c995fc7bec132d22bf8b258c2fa797f38e70ba04b2fe1802157b04c38e2fe2e82081104244c2fe180209bd0fd983314407e0c93054987a4c13e61e9f0b3c8b0fc672e08fb0b038761c12a21e510ec88212410221749055285d04100a157b0ebd8789a587f167104c8822643ca2084512738301a407f1fb3102f87714184a0a250b1287adc3a1e1f2f0ecf82b7c2ee60af30fcf8597c3c3e08230b3c8937c3ca20c070b03875ec11f61d2719cb859c411320b84926fc300413220b9119cb82bbc11f6) (ReplayFast.packedGroup 6 0x8490624904a4191156698bd98261c3b0e1d7b047d8301cb0d21f4b051585bac3f763c530bb2879cccc8244290e978fa043ada5e48bc34c244412a15869860085cec13760913057185d3412a25aa9274085f045e814fa98432926a4109209870ec3875ec11f60c07044387decaa5263a9860085d3412a21e510b88826442a7217410b7585f043e96160934d4c26ecb55149a9ae5487d2c2e7609bb048982b8c2e9a5aa92b9893a04b25208c92354c781c75f616bcad54c75b43fda151d0b0e9f2a43d660853102f5f2a62a8a205eae54c5ecc3f6616eb0fdd882043a7217110fb1879cc2e9a1ff30f288301c3c0e1d7b057d8559c11ce0ad7044b85fcc2bba0b8d065e859743ee96b29910082b5c3dae15d70ebd823ec3df60c070fbd85e1cea5359290424554a619220ae30a9c8d32412255929860085d343ca2095104c8820442e814129865587aac3e9615cb0b9d859ecac81562984e482a249f921d6d36148880415ae1d7b0443988a614120a713e14c5db4175d5c29857687abad8531d910eee85d343ca26f61055e510a62f66173b0f9d87d2c19960a2b0b7587eec10363c5305b28883411f14fc9a1649ee24a79209130b9d87d2c145616eb1e2985d94bc9153c9860087ecc3ec61d910eee85d343ca238e706038581c3c0e1d7b047d82bec2f4e1567047382b5c3fae0a87044b82e342f1a48c9065e87dd43fda151d052e85fcc3aca31712b0482e042d6942c9910082b5c3dae1d7b047d8221c3ef678c924649ee22f1931fed0a8e82cf4f09148c98600828242c120871194050326137a1fb32aa482c6418e24b490ebd8749c2aae0c4504c58330c3a654b49844382d1c194e1ff10fcc857e42d295d498f5e858b43e6609551d185552616327948b2a4c214c8a931525067c5e526ac923397047d87b1c104e16a70f5c9d9242d297e49852187df2bc9317b30b9d8b15411757649865285562ac9308710b8c85e442e521db90f2382bec184d72498f5e85d2c13961f4b0ae587a6c2e760a3b0bda8544c16061f7ca224c298c1215784986258752c3c2a1d150f8a8325412961d3d049e9fa22bf1317d53b048a3229f1309bd063887e14170a1ec30e995ee2610021e090f5e829a412d217f70b97874bc2a8a08530f59826ec2b761f4b0665832ac10360c890fe882be2931309bb1738876eaa31308530f59586263c8a15d30b595fa2618021fb3368496c243e8262890bf982b5c3af60c0704438794412a21e2930b858a26137a1fb30f518268c2b461da3047b8593c3cde0b5f0f1f85ffc3afe09bf041187ee4ce120c7f19578207c2b224f098f28856e4ae1326e1060359c261422160d195a82542b61309bd298487ff410064e08a984c7ecc2fe60ad70ebd8301c49216d0984de87ecc18060a030e8985bcc3dee1d4f05b78337c167e0afd0afe85dfc3b7e08232904938263b225608bb04ca2bc11755609860087944180e1d7b0abd8291c2e8208710b945482618020b810fa087ee42fc669f12ff88287c655e167f050882544180e1d7b0bd38239c10ae16b505f1876442f195ff1860085f8c2b221e5106038281c2c0e1d7b0bbd823ec2f4e1567047382d9c2f2e1f470ecb85ad416c617230f2c856343f8216210f0687dd2d3e3657106088301c140e1d7b0bbd8291c158e1dc733788564418e21728b378c75642bd20bd8bd78c824411f60a870504854a4125262f1855e85a54192e1efb04d35b3c64e621e59227885f62a9e31ea7057d8781a89e30a830f015e3c62a520abcac78c7ffc2f6a1e9b0acd87d2c2d961e2b0b6d8776c117628c9056e826b43d5a15d30bd85edc6137a16750fa1875d296e3176d065f5cdc66c0a35f0a9b8c55ec3ef61d7b047d8221c162e1d870b0494cc42d7965718608825428ae3160918288fb82b2e31d750b3a87d0c53f57171864c8ba7c2cb161718be087fc282e30c010ba0855ec16f657313438875ec2ef6161d0ebc8301c120e52712858822c2a4e30c87055387fc43d0a1694ae38c7f043f316c718abd87dec3af608fb06038761c12a2161104245a1c6ae62161d0a8e87fb4121a22bea038c7ecc3ef621b3047d87b743b0e1ed71f7089abc10917bb1bde082002b76308010ab0982c297631e090bd982f142c961fe4a1d8c597451217db1844382a1c3d0e1d7b047d87bec152e0ad70f8b8335cba6169b186338599c3cce1d7b047d82bec152e0ad70f8b8235cba6176b18b5887e94160966b18531823628d6308e30fbe5eac618f65150ad58c26bc16460c0104de855a43ad209af052c82474168e1f470463875ec11f60afb056b87c5c7dc208d731985c2c6fea250b18ba482542c16316610ec0502c610021d810bb09bcc62e961f4b0ee55dcc619560c88ab98c55ec3ef61d7b047d8221c3b0e3ee10b0494cc611920848b198d750415794331863c87fbafa6379310400574c6137a091d0b5e82af4ba82653185118248c3c0579318ba58949c3b01693184f8857c43d625a50a898c78242fb6083b0fa585b2c3a5616ab32185d8c614761f7cab18c5ecc2fb6083b0fa585b2c2e760c7b1d428cd82a4630bd10aaa9194284631695065387a9c3af60afb165f8781c12a1643186448c2243d6209f0ac18c28d43b0168318bce878b290630a5f3818c200418ea08753be885554146a36c0b7e8c2c0c2c861f7cbbe8c7af418ea087504aa830d43ef95bd18f5e87f0c17861f7cb9e8c25342b5d53d18600826f42ad21d690fcc5774614aa6151063a9454469b21e9ab2e8c7d2c195545d18b6e82dc2f3a3331306555674611f61e96b4e8c7ecc2af61f7b0ebd823ec3bae1ed7152557b463a4e50d1051985e12eda316dd045e55b462dba0a6cb368c5d0418320a04bd68c2ac413e15ad18fa58332c3f761f3b19b054b4611f61ed6b168c2b5c2fe542d18467828c42c127f511ad08321ae9a31d1d048e8773ac9a31ed70bf987c5c717558d18f8385c9c16e21f84b868c7f4c2fe550d185838749c16e20b84bfa8c3004137a15690bb485fe2eea30c0104de87ffc3d2a17950fca821542c06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb304e4825942b2272450f288301c3af60ac70be382b5c2ab215b93dc485a943bc617f2a4a2c30743d5e0a4d0ad7877743f3a0cbcaf22de914180e1d7b04c38212413925a8539225e91618021e5132b8929163d221740b922c25942b2216952a7887942f88b08530be894a62d88b17b30b7189a12e88b17b3065587aac3e9615cb04dd859ec6f914845842585fcae08b09870bc3875ec3df60b170aeb95612df0b17b329c2854e416ca1f590475833ac3e960ccb0fdd856ec6f9153858bd998e162dd61eeb0fa58332c11d6087b32205d61619960b2aaac2d6b043f656585b54292b643f7251850fc6859e4c909718584d285fcaa30b167930c2df464fdb246f9250257a162f660cab347487d2cad0b173b04dd8544c10161eb2ad42c3294f7116a85a2428325444020ad70f6b875ec11f608870fbd912e4167a1fb93242ddee4fa3144858b3c92212f10b1f4b053185cec2a254885b782824bc2f727d18b042c7b5c810b26af1f705fc162d921694af82cd4242a256f05ad8291c143f7246f93bdc59c16108e1ec8a382c7e343f7277b8ad82d04143f660a650b4a87d242d9215a50f5285824110e0a870ebd823ec158e17c7056b87c5c2ab217f3045e82e2cc20b0b190f5c50416194e16a70ebd823ec2af60a87225c5581619d631c10a89518163f6616c90ad299b0411794a05a2fc9a0143a5e540505048221c3af60987042482724f7115405863882124130e1d7b044399e62d00b0c0133fc859c418e2084904c38761c3af608fb044387dec65021608b3fcc7ecc141208870543875ec11f60987052382b5c2d4e084904b285a542d4a17f305ee856442e5145f98aa2874bc163224c1053288a0411f61d870f638209c2d4e08490b4a831c44962179117b351be63fda151d059e878f42a7a6e79347c855143a5e0b190532913e496921d7b04c390324109144f98b38831c47ea23396b47cd792412261f6305329fde4a8721d2ebfbcc7eccbcf2084904c38561c3b0e0b870bc3875ec2ef608fb057d87bec194e1fc7041b8271c2bae169524bc832942d4a4ed90aac85fcc3d721d850425525e6180216950652855642b7215a10f5c579e612ca40c8b73cdfee4a4f272790ff882a1c11f616a73dcc874bc154a4398b93cc59c4f8f152798aa2874bc154a59d8be3cc3004bc9215132a1c874bc154a0a650b4a8329c4b420aa70bbd8211c2cc61ec90a88856baff7316d10518874bc2a8a7298bbdcd8ce4f6726cb90a8e906643d5e0a4d0ad782e443ca20c0705038581c3c0e1d7b0bbd823ec15f6157b04c38291c158e17c70bd38239c152e0ad70feb8211c16ce0a870f538225c95720849338c878442cba5a991bd752ae6139209650eee9ee24e4825609050889ec2d97374b9256c9c2e2e9730a892b989da0489730c010504858242ce20c310ba05c2e618022091047d87dec150e0a090b04859c42e821e310e9785514f5b17b398eb692ce495b24e58a59cc2a24ae627681289c58ce63f667ed905449b8e43ada5731289c8221c150e1d7b047d82b5c2d4e3ee11100998e2a2730c0105048582418627f990ba05b8e6833268390e9785514a87166398b648797462217a39860087ecc3fda40710ba0830c42c12457104438a0843cba1d7b0f6e98b42a87308530f59856ec1996081b15595a0e614620aa52cec829942d2a0ca7055385a9c3af6177b047d855ec158e17c704238771c3b4e0b670543858242a3a161d2f248244c2a261f6305d18598c2b5e165d2e4c5e7663f220860acecc29942d2a16a7047d82a1c7d02151d338c5fb6695b264d8af6cc581c3b0e4c90a76cc30043ef60a870ba0878c43fe17ad99048823ec150e6798a56cc880415ae15d70ebd87bec110e178704248272485921d6d31145936698b24e5925ac9ee24c1b22091047d82a1c568160d98ff685474bab208fb054387d1c2e4e17190532859c4170a1f9904fc87fc296b349590ff685474f7125d59047d8ce5abab31fb30ec385a9c3dae084904b29032417ba169534acc5a942fe5495986008824411f61f7b054385d042c121e313dc453966180209bd0eb68824411f61f7b05438599c3d2e0a090b049fe642e820a210576965c43d5d4c5984e482124130e1d870ebd823ec110e0b47065387dec9f321d6d2fcc82822ff331e713e1457e662eda097105d753e669b321d2f0aa29ee62cf3316090b689ca62f73308530f59856ec1996081b047c8249487330a650b4a5f66617265fe9214c87aca9b330c01058c87e6414ca0be925a4859c42e8169998bf985774109571998bd985f54c3332e190bda5066644027e99856b87b5c2bae1d7b047d87bec180e1f7b0bc392c62b53316d10518874bce5330853294cc7acc15f242998add8332c10355c998600922643d921ff10a88874442e82155905d09a266134216b8a44cc3004137a17490618878342e8215d5042187e44187215590adc59c662a8a1d2f05188ce5c2ce21ff0a58cc30043ca209510f4885644717d7d198497965a43f1a6a19110082b5c3dae1d7b047d8301c110e1f7b270c854743d5e0a4d0ad78794413222cfaa70cc28242c12561986008794412a209a10be085d02d43355e904e482194a7d257313bf487d2c3fd64819042488244130e08fb0ebd82a1c180e090d31d4520669d0216d10518874bc2a8a0853057c57fa62a8a0b930592823e2efd317b30b7587eec41021e730b8887fccb95221110f2854fa62a3a1eaf06269a6a43e9616eb2e548b034410155e98f0485eccd5d21d6d0a8e87abc189a69a90fa5828ac195616eb0fdd8322478a620c50f3982d942eca1fe30ece92682d5d31e090bd9923a4d1d20c8906248824411f60a870b0485b443ce61fbb0fa587fac7d027168b474cc0642f6548e9bfb4874bc81d20a312740503a64fce2090bfb4c78242a8a0b930592823e43fd6081b0fa58332c1956161b055d856ec19121eb3045983124412208fb054382824196279690bd282c12f2d3176d0ee9565a6ac526b2927d4905a2e2d31d2f0aa2874943ef141698f0485eccacd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cbf0ebd8221c2c2e0b1723ba92dd43fe617f3353a879942bba1d852118832f43fe21f4905ae55dd63e9609bb35ba51dd618020a110f088f2fad6eb15450b5952dd62a8a7d74b9bac2d1c9cea1d7b05448b29afaeb17b30f3987eec3e9609bb28c4555d63d7a17b304518328c3d7e164b04118214c6ca951758bd98fc4c3e721eeb0665821ec3ce54e7585a387d1c3af608fb0abd8261c2c0e7528b53ac7ecc2fe61e650aee8212cf26a08370ebd85dec180e0b7b0ac39d4a2c8eb0c0127408b30411f62f4105c085f0466dd5075856b87b5c2bae1d7b047d87bec180e1f7b0bc399ed63ca2592913005eed63fda161d115f5aed67e0208eb067587d2c199615bb0b59832cc3b867b34a6dac78242f661fff0be2834242e120aa925d85a6d63c1217b30fe2825e2a36b1e090fff82b743b920a290ff25bad614ca46b4a75ac764c2c5976b58600826f43ad22566a35ac2e4416321db9147a85f1a956b1e090bd987ffc3c920c890be292ec43ee20aa8a65ac78242b923438aa5ac7af411563a890ae58290c2f7616b2a45ac225c157970b5a6728281c7ba2177b0b2e87844ce096f358400878243aa20b510b7859cd63e8a1e0ea39adf4d42f657b358f5e85ecc2fb61fbb15785ccd62f6638e90ff558cd6158a1e0ea19ac2b14196d7d359d0c82faaba6b0abd14b08261a9a6b1ebd0bd98202c2b267e4905095e4d63f660ad70feb92112926b1d7b1d525c4d63d7a17b30b5587aac2d9615cb041d859ec55e176358f5e826ec2b761f4b066585f6c10361f7d0fc9823e2a46b08010f5e831a42cd21e6904b4854dc2fee0aaf0b37824043e02167d2a2a83124118a4d55201a580d63cba168aa01ac2664bf8a0aa50fdc830042f6651d524ea824bc3ce61fbb0b3d87d2c2b961d1b04dd87aac2d6630890b6987f94174a1695311282c64194e09e905f493d5293ab68e918448c92aa3ab0ae505b2830043c1217b30f3996c543f76087b0b3d87d2c199615cb0ee5874ac13761eeb0f0d87b6c3d561eb30b598322416b216d33b588c8d42f9a2733047892d54125e0a65058c988942d2a0be9065393d563af6157b056385f1c3a4e17410aac9a26418894b558f04882041852176104d685d343b6a2ca53f32535563fe67d990e9782a943e4a1e0904de87ecc3f723f290fa5832ac61120c891de687f94174a08650b4a824bc194e0b190ebd82b1c2f8e0a97056b85fccc44a09e90bf4855643c0609e30f5c551563f725054b22ac7ecc2d4e1ed738c285a52d0ab16270b93855e42f095055846290152c0ab0ac50e97501562f66471504978adeca2ca5d953c7287e34a72a0b65060587acc13761f4b3bf454e56546215bb0665833accd615d958600826f4d1d23b2d184487d2c3a561d1b04dd85acc2da678e50fc68824411f61f7b0fa385c9c3d2e58950ff29bd9464960ba50e97857442de20cb1062282264193217410f0182fa4df8a1e590f5787a0c149a30630ad7562562f660b650f39821ec18f60ccb0b6587bac410217113e6287944149a3dd10ad751c5614725165228a56c562f661e730fdd821ec2cf61f4b06658572c3a5609bb0f0d87aac2d6630893e0a51456bc2a1ff3248a88444fb8149158fc698454bdc95115ab4285ecac22b17b30b058302c58c55e15b20a824943c1217b30f39859ec2b961eab053285a54194e1d7b04c3821241392274cbe0ac782447e609f106449dac457e554158b318284ac82b17b33ef28a064fdca1e092d72856bcf7ca3b2d0fa5874ac3a3609bb04f887f942d6617c904829e092f7cb6ee505269f314bb8216cb0b4a85c6c174a1fe4bef2c5ecc102a7ee51048823ec2c4e17271c7496792f3cb3621055e56796137616b30b69987942af244e4b0f2c5a94422274e4bf72c7e348cc95ee5853197892ddcb2091047d87deca5ca5ae53f3251b962f6616632b3256b966f22084904b28c644c5e152e5849297f142d4a21113d32856bc99cb67a506005d39611d61f5905f08254289cb0b190bc25e396125e5e8518449ed94124a174d37b2874bc2d4a211127125bd96fb323b2d192587d2c13a21feb0fbc5ed962e9a1e092f32856bc6f22084904e48c64419120abd0b928325cbc4a1efb05318269c765a16950fa582e943a361fe4a8b2d3f14b4ca0ccd3f32c56bcbccb17b33d328598c3e4a56659c6c8544acccb7f4504de51996e7a27a658b3197892b4cb0c012ad297b6411f61f7b0fa39a19412ca084904c3875ec180e1e5104a887a4415725c710ba05a19618025fc52e5283294124a5e2505318598c2b5e5ba50ebd8301ccf4b1e5104a887a445ef55ba58bd98261c158e17c70424855642b2215b90f3987d8c9b4b1fbb19898244aab4b092f15bd97a1461125fc50bd992c94b94a0ba52d5282724109209870ebd8301c3ca209510b8882f84c70a1538ad52c7824191217b30b92978943fca0a631c748746ab94b0c0104de85a545b960ca70b5387a9c3af608fb057d855ec130e0a970fa38781c10921e5104a885a442e821fc10be089cc43cb20a050b418780a964b1e090bd987ecc124a08150b529789414c6324b048499b145b8a4e250f3985acc180e25650b69875ec3ec60ad70feb9a662bc4b151318cd823629c4b17b304a882f843eb208eb067587d2c19961fbb0f9d95902a44b17190b5c588962d2a16a7047d87d1c7c616c258b4187fe2984b1e0904dd88c4c3e9609d13b985e0962f661e730fdd821ec3e960ccb0e8d8546c18ca1fe4afe2df1143a5d6fc5b462826f29f8b1f8d33a2824bc56f650c5042482724998a15af0fd999b143d6a30630ec8877743ca20c070b038781c3af608fb057d8239c15ae0a17044b92514197a1f1d052e82fd42fe6158d0eb287eb4692966c58f049d114191217253e6285b2c15d60c7b0fac8552482c17cc58be5825ac2b321760a662c7824e88a0c890bf0856742e4a6e6120b05a3163e8e1e9712fd5c31653f61e58a862c261c3af60c072fa25fd1613d26cf0afa2c794412a2171105f09be12ae8b099117bd59d16bdb208fb0fbd97914e782) (ReplayFast.packedGroup 6 0x7ddd847d87d5abbbb1e2904245b776156a15e30ec65d7762e9264ccaaeec7eccfd322411372e5e77618021e5132b88bc8a93bb1d7b060395862a3bb0c630a89587769d020a090fa495864ddbb1fb30f038844415f60a8b1ce851b7610020ae32fc49fd042aaa21c0b96ec7ecca0ea4ead0bf985774197a0b5d0b0b8785c3af6177b04c38281c6c0158dd8abd8261c740148dd8600826f4180e16070ebd823ec2af60a970fa3859643cb21de90af49ed763c060a990ba05ad7611b20ad90fb482f84c6bb1e59175e82542fabb15310b0e93a02dabb09950aca85ed2eabb4bed0489555763d7a17b3058985c4c1566164b1a31525762c96715daf248544aa2bb08010f0485b6411b208e104ac5b976e48a1695211887a9c3d220afb23565e976162e3d813a8e5a97615a615b2a52ec2b5c2bae1d7b0f7d8301c162e178717205b1763e9616cb0bed822ec2a2609130fd191ac2b0bb1ebd302e87acc2d661f931d18581763d7a17c30ee187df2bf3b6f350efb5be762f661fe50f3982e4cbfd20cb30f02825e2b73b1e730bd95ae763af60b4729e85ce762f661fff2af69f5d43fe60b2505c987acc137615bb0edd85eec3e960ccb0b658572c2e960cab040d8226c11b6155b045d822acd0da090d2f8e97274199e1f37184490c7447e2164d1ee08544c14167b1cae4ec3004137a1fb305c887944180e1e070ebd82bec2f8e1567047382b5c3d4e0897110094472be3b0c6304ce8b4aa9e3b0a63056c8236419d23f610ff05ec76100217d10b7c878b415820b54a98ec24443c221da4a18ec2004462609f1261287744cca1751d858b8225c3af60afb04c38781c9631691d8baa87e741019711d858b85af2a23b17f33f0e8215490397e1d8fd985fcc2bba15650ef192074197a79350b4a876e4ffda1f750ec285b246929621da5f68ecb43e96173b04dd8284c3d660ba304c994072883b1fb30f2e82a2ce48a0848a40ec57743bc60b8ca80ec5694c069601d8f8e82cc46f5d7fed8600826f43ad20b690a9782e443ca2570904dc5efb62c0e5ed935f6c784412a14bed8f5e85ecc3ce61fbb063d87d2c2d9609bb041d9f9242d6555ed90c49cdc4f3d945ed84ce8242af3db0999257682edc111e15cf28f6df5d4164a0b930f59826ec2b761dbb0fa58332c2d9674450af58206c2e36436ca576c2004f2da0c810e9b8580416021e3715bd9f5d43f661ff305c987acc137615bb0edd82eec3e960ccb0b6587b2c2fb61fbb046d822ec3f962ba10bb082ed4a0ea4ead110085fcc2bba0cbd0f4e8f0c286db1e09184487f942f4a086504bc8322413a20cf8a2b6c77a43c05796d8486981b43d6a766d38468fc4ca3121fff0edd85b2c2ab608bb3d565d9b63ffe0b2505c987acc137615bb0edd87d2c199616cb0bed87eec12f6155b045d8a6842c9a0c6305098242c59420af511fd5a1b610021e090ea885d4419f1606d840087824a75a1d5105a885d443bee16f1057292eb417265bad8f5990a6419f14badb99a9ceb610a60cf8a9d6df6b4119e572d04d75f6b6a0ea220127569f5d4eb5b1fb30ff982c94172617f30f5985774137615bb065e87d2c19961e9d04bd8896c12154ead844b942b415f609912356c781c3ca17aad85098ec2c12256aad8fa3939d411f61d910b0387942855b1fb30ff982c94172617f30f59857742b760cbd066587a7412f64448a456c5f6c746279f4a856c2c5c112e1d7b057d8781c3ca209510ec88b2faae5b23f115bd59cb610020c0104de970b418d21d690e9b87fdc115e16af0bb78ab84a7a21d6d0a8e87fb4168e17470fa3826bc2f5e1d7b0bbd823ec2c96082304c38249c2c0e1e5104a88764410921749066487844fea21daf059798544655e1545056098b32b85b0c0104de9e3343d2a17950fca82edc111e0aaf0acf824fc2e7e0c410b7e877f48d82151f0b258551410a65bcd04ef8208c15da6bccade6c547480416bcd8400878243d6609bb0add876ec3e960ccb0b6585d2c195615eb0b6d8776c3f76081b0b8d825e4765a0b2528da833e42da208310fe893a043b020c890a8e87fb4996a09df0bef828d4135a1dcd20b058b3610a61eb304dd856ec3e960ccb0af58206ce41964cd846491aa412a178cda83a991d444021d6d0e8e854743fda161d3dda875e4e6ea700d0ff99da342b86578d29a685cbc133e08df0b259f232a69b08010f0487af42f66678d0ebe82df4162617130f898224c2dee154f0adf82dfc2c96154535ba826ec2b760bbb0fa58332c3d96174b0655856ac2db6081b0fe58766cf09a08f9057c82b9416ca1d2504189d23419121d810fe4828d43b59784d840087da43f32089919b79b23414fe0a4d052a85ed418ea0a35056082d82af1b15452aba59e362c9608010f5e92e34e31a7c8ca5c6c20043d7a09950aca8340411021edf0aa28214c3d660bbb0f6587f2c3b360b610fda5a63610021ebd38c6c29a42cd21e6904b4854dc2fee1f010b3e99212ed1b0c010f2c859641132336f1277948343f821e511c738764419924170be46dd434c11a4b74b646d1dd42ce23aa2ba46c20043c1208310fe88760419121f1105d8858a2e11b17b30fc98c2cac11b1e090bd982f142f8a1fc5041285adc2e12179f052f8551410a61ed30f599d8d413761f690fa589cc43cb2351d0481997d2ea1b490d0aa285acc8a1b1dbb0b6585eac2e364db4a486dabd4821a1d8f0aa29d832821b1545230693834aeea79f4a706c5a3cec1b4735399a8214ce419460dae0685a3c8e6a1f93399a9c83612f22ab2a906c30043cb216590fe088402b81b0a5304aa8218c6fae17b2aa06c254466de0c070b38826443af615fb114f5c0363f6617f30f3285774a7ea089919b7893bc8eea1e510ec8908c4597e0cc90ebd8585c162e4440a9fac26f43f32165904c1997d43c662051342a823ec186d65f584de85f8ccde979f58f5e826f42fc617db0a9d87df459420c43061a8750c2c321f990b2c8260ccdeb1e030b9182a5c3af61596b57ac7ecc3ed21f990f2c822642b86336f1277879443b22))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5115053b87acc3e960ccd0edd85f6c3f7616cb045d8a684b93a1f36b609c23942e8a0b450aa282d8417960ccb0635833ace3c548138f5e9a40cfa067a7d0489831d410ea08bb052a87f543c8616cb053b85d343b765075275685accf9c65584b1f1c7af483c651e30fbe85f6c3e96086b047585cec12266d63047282d142a8a71e38f7487d62a3c77e7d04aa8ed4a83c756e30a89822ec2d9617cb31719908aadc708630f5e87df42fb61f4b0ee585cec12266d633171c5d14168a0b60be71c5d142a8a7bb50f1b5338e180209bd21e185e543f2a093f0a9f87cfc188216fd0efe8592c8746766328b19a18c2e9a556311f896ec42b9e08630f5e87df42fb61f4b0b9d8244c3ec64d630f229b58ea22a4beca6b1dbad4ce5a1eeeaab1c7af4159609cb0b658572c18f60a3b325e87df2a2c7630330b1c7af42a263b530b9d87d2c2fb62230bb31c7af42b7a5a6321819adf4e2f95a63b4319c20c2a3e44630f5e85ecc2e960acb3abe87d2c2d960a4304dd831eca979446391f88573c2e9a46c0b431dadf42a26173b0f9d822ec3e960ccb0b65832ac2b56179b0ead8776c2fb6153b0fdd8236c3c76097b0acd876ecd3f943a3ab9e91a8c11c61fd53d3e9d5f4122608750b9d87cecc1061f4b0665832ac2b56179b0ead8776c2fb6153b0fdd8236c3c76097b34fe51a8ec046472339249828c2a26173b0f9d822ec3e960ccb0b65832ac2b56179b0ead8776c2fb6153b0fdd8236c3c76097b0acd9a7f2c14717b33211855142a3e775106668777ca67a67238631879ca8e4708010f5e856d4106a17d52b119e9f4eafa09130ec085cec3e760cc10fa58332c195615ab0bcd8756c3bb617db0a9d87eec11b61e3b04bd85b343efa69fd0681858b2ac47080106869108c3b0208c13211879142a8a56bd0a8f9dd442a260ccd0f9d8777c19960c5b0afa5908eab7a4bbca211c5ecc2e960acb35be87d2c2d966003150c5808edf8617d533e19cf0cd6f96fc38f5e8d7ec10ea7e7d275e59f0e100208350bea87604e78615551da95cf0ead7a69030f2292ef287871ebd0bd99390c3e4608a3065182a8c2d46096f05ff821f42c26164b0b9d87cec11761f4b066585b2c2e960a2b053585bac2bd6161b064d833ac12d6159b0edd95e34193e1e7933a1831d410ea7743040085d349a867f432461832843d420b38a461c20043b0220c505e08e6043a317f438f22986242f4a2761049a5dd0e100208351e9159d0e10025bb12ea198d0c2e421d81046082b0419b16343840085ed42d8278bcaea1c5d348a864d438ff7972742d4a654385329b9728a87080130a185ed42d821d810a9082c8416716143840085c84126a20c530c4874629c8708010f5e8592cbffa0ba331818f0343f76087b063d829ec3e960ccb0b6587b2c1056086b047587a6c3eb6173b04dd87b6c1596175b041d87dac122623f12dd898e0c3efa55bd05818340c3c8a17b50f9985c84b6fa1d813e5e83304ba9163838400830043d7a17b30fd9856f4c10670830b218290c19c617b50b5987ccc18aa16c104c98202c179a1d810f74995f412421d213581876b417c21fe106249dad42e9a09511a8b8301c2c0e1f730479825cc3af608fb1088855ec3e8e7bb50ba08a4c4199d70838aa28298cd7796083840087f5411c67a7d048985ed42e7616c10fa59e2f42f363ba0ad81d3ab42d796b03a5f68fc4c11ca09590fac58c0efcfa4303b4819b80afa071ebd0bd98590c148608750f398766c10161ecb05dd87ccad2071fbb063d87d2c2d961e9b0b9d820ecbe7a0912b701c7af42f666203043a87a6c3b367a7d0fa587b2c2fb60bbb2d7e87df2c40708010f5e9900c2c6a16433d3e9d5f47a460c74b201c7af43efa17db0fa587a6c137670312dce9800ea22a1e452b5e5fff6129a2326affec7af4d6fa15130b9d87cec11761f4b066585b2c195615ab0bcd8756c3bb617db0a9d87eec11b61e3b04bd8566c3b7669fd063a9c5f4446169fd840087af42f6670fd0bda829542aaa095505ba876043efa15210e9082c84e5fa5afd8521879cc3b261f32b97ec78242f661fff0ea19e2f43da61e7324ae823743b2609e50bb282394121616290ece83222e1fb08010f5e85ecc2b6a17210ec08330415823fc30fbe830d42d9a4eb50f3956df6195a16ccb5bec5d2c15961f4b0b6585cecf5621512bebec334c47a15d7d933a832f2dafb174d275682af2eafb174b3b3e82b2acafb0c63052a85ed4fd7a7a7cb4bec75ec3c223420b8bec20046bf63b530b1a8f48afcfb1ebd0bd182c0ce97a0c74bb3ec7d2c2d96173b063d989f2f4fb1e9b0acd87d2c2d961fbb045d989f6a2a20912a13ec20043f4616550b0985ed41a1a17210afa823043b01787d84a88301c140e1e070ebd85dec15f60987056b8211c16ce08970f06832f42d7a1ddd04968debc10916bbd926c9d572977b1ebd0bd9879cca22a1f4b0bed9ecd43efa1eb313188f702ab7b1ebd0fdd831ec3e9616cb0b9d826ec107631c90a89586f66682305105045faf63d7a17b30b21986629d7b1f7d171887a6aad7b1ebd0bd99f2f43efa1fdb041d8332c2d9616bb063d8774ca9797cbd8f5e85e8c1a0627330f995d2f65c3217b2aa5ec94243e6564bd8bd985e8c3ce578bd84008244c2e761f4b0ba58596c3b0215210b865fcf62c520c88af9ec7af418ea6fd1043a5dcf62c860912ab9ec26ec3b761f4b0b6585f6c3f7608bb389e8244aa67b1ebd0fdd831ec3e9616cb0b9d820ec7921753d84de87ecc192616930e965e4f61802090705a38ab041161713d8f5e85ecc11c61e731ee087df2bc7b16590af482e842e81763d847d87d1ca7a1663d8bd0876328c7b09bd2e1e87ecab47b1757261e8a242947b0c010fbd82a1c14121609043889702b87b0c930549856ca987b1f57066b823ec3df61f170f4382af42a520a08a41ed47743ce5703d9de087962a07b32c10b04580f62e920ac90b0485af463c20a86a7eecc3d4754977dd860087944cae2174104588268410116bdd86038781c3af60afb04c38225cf3c9) (ReplayFast.packedGroup 6 0x225b34fe50cae137a17b30fd987ffc3d261ef70eff9a4ac2a3a1dbf2c95cea14bff9692ba8e587b4c2efe097105048d39c3f097e2b8f5e826f43f661fff221585a4c3de61dff3a159ca2c3da6177f04b882824110e1d7b0bf385b743cd96c2b84f4832943ff1742b8a8e87474d0161dbea215d4b2cad961fff30f99872c16ee1ebd0bd987ffca3960a430f2187b4c12267a7d04bf879cc2e761f3b045d820743e960ccb0b6585afc195615ab0bcd8756c3bb617db0a9d8236c3c76097b0edd821d414c669fca8e5dca2c3d7961cb8f5e85ecc2a3a1fed0e8e9a02c95960cbeab65c7af42f661fff0fbf87fb43cfe4acb8f699efcc3ce552cb8fd987ffcc196089d064e821bc3efe08bd0f8b823ec150e0a0904b88fa043cfe1f1f0aa29aecac1970c0104de9b52c3ad217692ba553d2e19121fa518c055d2efa96097135a585ebaf69717f335ce82b5ad6976bb30aa282cbca7a2228121a5c2a9485a17d4b85048d39c10896d4b84de87ffc16666a8b05bb987ccb0960a09044382a1c2d0e1d7b047d82bec2af609870e9382a5c15ae16a704639112cd4960c4327055a92e137a1fff321191e2c2a8a0849044f859943f0a0c450b4a87be4193270c4a225c7ffcfb1616beac25c7ffc18e2097104bf87b4cd7661545044f8fa0411f61d870b5387b5c1092478b8bd987ecc3ffe64230aa28227c154a16950f3299bcafb171ebd0bd9879cc14c615130b9d87cec11761f4b066585b2c195615ab0bcd8756c3bb617db0a9d8236c3c76097b0acd876ec3efa1e4334fe821d2d5171ebd3c459ca2e3efa17db0fa585cecf9173c0d0a895722e11f616a70f6b8febae9171e5d0ea68fb82c9170ca504f485fe2f1170c4334455622e3fd21740b445da02c137a17b30f69879cc3fe65a0b34859dc2ce2160a08bb85c3004a6161671063885d0418420c311fa89bf12e6170c2137e254c2e3f66157b0fbd875ec11f60ca70ec387b5c2fe60c710f32821243e921694b485c26f42c12710b844385a1c3af60afb0abd82a5c118e4e0b8f01830043a461e590b2c87fa442015a0b8fd9832fc12e20a09044382a1c3af608fb0bf382b5c3e2e17f30f6e87994157a156d04469e4d2d0171eb53cc95202e11f61f7b2b0c5402e77821658b005c7ecc2d4e1f170f6b85a5457c208bcbbf9c301c91ba1d7b054b8ef02f7e71f7d3c4285f6ad7e716093b7982822e7e709a10438821242e920850bef9c26f4110e1e870ebd87bec152e0cd73a59517ce137a157b0b7d875ec3df6175704cb9d2cac3e71ebd04e59d5f42b960a433b1853bce18e25372bb79c30043ce24b72b379cb9843ce546f38fd98582414120931061882124125215290b4a822f4b9e70a8b05ae5b3ce3d7a1fbb063d87d2c2d96173b041d9f924122568f385668b30291e708cd3c345c3ce3eae5cb30511876ca81e70c01056b87b5c2bae1d7b047d87bec110e1f7b0bc38582414124b738ba0829c4a6e70c31042458dce3f061e02a1b9c30042eae08d7066b875ec15f61efb0abd82a5c118e1e870ba09c0f418421608a8b9c20043c121fff0ea882d442ea21f510ffb85e3c109e164f0ea7878042e0252d30b479a1cccf660a450f5e9e1ccc8460a430489822ec2d961dbb22295e1cebca634630b595a1ce17da151d0ec7877dc2e8a6bbd35d9979242d6615130add89f44f3a567b3b9d992ecc44017bb38aa28fa043c1d6bb38f699908a97671d4d283a5cece3d7a78b3048985cec11761f4b0b6585b6c2fb61dbb0fbe9cacca3661df70ba285aca93670acd38d9c23ec668151b38ea69974c18021dad0ad682f542eba0abd141087c5c2c1208fb0b338bd0414421674b959d0acc3a9a1ed332e950ace3bee17452f24572ce137a1e970fab9d2ce3c061db30b41856ca89671d7b054b5e2ce3d7a17b30fb191ccc14861f7d0bed820ec3e9616cb0fad85cec18f661530a8959cce166a1740a399d40cc2a265e330ea687af42f667e330fbe8310c2c861e73043d8332c3db61dad0ec785b742a6a5c33055e82c5c3af61567047387dd413197e339b8985ecabc671ebd06318263c3e9a7a330fbe908cc2fb57a338f5e8310c2c865c330ec7876b42db642338fa587d6cf3a55c3384de85b742a6a0abd058b87c5c3af608fb054b8599c3c061f550b3a540ce3d7a17b30fd985cec3e9616db0bed87eec3efa2ca10b218283c3ce61dad0ea687fcc3b1e0a650b6e82af4162e1d7b056b9e4d4126617f2b2e9c763c8ba716dd28e95e74e95a617b2ace9c7c142eca1704a4e9c5f9ce3a71d7b04435474eba6a16dd1a93879c414e27a39042453b4e137a703d1de087e0c176546d38b6e9b5f2f5a731e1045e56b4e94ba4ead2ac252b4e1416080b051654b4e2f664a532f299554c99a66d9335de5334e2f6617450efb9634c13761f4b1e2d5634e2f666b53040585ccc3ce61ebd0fdd821ec3e960ccb0b9d87b6c1226164332be876b4af26098eb5a9c7af42f661f3305218244c2e761f3b0fa58332c3f7608db20a95554e3d7a17b30fbe85f6c10761f4b0b6587d6c18f661539ab29054e3ce60a0b05165794e148a17b335de9845410161eb30add8332c10360cf9319a5294e3d7a15130b9d822ec3e9616cb0bed85f2c3b761f7d34298291488a71eb335de82e4cce696853a9c985d14168a15450efb8783c16c235fb061a8763c3fda2d40abc9dfff43b1d679384318544c3e760ccb046d825545a8d7393b21194e4e3d7a17b30ade9aef492ba6d9384058282c3d6615bb06658236c145979938f5e87eccee260c25051285894195e0b9f0baf87d7c2dbe16950b258329c2d4e1d7b047d8749c152e1f4721499908c2b7a5892a149c26f42e8a1545204987b3c3c3e1e0319cb832642ce20b84ac49c26f418861e0320499424ed77a0a6324ae5024e2e8a15450f678787c45f63396bb89c20043c121ebd26718238415c21d3705db87ddc11ee1ef70b0082c042c9663e30ade9044c2a261f3b045d8332c2d960ceb0edd9844c11ca0ad8b089ca8c4d77941138bd99204cd8266bbd0ff98318c1016)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4087846682542fe0f1fff2983918143dfe15ff06378257c187e089f0b5f87ee4b20e0aed248354c1e3ffe41070f7f857fc18de095f061f825fc113e16bf0fdc9a41cb20f1f8d2dcd5a41e16da49078f5e85514c84615bd28495041e2bba08bcbf03c5514df355e07840087af414d216690f34825a42fee166f0f80859f4fa314a0785d7832fc14be0b7f0ec79a02af80f4dbb32fd9d7ec880e7407b20382bb4197d6407847692dc2880f7ffb046485824110e0a870ebd823ec15ae16a723fd5ffee3a9a5a1b0b5e85a54162e1d7b056b9efea8ff716953dfddb7ec2c120c3131fd52fee2aea16750f4187752c7f71fb317a08799411f6791ab6fdc7534bc354dfb8bb6855faebf71fff0bb6825facbf747bb26bd825c4a3f559fb8a9a829b2d3f717b30f398fc4c9b4951fb8fd982824110e0c87054385a1c3af6177b047d82bec2dce17e704fd82f5c2d4e1f1704638799c2d2a70fb2c7d923ec3f6609730fc59802c3cda0c5d0f66563ee3f661d8b247ddc6ec2fe570fb8fff99eecdef6153504b697dee2b9a1eccb7bdc7ecc3b1617f33cbd830c4faf6153504de9cdecf8f54b7b8aac826e2e6f709bd0b6a8788413060974bebdc30043f8209850fcc535ee15ae40f30ebd879c48af7088705045e5ee180209bd04b882824110e0c870b43875ec2ef60afb0abd857ec2dce17e70ef38799c2e821f352e3d859b43d9a163104ae961ecf8f715330f01571ee137a153304c28780c10c20a8d0b3a87a0c2ae9587b9c388754c3e59487b8f5e85ecc162617130459501ee3c1217b305e287f14e75a161ebbddc2bb42b7d57bb857685e7acf770aed0b5f51eee152e1e9704cb875ec11f61efb04438761c2df66bf2beddc30042e824373395d536eead767ddabaddc230c108955bb8ea6856facb77157b0b7d875ec3df60b470bab972eae3771e5d3b68546ee156a79d8b0ddc300419f608c70ba082a642cb14ebb8fa387a5ca67556bbb65d85a548d770ca70b53875ec11f60a97399d5caee2af616fb0ebd87bec168e5cbb84cb9ef6ad9770c01301d830c4146208c90b1885d24ee760a9704cb875ec3df60c07044385bec8e755f3b8fd987e2c2f16178cbb9ddc4ecc6760c332d9d51cee2e8220d1042856cee77820c01329d876cae6771f47299dc7d5cf7b5633b84de8780c2ca6553b1a3085a2ccd3617d6aa9dc3004ca771757066b875ec3df6157b0f438ed02e277483b0600826f43f661d8b361d823f4d83608fb0b038214484760a0904d085d042af61d7b0b2b85d5cd4b9423b8f4398f6c3df60cd6b61dc3004b9667df322f9823ec141217410b038268410a1483b8fd985fcccd361ed6b01dc5824807708870b4387a1c3af60afb0f7d82a5c118e0cd73dedc26f477824ed30ed9859643d861e02b1edc7ecc3b1627a0beedc200418021ebd04de87ffce736160904438321c150e16870ebd85dec11f60afb0abd82a5c15ae09270b0385a9c118e169538ad87b9411ca15452c9487bfc2bfe0b770427831bc12be0c3f044f829942fde745b2b1894d6c3ed217e905f48780c2e820c43064c824843efa16591ef98218c3c4615130b5f87cecc2c60ccb0460833ac2db1535b8fcc822142ff1435b840087af414d216690f34825a42a6e17f70b97859bc3e02167d293c9f462e2b708010f5e87ffce4b60a690b34879a412d215370bfb85cbc18de166f0eb787c042cfa6584b92dc7ffce0b61eff0aff8257c187e1fb92a2d9d16e3f1a679aaa2dc7af43f661e650bf987fccd77a15bd32115c16e2e9a5e1aa82dc544c2bea3a530f9d5fe6e17261f9335de5be6e3d6616b30fc999faaaf3708d50ba059e6e12a21e5104c88b2fab7371fff05269afb43f7d739b8fff85b4418620a310ba49746c3dfe15ff06378257c187e089f0aa28214c3d6615bb0edd8332c2d9608db0aed822ec8d361f8d04a88581ccd3708fb17a051a6e3ffe629b0fdc8544c64c63dc10fd19a0c2c5371fb938418544af9371ebd0bd987ffc16261f130449821cc3d6615bb0edd8332c2d96081b046d8576c11760cf90b16828b419ca179d057a87bd42a25471b8665831aaf6371e090bd982f143f8a161f042996eb2c6377993045f9792459215d1b8ba69d772da37160705e385a9c10a20bd9065c85a52f237748b0bf95646ea36a0bacb48dc748c6b75491b8aa28fa043a3d511b8fd987c5c3dae21e1045e5786e3f66088705438a0843af608fb0fc582b5c81095a1b8b538269c11f61efb05438325ca079421b8fa485b248ae15c1b8eea859d2d8370a8704ab87d5c2c124deb0ad95106e18a645ecbc0dc782414c615130b9d87cec3e960ccb0655825ec19126feb8ece8242a9fd7157b04c392324109167eb84de87ecc3ffe16d30f629b3ccead617fd0401857cc11ee09ff30f99d7aa9bd7163105695d7aebad60b3320f59a02c137e51cb0f69875fc12e20a0924d982a1a83d708010600878243d7a17b30f0a9472c148609430f698244c3afe1e730b9d87cec12e21f4b066582824195616eb0635833ac12f608870ebd855ec144e1d27062287e142af21d790f928298c92ba17650b9982d1416320899040f85d043e721f410ec087ba43e2216d91fb083222bad717b30a8e964ac137d756bbf15878543a2a432b0fd9987ccecd60c9d054e95b2ca3961ed30f3f825c4141249d30f365d9ae180209bd0fff909ac3ad217690537888042dae177b059385e1284d77aab3a359a6ac44016c6ba464828c41091746b8f5e9ca2c180209bd0bd987ecc3ffe0c430f69825fc3ce609710ff982824110e0c870ebd85dec2af60a270e9385b9c2fce0a97056b8249c3f0a0c450f0185fcc2af21e8b0f36855b43d9a1fa10fa9854c4cda169ab856b87b5c2bae1d7b047d87bec110e17873755c582414124ef317a055aae1802703d1de0978f2f5571ebd0bd99472c14861e430f698244cf4fa1e730b9d87cec11761f4b066585b2c195615ab0bcd8756c3bb617db0a9d8236c3c76097b0edd9ecac2a3a1fed065f879dc14c65ffcbd95c7ffc16ee097f040e85afc10ea) (ReplayFast.packedGroup 6 0x1d7b047d8319cdf8a1d4d291bda0dc1379623784de940dc3e2a0c95110082b5c3dae1d7b047d8319cdf8a2c33341bd5c5c3a4608430eba540de2cf22c33252e9a3cc11f655d735eb9c75cdf8a57170bb885d142fd249d6b5ebc2914866a7f9b0f59876ec2d9608bb27568544c10c642ad35de5575ef3ae1ec50f76878daf3af1eed38eb5675e11c61fd50b865275ee73a0cb6b8ebd7b5c3c6d51d78f929cb9c14c65604bf6bdb65c2c115ed7a12391d1addaf5d97110053b5ed82e0abcbb6bc559c11ce1f7505c651b5e3af61d67050656b5e10ea0c750af8827c43b8216a10ec050b5e2a26091304318b282d9af174d266bc2af42bba1ddd326bd055c109144d78ed99c35c176558d78ed99fd5c176548d78b31827d2e1af09bd0fd985f4c10666766bfabc26f43f6615530f298780c17a617f2b3abcf3049d754757a75d823ec45815b578f0485f6c10761f4b0b658746c2d5630891f855755e159a09deb6abc30842e814d57a5b385962eaaf0c010b089155acaaf17d1057c5155eda3608510af492912d2af17190f8c90d9ae2af162d0af89d61411b54157b04287ecafcaf75dd27405795e2fc61f470ecb9ec42ecaf1d8704138212412ca15910adc5695e2eae0cd70ebd87bec2af609870f439afcaf8af4d7b11005715e2df632bf0f015315e137a1f470f4b915b43f314457bbf98304410a15857bbf982142d0af6c6b0b045215e1342663cb82bc77743b2235271410821c42c120c010ba682af4436608970ba082bec2f821e07062852e5e130e1d870ebd823ec168e17573acb5765e2e9a5074b6cbd28f42c620848bacbc7a5cf7b55597853282e12cb2f1fb93ccb5165ef66a1eb2bccbc7af4dd2e1df7268b97a5c192a6197a8b9856f42e8a6422af4bd0a5cc52d6e978f5e9ca5c18960c951100945cc3dae15bd047d9eeccc8457297a14b8592cc52f167928b950a5e120665170ba69e25c11f6164b39c99eecc892f17450efb5e25e3b0e1f170f6b8fb84157a1e9d360b8263c3f461d55061687d6cb5a208daab8bc3004137a1f7b0fa38599c3d2e1e033db88788c2aea08b504e185d042c420a58a68bc5794fbcd75178578827943de165178fc69e85c3bee51170b478592c2e8a7e16a88bc2934131e16792d695f85e137a5c17047d8599c3d2e1e033db883154ebcd7a178bb89305c2d1e164b2e0b823ec2cce7bb33cf39d79ab82f167934795b05ef5ce1fb2a60bc2934131e54178b3c9091cc94d44178424821c42e815817845a85d02d02f1fff056e826b2e02f1ed3061a876b2c02f7db134d89979c2c120a09047d8761c3e2e3ee1055e823242a520848b5f3c298cbc920a12b9f3c5cd43e6a1e030b6a85d02fbcf17e528a887eec55065f9cbaf3c5e4c95ce1eb2b2f3c7a5c3eae64e6bcf3c26f418aa1d553db88263c3c0661e78fd982a5c3d2e1d7b047d82c5c3b0e1ed71f7082af4f5cf165d052e8878410914ae790188b51ae5cf0a63056c54b9e3c0616d5339950b9e2f6616730fbb8293c744e79d118445539e67e26930b273c26f4c1ce70f305d9855d43aea16c30bc18780ac1cf653104de5039e3d7a16b30f5987b4c7b114f678400831843cc21d80b3b3c780c2ca617f2bdb3cbf44b3a55b678bb687bb42f9d4b678600826f41932089921b3d622c3c057d6784de82fa42fd261bb0f015d59e8e8e79670fc69531c412179678b2585734c4cd6967840087af42f6609950aca8267c2c7e1edf0bda87a6c2b361d9b0fa585b2c3d961fbb045d82eecbe0972678fd587c6c9b696267840087af42f667ec729d3875f416fa0b130b8987c4c2dee15bf3bdd87ccc137615bb05dd87d2c19961ecb0ba58236c3b3664a7053f829542c5a17b5063a85c8419821d80a9d3c20043d7a652724d3829a42cd21e6904b4854dc2e5e166f0f80859f4b8526584a4d3c7ee4bd4d71a79e0087e62a34f17b30f599617417263712af53c20043d7a17b323939bc9ce80e54a704ca856542c7e1edf0bda979243d361d9b0a8987d2c3d961fbb05dd8d422a94f48a73253c3334412261bd27408f744901548a7bb8987afc117e5e49318d8544cbe4f0c6335de5bc9e8ba67b270ebd8221c12e20a08a393d5eec964d7b2784c38291cfb8e0848a593c5d34412261bd2740823ec2da21f7b05439ec6cac3230f527f55949e3dca154524939d89ce24e161ea493d17e4948d71279f40823ec3b0e16a7048b882441092166539e35d89e10021ebd2013826542b2a0b950b1f822043dbe091f05768fa04450217b5047d9e9f43b0e1647104887d8c10927dc704e48599417be60c72c7885bba804f49c7047d8761c2c8e16a7048b8824410927dc73a039dc4c2cca1d1f39e3c5a542d4a511b04a69891afb8f0a7104ee82824110e1d7b0b7385f9c3d9a166d0646859942e5149c7854382824838e09713a035071eee26491abf63c20043c121e8104c08754416a217510fa887c24149e154f0f0085c042d1e0aed366387b94cf2652d2b663c7ee4e7254cc785669a3cca98f4e8130de823ec3ef60a872b0c98774180e7af114485831e16321f991260823ec3d8e08270b5387ae451621694a3a3c7534412208fb0fbd82a1c174e16670b04828249a8e514730a35b51e2eda5e48a6a3c300412624a3d0ba0821242f4209870b3a875ec2a5a711ca8a3dc114dd55614786009cc2c180209bd0ba085e8497f576479d138327c9bf60853132a5e91e18c6090aad23c7d2c2a761d42a523c54dc2e5e164b2f035891eb9e61fb2a123c2a241892164b2a235b11e137a0a8305c187962a88f1fb33e0387d242d920aa50ad2833242c120887064382a1c2d0e1d7b0bbd823ec15f6157b0b7385f9c152e0ad704fd8581c3e2e1e670bf99fc1c3f72745b32c397a1c3ffe6e8704af5961e3ffe15ff0b4f9086c8c0a1f4d05bf829fc2cc615450bb695572bd0f4e873743c753484354e878fff87bfc109e0c6f061f8227c3d7a154526439be6cc8461dbb0ade85b2cd77a08bb33205321eebf617dd0a9a97dec180209bd0536859b42c661e710f019cdec2e81))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb0b3393fbac83f1fb30aa58792c2fe5581f8fbd886cc11f61d870f6b9b05c7dc1401f86629baaaffdf16c5342b57fbe137a691b27f7c3004137a1d750aba87d5411aa5befac0b8780ad7df1f7b10d9823ec3bba1d8736379d22c10915defbf778577adbdf1d870f8b87b5c9dae3ee0b2f7c59e483de3089065587d2c10b648d70f4e987be2e9a5b02a0f7d73bc139d7eef8b3c95dbc139e09992e77875b42a3a1d1d0ff6858743dbe0bdf0b258208c94de4b8d38cc9a73ab9df0c0137b787b7cbede4ebb367b91aec972e08fb0504858242c0e09170f8b91bcce7e67dbaafb7c208ceedd6f6f85669f95c998d776faf6b9c4daaedf4b6f0f6f8592c2dda5b6f8ba28208cd2cd4b6f8f5a82b342c9617450f76929bc9d5a556f055e85b74cadd556f85f6995be17be166338ae8308c765a1f4b0ee585d842f661d2b05d58746c10b615f104f89235c3d623019255a5e9be11f65a6f8b339a9bea46e6fc4a537c26743b26426f1467820b284df0c6304ce827d2b8df151d0f6f5b1bec9a21fb2a637d055c4121746f8fd49805aa8df1d872f07591be9ece1d9905cc8200413e215f10550857043b01606f840087af414d25234afd7c20043d7a63af04ca85654133e0c750f4d87d2c3f7651510fdc8598c6bf563afb8d785cbc935d7daf84f48f8c2bb5f55af0ba287d3c86b66184aad7d9614a46a1f4ea2d7c3004137a768f24c785d02935f1fb92ee85c6be3ffe7eaf04278257cc21d7eaf8f0485ecc133272cf0ee285f14104a09b70a8782c3c115e159f0f2f82d7c19be17090434859e43f727fcf22978592c9a5e174d36979dcbc2d9e1ec52ecb88804e26e161d0ff6920c4ce5e1545115f5dcbe2e8a5af73397c7af43d36159b0ecd87d2c2d961ecb0bed822ec17761f7d176c8244ada5f16551ee9534be3d7a4cf70f4d9b1742b35452f85a582714805e5af70f4d8566c3b361f4b0b6587b2c2e9608bb0f958f45c2bca17e504f89d0bc19de08010ba682e44a4621e510ec08581c2b6208fb3c478297ae85f08010f4d8766c3e961ecb0ba585bac3e5609f11bbd948c43b01402fae4785b3aff9f1ebd05998592cbb9e23f10ba285d2c13961f4b0ae585cec13760a3b0a898244c2d661fa33f245773e2d9e1ec530e7855142c3e49cf0b0e87fb4121a69cf8ba68d7fa939f71371f409473ea5a22200b0e7dab3c3e9672670f65832ec2a2609130fd187d8c6a3a174d375a833bad59f0bab0e8d936d2e59f08010f049953c2aa21d510fa8858dc3fee1d0f044785e3c2c9e1d4f0f0085c04de9e1771268b821a42cf21fb930cb87af2de9f1df70fd487b143d7a65970ff68592c851e1d8f052a831d42f6a0b61061a8772c17961f4b066585f6c11b6628eb2a7db93cc21d454f8400859543caa7d3116509143c2a3215210f9c5053e100217b538279416adc9f08012c4782f94a2a258f70fdd821ec18f60a7b11f887d2c199616cb0f6587a6c10b6173b0f2d820ec3f36604f0bba8598c14aa15f50bda9c13e1182172122875813e10021ebd213e87df43faa08e30bda8584c3caa0cf5228785484b3ad6b8f86038581c3af608fb04c382a1cfdad7d8f8b0e87cf4162e1f17044b9563e3af608fb057d855ec150e1e07270c5263e2e321e91262b8596416861db8bf47c5cec2eea1f4b0bcd53a3e194a6664bb47c57a418220c38b347c2fa46e01468f8600825443ca2169104d0821242e921ff0b147cb51c3ef9428fa87b87b94aeed5c8f85a5874749d7646bb25cb996ecf41e55f6bc47c5fb49d75588f852a87ee42cc658f7287b8544c2f6a173b0f9d87d2c19961d5b0bed87eec11b61e3b387e56c3e77a6158cb587c3004d2ae09bcb987c5d0c2f09530f84de85f8c13d217d90eb19a43c2b0617471ad09b0aaca1f1fa32f935143e10020b61379887602d21f17e336238758ae21f15e9060882f62c21f1fb937fb5043e2c3a7ed6bf07cecec180d5e0f8f8b9b35adc1f16dd0b365383e14aa79f7063a5583e3f660c25051285a52f41f1fb3044e8327410de083f067f85bfc117a1f172e07c23ec9d756c0f84f89e03c2be1740f84288d0449d75640f8fa182182881f0b192acb5e03e10021e0904e8877444bb1700fa75d996ec972e75f6a007c20043c1215b11f8c5bfde10021ebd2c7b937dca2a21fbb063d87d2c2d961e9b041d831d410ea16550f2a87df42c6a1d80a6fbd43dcb5ed75f7a35d957de11f609170f8b9dbdaf3ef08010f0487a6c3b361f4b0f6585d2c19561f2b04f8857c4a46235d8bb7bc3004d9ee4247050491bcc882d5af7852a831d2d5ef1e9b0acd9e9f43e9616cb0bed87eec1176713cb67bc747480754cf7840087af418ea08750b2a87954eaed58f7b5be8318c6c3148f7850e8ef04b1ad50f78bd987a6c2b367f778fa585b2c3f7608bb241e5ddde2caa1f7cabbbc7a6c2b361d9b0fa585b2c3d961fbb045d82eec2d6645970f5e85ecc1486672306095d5de106a6576aabbd091ceacd65778fea8bb028aef1d7b0f7d82d1c132e703ca4bbc30043ef61f470f4b85d042bd2703caf3bc3004bf6e15650b4a87a94109215910eee85ca410a244570aec89ac2a4ef08010f0487ffc19020a810b4087d8411c20ae10444828dc3a6e1eb705db855dc16ee08f70f7b87ee48f6d7fb78bb0857c2bf6f1fb30bf999154134a09653aab821228f6f08690b259f4dcae6e1d6d20db821dc2a3a0bed0f1b879dc2e8a5e4935d985acc5866091304dd87d8c3e9617db0fdd8a684dd6a1f36a0dbc2314ddae680b0ba691adc2e761f4b28eb8ecb28d6f1513048982e8c3ec642b70f9b8218cac622ca0a15bc26f417221e5106038281cefe61d7b0bbd82b1c2f8e0a9705eb8598c2ab20a770adc826e4102a1f192aee8780c2ca627b4ab9bdb8dc3d6a63370f8a87b143c6e09ed2ecb85d34d7ad6337a89b9e4dc3c6d7d37843c87cdca3ae3b2d0fa59a7ec2e7608630a895e4de2cf20b332ecb88804e26f42473cb3544de2cf26ed72f1b827b4ee255e378b3c91d5adc6f6237043b538de3e2a0c95110082b5c3dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab10ecc83224cba21e6af5c0c5d047b020c06e5c0c7dec3e8e1e97381e8ef04d61e1658f1c0c597414ba08490bf98259462e22ab11d52676062dba0cbd0b2eb360640c60848c6c0c200415b209c1046c756062e960acb0fa585b2c3a5616ab26ff7e60612a21e516cc0c26448ee99981d8c0829349c1e7eaf0bf28779485cdb181843fb86052d0191818bf689883c30308010f0485f94a2a21fbb063d859ec3e9616cb0ae5874ac15961eab1cd46da0677824d57381e65a07f602098f053bb1a063f728681840087825f9021eb34d40c26ec2f7623130fa58572c17a215d10ba5832ac11561d8106448c224f5a1fc818400878243b26179325f68a1a46c0a2d6317848c6a46df1d4818626be204febde481862685f54d5ee0874c240d003c13e1f881862695cf37103908104dd85eec46261f4b0ae585d2c195608ab20078c3e321031eb30b5987b4ce26a286918448f56c4e31df018bd9a4c043d660b930f398ecb418f6167b0fa585b2c2b961d2b056587aacd81dfb01847a82934a4ee7eaecd80c32f43bba08490f08859446f5e168d049690283260309bb0bdd930943e9615cb045485d2c1156431cce80c55642d71ed018443858235a031e0905c982c9418c6090b05ce93d2b2a030c071f60bd8034a0309670f7d8331b0a0309bb0add87d2c19961fbb04bd96e7417260b253d237c40610ba6c6ed880c7b14d71e09510f288764413222cbf0ebd8221cdabe16092b0c85d2471cdce018600ae0041379f601b0f79b5f418ba3620cb00c214c3d6609bb0add87d2c19961fbb04bd87ffc2cf2d8010ac7876bc2cee1fbf0eef859fc2f7e0c5f063f821a4a0ea4ead11009d6b47659ec018af782e44b93a1e510603875ec130e441d065e87774109215a532a17e006118a739cdc00c75a443cdd8018bd9854942cc6441b0f39720063ffe74070f7685db4b6ce17af0bef82e3c12ee5eff04bf5fffe2f0e70450f7d8575c440177ff8fff949dcfbfe4bff3a0385db43a9a097ea5ffdfd7cdafe174d0fff90ffe2a9a1fbebeffc7ffcebfe5e5f04bf537fe611254e6baffd17fcf3fe5e5f05c7517febcbe0976bcffdcbfc931278df3faf9d01c2eda5b670bd785f7cbdff1d7f0f3f85dfc2cbe1fa90b3c975fa8dff1f15110093a04141249dd056b5cbfec5fe5e5f0bef58bfef9fe5e5f0bd75f3fe91fe74ff0bb6821e43bdd74ffbfaf826ec3b761f4b0b6587eec11767c8aa47fc21a4defd70ff8fd98761c3e2e3c21044e832742e796f7f8fd99cdfc144a1e250b2f82bbcda8e09130fb192dfe17224f08b9bfdf97caafd537f8600875d42aea08d53399575fe3d8a439eb6bfc5ecc13767f770edd555fef2fe597f2f2f875faf2ff5e5f0f3f565fe598208fb0fbd8599ca0fe74073faf826ec3b760bbb0fa585b2c3d96174b0bed822ec3b3615132ecb88804b5a6650f263f509fe9a7e751d26729d97cddb94c7f845f8263c2bde0bbf3be89fa6447e2220105e787b14e26d507fa7df9befc44024cbf2f2f82efadf7f7e9936df53efe11ea6ed739df8544c3f460c6335de87bb49b7e5b66b9dfc22ecda8e16cb0edd9e37c9b7e17ceb6dfd797c3bdd4dbfbbb792974598216c5047d8341c150e0c010fd9987bcdafa1ddd0aee85fcc3cba084904c3875ec17f60c073bee8794412a26abf8f4682c4410421674a95fc764c3e4a45eca15fc3004137a1d7539f3855d2997f08f5305f992faa97f17f50b5e592feca7e16790fd983094144a1ecf0f6289444d4dd60bfbb8f96cfc2af6581f0ebd87714180e78df24c482bbc10f27dc0ad9fd94fc3b8a78df24c482bbcbfde0879054b875ec180e4ce4a69fd3394e16a75dd1ee8594fe3f7216790fd993d7c2be60b5f0bff930fc148a6e3f0fd485d14145d6e3f8ba285514145e0a9f1f40823ec2c0e1d8706009021c3ca21e1105088212418e2169119c082822987f167904de87ecc9ebe1f230f518268c2b461da30af9879bc3c7e086904628592c9fbd6fdfb8d999b7a9fbf62df051797b7c103e498936ef855ec3ef61d7b047d8301c110e1d8704a891a3c8ee96ddfb2ef9e97c3afe176d3faf5977e180208870543875ec11f609870b03825443ca21e1105088e802bdbf7bed047d87dec150e6a5f312f59b7e18021f7b0fa38599c2cb215750eba87e84af3562dfba6f87dec11f678df24c49efb4103d74dfac6f92624f1bd64df8f289137e3b421740bc6fc7bb4febd58df840f93394ea3a0c070ebd8261c2f8e445ebfafc7acc3b26179335de53d7e3f66635f044e8327496be771f0f9e87c54eb3d4b5f854a85c54eb3e173cb1afd757c2e2a609f1e105757e92be09bcb6afc7ea43d8a0a08baafc221c2d0e1d7b057d855ec152e1e672ff75257eab3e629f047d8788c3a4633fabf2fc5dfcbcbf6d470bb69de7c2a25765f8b2e85af2acbf485706005997e157a152929b85e97e1412479f0b045a97e1412160923cf9b51c3afd625f8a899017c110e0a870ebd823ec130e17c70f8b9117ec0be16bd055e8597410920b290e94856e2c0bf1e1530825017e1412160923cf875fc2eda779fb5d985acc64b609baa3cfc30043ce276f30ba08261c11aa17c1236b58e7e2dba59faa1cfd187cbdad7d9f847d9767e3e2e1ed7110095612eb3f7a6f0f8b5567e3dae509eb2cfc3004137a0c670f338259c3af60afb0f7d855ec152e1687066385d0414120ba1348d85962cd3f0c0104de855d43aea0b350e9a87d54a53f5c570ba058a7ef83e581f110082b5c3dae1d7b047d8319c3d2e4feea24fc59d418ce16670ebd823ec15ae509f91009b7bac13f0987250f8761afe3f1fb30657821bc3ede7b4abb8fc7ecc113a0c9d0437833fc2dfe17bf045e87d34162e1f170ebd823ec2af60a973a8f5347e17c6178cba8fc599cbfdd551f8abd87dec3af608fb058b8761c7441491f991082af2e23f08e70673875ec2ef60b170b6b95612dc3f16bd0b2e968f2ec3f09cf0411971bacc3f1f15230fc325444020ad70f6b9287e3af608fb06339a9bac43f1edd04ee9935af83f1f4d30f39b7bcb03e) (ReplayFast.packedGroup 6 0x166f0f37875bc16de1eaf0b3ca20442fdaf8114208c2715fd81f8118ad7829342cc65e65052585b944fca3b2cc408c592cc0ddf0118f5ea9f843cfa097d0fbb8293c10fa1ebf7ff0c592c85ce3a270b9d822ec3e9616cb0ba582aec2e561dbb11f88dfec2d65a7e18400a53842d020a370e9b87adc176e1577047b85bdc3dee5277043b8293414ee16790b25bf78387c31fb3051eb8e03fbc34ead2ecbbc285f3020c0705038581c3af6177b047d8261c158e17c70bd38239c152e1fd704238769c16ce0bd70fab89d1563c20a1d57706c787be42d780e8f0c30043b2209916cc0821242e82165d7ca087b2414423ec9065e6bb863f660b917d70828f414ba165d0bf9821243aca317115588d253f5c30c0104de87ecc197a15dd0eee85fcc109215a50f0887b2561821e030af1af3843c1a0a210aea6f386137a1fb305858558c2ab288c10adc8230c3d860c1504d9653863d7a9f610ebe8553d81c215befc70c2005ab02b0e10ec0856c4146a1dad0b6da43043db5b0e185e8855542c5a715711b187d6b81c308010f048592c90f634054d4067d861666d5210f6f85a3c3f3e0abf04df876fc135e1e8f04ef8592c2cf2ba21045f83004137a4ead35569765d88c20a3d6a30aa9842e821f417f30875ec180e1e2704a88794417c21fc10be08764417229e4104f78598cf76251ed0e8f82b143f321e591398997d42d0609030602828142d0a09250b529a9d43ec6399b050987ba48e361f3aff30c261d9cc276d70fb1ab983dcc3096505f16b986bc925414e730c76441722084904f7823242d92592928f68281c3a3e177b056282fa4124e535b21186a98618021fb304c887944180e16070ebd823ec2ace08e73b6b8285c3eea158d065a85e843e3a085d062e85fcc2f163aa4ea30c55ec71ce1d7b05648f32388c31fb3065e85b742bba1ddd0bf987fcd0f42906104f7947b43a3e0ac548d064186180209bd05c887944180e0a070ebd85dec2af609870ab38239c152e0bd70ba0821243eea6ddd0f018240cc43987a1860082e043e82fda105c887944180e0a070b03875ec2ef608fb04c38b2fc108e0a17300e82123fb4308014f20827bce6e251ed0ec08747c2a420b21056282fa43f664ead35569765c197a1e591398857743bba65f50bf98240c3fe616a5211882e94a2e991a1cb50aba8412a21e512756826443b220cbd165f85b752f01aea18b038781c11f60afb050b8225cbaf996a18fd985f8c2bda0cbf27569aab4bb2e0cbd0bae857743bba17f30ff985d4c2d4ab4a10f288301c140e1d7b0bbd82b1c152e1dc70bcb82f5c3ab24e8f0b459b11c2ec5b4a1860085c44132217412118855ec71ce6c7134e882e943af60c49362382e5c3bae7f20f850c305c142e1d7b047d8581d41431e5104a8828443c22bf21ac6e83003be431f9d4f90f4904180209bd0fd9be6049d5a5d9706038281c197a1d7b0bbd877742bba0987056385f1c152e084705b382f5c2fe608490ad2878446f5e787d586082cc4125a15630f0185d0460c615590af1826442d3209b8da90d0ec4180dd521dc90a1485324216af0ecfaa4830a431ff70e87aa4837243164f0f1fa64862c96e921bbe0a1a0352438c21053082585944296210f4a8323c3fbe0b3f0b25859e4b6de0a4d5d108577b3c43f98106038581c3af608fb04c38285de842d780cb10c20043b020acb0b65831eca2a27370dd10fe6042c0e08fb050bb4f059841ca218400826042aa2088f0bc78753c2cf2fb0104c7af085a7821d8ede10c22b5f3021607047d8285d9843f4210f8e63087bb82e7c0fa10c7e74137a1fb327569aab4bb2ef981065e8301c140e1ddd0aee875ec2ef617f304c382a5c108e154705b382f5c109215a50f088debcf0fab0c1059885cc42ac61e03050c823144e61b7c18f5e856f44e3197c1847aab103cf8308010f5e85ecd348209950aca87ed42c961e9b0ecd87d2c3d961fbb05dd8df23a7834ead7cc085b74180e0cbd0ebd85974130ecd80eee0c20043c121ebd04c08754416a24d173a8b874ac115654b50fa58572c2fb617bb1fd86e70617220a657260667062af616fb1c73875ec3df60c07065385d5c132e09514060833242d2981c185269fabbfd830c01355693ab4bb2ef98106038281c2c0e1e070ebd85dec11f60afb0abd82c1c130e0a270e938239c152e1fd7042387c9c3eae1ea767a06cb06180217410b5a99c24147a098ce160c2c6505830a650bc27f3062ca20c070503875ec2ef608e705b385634147a0c0cda60c2b1c2f8e9d00ca60c32643c05e4c1858c82e143a4e0b270b93875ec2ef608fb060385b1c104eb840c460c2b1c2f8e4b7ad860ce1c43cc61e0cc860c7d2c19961d2b0555937fb018309bd1de09402ce07a0985064c98dcc1365cf41fba0add042e81f741844c9402b6e830c0104de87ecc17020a1149a085a558a82f94105b8876443bba0cbd052e85fcc62e21e0310589c0f326830c0104de87ecc2cca1e65042482dc42fe6165d1bd7874c4144215791dda82c2c3cc61e0306199d6ec1365c5418b4a8ea95f283165d0fa48debbb28328f50ab3665062cf209c533ab6a506192a22013f0785943e2831fa10aba6c506152e1e02e8a0cc224c8dd91418ff9988741091a1418aea8760c2c198141f7209a473fc83092904246f906138a5ab0ef20c784470219e4195bd827bbdc830b6716d085af39c830c7926726390617a223130f5985e4c3b264bed16b1699062fb6083b0fa585b2c3a5616ab12b166907c3028680f520c2e451881aa4184c882e33948317f3052e85835d0820c0ce920c55ec3ef61d7b047d8301c3f0e1d67058b8761c3dae9b00f620c317d58830a4d2fd77310612220b62c620e1104ab3e711f7fc0823ec2b1a1f070eee91743088316bd38229247b708316510b5c824442ab1e8418f3185753508316bd17d182c5c112e1d7b057d8261c3c0ea0418f28825442d222cc8ffc0c2c5c112e1d7b057d8261c3c0e16510f088212412ca3aa4ebc0e76043e3997818ebd8305c3e39a7818400878241542))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0f67b8e1a043d9d8f718bb8b6dc4195e0b9f43b865dc6ac1e0ca70b539563c3d4d87718600859e43d8ae850edb8c3004137a1fb34eb887ff410061ea304d18568c19fa09fd6eb8858743fda16790f62b3743bae316796ab8675c62cf2bbb17cb887cfdbc823dd138228d803aae361ef7cc09b5f42cba0c070eee8a243f2e3ee710600826f42fc63341047d87dec150e1f470ecb96b4c15fa15fd0b9187b14dabe16590f2c858253ce30ba136ab7b9c63edece00d738c20042f26095504318320c3f6a16e92c18799c7c4e2ba710abb82afd04e217bedd38e29c43b9e1f9f04df9d3443fdafc70c538e60c55b62ec415620831fd8f61e271851b87a3c2b1e8271cc18ab103f8e3c7b10edf826bc13be0cbf045f8592cda8ecb9104dd856ec3e960ccb0bed878ec2cf26aad2ecb87b1520e209030fd1875547f861f694748997d43cb19071c03882e4413de2ca12a0a601c63ca2d94106038281c3eea1d7b0bbd8261c11ce0bd7421882e343ec60a1306318ecb38f6398310b3c8592d7763feb160d8ab6c52f82b6910eef859fc3a3a1fed05dfb2e4413761f4b0fdd87b149d5a6aad2ecba4a45fd22e710d6d8d49dc149a0a76c6d8c30043f6617e3396e8e39c12e6174104c887944180e1d7b0afd8261c2ace08e7042b821243eea1ddd043882e3478e2ee612b04706c63a6e97c10ed77fac6180209bd4b58875a43dfa0bfd0467874743d8aa2d0db58c26f542820c0ccb58c7af4137a1fb30bf1824354e620c030f7b8753c15fa15fd0ab9878bc3a3a161d0ff687b142efe4ce37cc09aab52e220c0705038581c137615bb05dd875ec2ef608fb0fa58332c3d96157b0bd38239c16ce17970ecb9795c2fb6153b0fdd878ec3b3617230b0c879643ed2df31061a826d43efa64bd1fe177cc63f6a09557da87bcc63d7a1f410aaa857543f6a1e0d061a82e8c7f861f7cd398c3004137abc310e8e87fb54a6217950fca821542dfa1dfd0bef87b159722e25104dd856ec3b221f4b066587eec19d6cd3104a8ad484d6c1cd318bf187844109209870ebd8565c2e464e50d298c26f5f3024ead2ecb8301c140e1e070ebd85dec15f6157b04c382b1c2f4e08e7054b87f5c13f608470ee387c9c16ce0bd70f53b47850c620cbd69c8877743c0608490f08a50c42fe2540cc318c26f43f660a3d052e8597587c217f30424875643aca3aa518b89582417e21df10f018284548621694de18c573de842f0a17cc093ab598630c070ebd8261d3b0284110f8e650c62cbaf9410f64690c65e6233af0ed2610c63f6615dd0eeea45042fe59831840087825bfa208890b0082c043c6e1fed0f3b8592d97220bbb0f6587f2c13320b60efe8f1f443a3a17ed05178573c3c5e1fcf046782fdc3d9eb6910b3ca10438fa387110b2583004137a1fb344e8a1b443ffa08030f518268c2b4615f30ef98253c19fa09fd0517858743fda16797d8087b1418fecdd1fcc08301c140e16070ebd85dec11f6157b0bd38239c3b4e5e57596082e0413221fa10aeab894313a308010f0487af43aa20b510fa882c243bee1fed0ec7b5205972209bb0add87d2c199616db0eed85f6c11b67017340b87df42b6a2d46c368c3004137ac2d10eb48303c195e086f0f7e82ff4119e16797d8087b143b5ea2d190d19795b85a309bd0fd985f8d3aa20c030f79827cc2e9e0afd0afe855cc3c5e1fed0bbfb2e44137615bb0b3cbec043d8a1f4b06659e64cd55a167f0bed854ec3c761db505dabe604180e0a070b03875ec2ef608fb0abd85e9c11ce0b670bcb8765cbcae17230b0c879643ed2fb5104318ff0bf6a30c010f5e85f8c3efa1ed30ea187d8c59420a1f05c885c648eea16b50ba085e342bd21621051eb754616c61e0ccea8c200418021ebd04deb91442f2a1f95042a82a3c173e083f062085bf43bfa15cf0ff69cdc42fbe5bb16a409b51d972209bb0add876ec2cf2fb010f6287d2c199616cb3cc98777c2db61ddb0bed854ec3f761e3b0b8d876d4176ae25105c887bbd24a21f7d165087b4c3a860b21048c9143c158246c131668547b24a3bc512dce789463ca25b0f7e608301c3bba697cde28c20042f460a131fe187d8c15824d630ec087c942ba61d212c8d79146180288510b8787b3c2cf2fb010f628317dd0a3560f0653b16443d4d88518600b764411a20cd10ec482fdc3fda0b8f0b3c87b143fe20887054385a1c3af608fb057d82b5c2c0e1f170463879441722160f65c8826ec2b761f4b066587eeddd22e710e5c8c5ecc3d6640e70ec98dc4ba7231fb3065e857743bba17f3042487845f282b0c0eec8eb645038217bf74c86b647d322cd91860087ecc113a0c9d065e859e4162e089762c8c75ec15f6157b0f03b66463ca2574504a87a6462cf2090d27569aab4bb2ef6916b4885e4c3d6609bb0fa587eedfd2317930f59856ec1996ee9184bd96e742f463daec748c7b144e61f691cf10ada4703820bceeb48c58743fdae2915388826ed55221f4b24c482934177e1ec573886aa4613761f4b0ba596ec525220a4d396764a463d8aec00f148fe604180e0a070ebd85dec2af60987052385e9c11ce1fd7042382d9da3c2af11624887d2c1376a710e248c7af42db61ddb0bed87df4765a1fb30fff87fcc2fe615dd065e8597587c208490ef7827243aca17290f69830d415ba0cb105d66bc474e2209bb0fa585f6c59426be71d9665c46a34e22bef388d22b43d79a7118f598214c6bfd87118b679ab3c3fda1f4b0b258297c2fb6450d207362c463c1217b30bb8b88443b8a0bc50be287f14104a16b70a8782c3c2e5e08af04cf8567c3cbe1d5f05af8237c19be17090bcfa28442c96be1111f885d2c139616797d8087d2c2b96085f0b9d826ec14768e110f59833bc2f263b231ae16f8472f82085f5708831e51c21ae1186778f09d94218e1185c887945e1427a5d3f4c9efb4180e08fb0ebd8219c130e08e70febb0f853e42d780e508ca44c6b858a118bf6859e5f6028411042f64846453e1e02f108c20043d7af0110634829a43cd2080f0f9782abc3f5e) (ReplayFast.packedGroup 6 0x16792756be605aae2f0a16618726a6180209a10f287c6a63ec20a370e9b87adc176e1577047b87bdc2e8a1e376e54859e5dd53a5316ab86baa63c12eca90fb082224146e1d370f5b82edc2aee08f70f7b87ee5f952e2a90f1bacaa5b952d5710a8a82c5545e1b2a98b25859e5b952bbb0f154c5dc50552dca9710860aa7b952dd70fe54f72a555e2dd70ee54c3255ac122200f654c3005f252cfc90aa0875042aa208d10668856243b120b0f04a785d3d01520c4b0f8a8880415ae1d7b044387ee4e6e2a0a911f887fc417eda0a9c340b1ca417ed80a9fa948592dae52af294794b1a0417edaf29fb9482fdd1e53852963947dca647e21fb939b875ca7ce521fb9557879ca62cf21fb9439471ca63d8a1ff0c394dcdc516220bf70ff682e3d972209bb0add82eec3e960ccb0f65878ec3b361ec50ff882a1c2d0e08fb057d8581c118e1e5105c8bd3242c1df5298fdcb94a43a3a8b1105fb794a62cf209c52e079767b0a537d9f05437e4a618021e4104a087b8413c21de105c485e242c6e09b7057b857dc2f020a4154a0859e42ca20c0705038581c3c0e1d7b0bbd823ec15f617a7047382a5c15ae1da705b387d1c3eae08970fdca90a4116eec2959148592c56f6f428d914c7ecc138a4ebb247b85fb56d620a5d051e85fcc2b1adfc90b5a7b0a61666164b39b888fc5e85309372ac287b143fda914904bb690a63f66164b39b8b20a447e209372ac2920742c3aca40e414c7ecc2c965585240e85fcc14ba0cbd5b5885b742c3a09775c40824dbbf9315dd0f7182e33df9309630ef487f639f931fb94be463f262e961f4b04dd888343d6597c98fd9bfd24113a0c9d0b4e82fcc2f1e086f0f2f820fc19fe16ff05b9b364418961e150e8a87c54192a0b4b39b8b1e243e7afac911f887f3c3fda1e7f36a3b2e4413761f4b57648301c140e16070ebd85dec11f6157b0be385e9c11ce0a970ee387d1ddd920b912d8782e343ec615e3050985ad41746171922d7ad303dd9386c905f76bb27ea121e510abd85bec17221d7b0f7d82fbc168e09974364f0225ce21fac9c34087f3c3fda1e7f65c8826ec2b760bbb0fa58332c3d961e3b0ecdb632413220b9105f7ad32411f616077a84855ec3af60b477a64eb9c5ce21b4c98400830043ef61f470ba0b9c443e820955168b87603b1931e512d878281c2c0e0bd50bbd823ec3f6a0b670bcb87d1c18aa080d3623b1623fe93e7490ee2822bc2b3e0b5f066f859e5fee2d60911009561516228710f3a4c7ecdb3e20c4b0f0a874543e2a0c9505a58252c3a969f894724858943c4a1d0f065782e7c3ebe16df0f449cdc447e21ecf7f0482bbdf612157b05bd833ec2df61d7b0bbd82bec3df60c0704838221c168e1e270ff38279c132e09510508b05243fda165f48a4f022597223fd17388705262c1215cd56447f92615ae15d7167d875ec3df60c070bc3a81031c93d60975c4afe24e6e223f16024ae8258c9309bd0fd99aab5f3020c0705038581c3af6177b047d855ec11ce085705b385e5c150e1d97762487a8c134615a304fea4823d8930c0104de85f8c44020afd0afe85c8cbcae1e597c24858253ce20a08fc24c30042fc61d3d049eac1242e8209910b8c87e849a3db049860085f8c142215e90b10b754380931fb30f17828bc2fe5bf898b278753c44019f898fd9ae6243fee1d0f04478593c3a9e17f3056b875ec180ef980e3c4c2c5c112efb898ebd82bec2af61e077a847ae26180209bd0fd985e543f2a085505cf854fc3e7e16fd0bf982b5c2dae15d70ebd85dec3df61d6705cb8339c2f0ec5890b2e858f410921d910ac6716262fc60c0d66208203373131fb35704858943c4a0caf05cf87d7c2dbe1e8939b8b3dc5fc120aef7d84855ec16f60cfb0b7d875ec2ef60afb0f7d8301c120e088705a38789c3fce09e704cb8254417c20a1177848582559121f9d0a989f63c3c3e16dd0b2f9469c137615bb0fa58332c3f76e711067596e7415d23f00d644c26f43d9a08b16044a92243c0694898bf49b0943cb1a4898f5e826f418861f7d0bed820ec3e9616cb0475826ec18f6cb910b59939442cbe16d30fa195b43811309bd0481825542f26086366848780bde131fed0b2fb2e44137615bb05dd87d2c19961ecb7388878ec3b36ae70fd84c26f5ea120c070b03ad4243af608fb0ff682a5c3e8e165f65c8826ec3e961fbb73888240cb73a213304aa8780c2f46cd09c74887da46c65f509ecc8830036a131607047d82a1c3e8e1d970504858245e820c010bf1878c418421e1f0f2ca3a4410a617230f598240c12e209bb0b2f87d2dce21fe0985c887944180e1d7b0be39b9435c131fb37d04854fc3e7e17f36b04c2b5c2bae1d7b0f7d8301c2f0e3ea2fd04f68257413156f3f8f76826137a1fb3720487a8c134615a30ed1827f568129209fcc08301c2c0e1d7b047d855ec130e17a7047382a1cdd56093d0ff6aa9056581b40985178aded28134b7f040f79026137a17e339b89765c44020afd0afe9aab5f3020c0705038581c3af6177b047d855ec130e17a704738215c3b4e0b670bcb82a1c3b2e5e570b91858643cb21f6973f8a1a043c5de7f1860085f8c821eb3f10b8c85d048eea0c210af4858842c120b630e9e8783367e308010bf182f8cdd561d3d049e87fb42efecb9104dd856ec17761f4b066587b2c2fb6153b0f1d8766dbe620bd5051a85e343b02d9817798767c769e2aaf160f88743c195e0b9f0b3c8592ce6e223f10f6787b152ee1c1f18600826f595e209bd77788200dbae1eef18600826f5bae215690eb487dbc3dfa0bfd2acf823ec3e8e1d970bf1859e4a7a20c5904e285c8b55e38b114c1872bc63f2a08550a9f87cfd39e1d2f18fab823ec3e2e6e1ed178dfffc53a21e11382b8212379e30951197daa10339e3de413fff9c47c10921d910eee8563369e30c0104de82ccc2c968f7157b8b43c541e21f95042a8223c2a7e1f3f0b208573cd3820c797520743c716220a2f0b3cbfac341e3dd710ffba1a04119dff71858b8225c3af60afb0f03a82835ee3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f14be08adec3f7e17ef0aa6bf925f3020c070ebd82b1da872089f0b52832942fe615590ef192dfba8739301680c87acc6112b7c105c9be0e697da2f08dc1cc7ffc2ee28dd9044fab7643f7e154d7850be604180e0a070b03875ec2ef608fb0abd8261c148e0a270e9385b9c2aae1f2705b38779c2f2e0a870fa3855e418026eab7eec821243d4a16c90ad287d243fe2167104b885d04139a0b1d0f6aaf8642e5a6c4715e87f7663b220c710b94820f43fba4f88d6ecc2934dafe7e06c6ecc75e4154ad5d8daecdb5fcfebdd5d9e76c8243410021fff04ccadb643f7e0a4d287b9b5fc2cc67f5f0a89b6c642eca173b0f9d85b042caa1f4b066582dac2dd617db22a7831ac19d61ee928ae73b663ffe97c10fdfadb662a9af0a17cc08e39c180e160732ef875ec11f615fb0e9393fac672e0899496c62b67cf321e156bcc85dc5b9b192d984c8859c43fe20c450430854c42f5a0b1cee6cc7ffc1332bc590486a71643ffe0a4d287b9b5fcfc0e089f41cc823ec2c0e1ec705e38209d01b290d90eac8556416320b9104f4a3864e34d90d98fffb65642fde0b91560c60366180209bd05a385d1c118e1d7b0bbd82bec2af615fb054b827ec124e168765ac85fa417d24b670f0185d04156a167104c88218396b3080172acbf5641242167104c89143c10c216c105ea85ed3fab30801060085d043e821e31228787fc42e420c710bda8b2fc18aa1e20f2acc3004113217410f1885fe4150a1ff0ecacc7af5ecb21619044c83265dcb21e5932fa8240ccfd616632b188544db6321f7d165085cec2b6a5a46f72cc3004137a17e905f494a7becb31ebd04de859643f32098332fa8310c2cc656313bbbb6c63b4b37bed1070826f4f7da0b19047d859643f321dfb0f4b8ce5c130616710f489903c3c05bc598fffa5f0538b31fbf0aa6be604180e0a070b03875ec2ef608fb0abd8289c3a4e0a9704fd82d9c3c2e1f4704dea0e642af2b6e904de9b11dc0b2098326ab78166180209bd0fd9879643f321e83044c85d048eea1e210f06830c412620d0b0eae75e663ffea799041779e678f32a7998ba2ba4838f331fff041787ecc3ffe91990fdf82934dafe7e07044fa36643cca8399047d87b5c2fe61ff3237260e663bf61e9704de8dc04672e17e90b388264524218d9984de85f8c2d2a0ca70b5387a9c3af608fb057d855ec3a4e0a970ecb8dc04672e7d670bf492d9c2ce23bd10b91646662a9afe497cc08301c140e16070f03875ec2ef608fb057d855ec2bf6098705638239c3a2e0a9704238551c3b8e0b670f2b82f5c150e1f470f5385a55f6329c997f8c9c914abba1ded042487845dc32155d5a4c9f6bcfaf99c998eacb626519321e1115c06326771322b815a4cc26f5dc32155d0f0187b244e620a3106188286371332faf0fd976266180209bd0fd98244491ba710f77e4820e4cbea17410ab187d0c13225f3b0bf97fc66180209bd05c89c914abba1565042487845dc32155d061e8780c3d921df106188f1c42e81fb1985049091dfc81db19a0a79fa3c2a25eb19860087a94194aed19047d87dec1a0e0a870fa387a5c9d7649772b5587874170208b163947b46618021d870b23991541092083d0ec885ca4b0ae44570438877642e82157b22bb85beb32330c0132dd92e5c8076424705048212410e21e290ba082844e81dc1198fbda04663e8e1e975b0c6f8663b4a531d0b6487833dc33155d58606b8663b521ea90424638662d7209d90fcc6d8662cb26b0f0f2c6586610d2174d6ff4bffa55b6281c10eef859fc131e1daf062f831fc2f7e085f0b3b823142cf2cc1905a59aab533829c19047d87a5d6d019c198b038761ccf69ac1985329b9439833164b5a0c855152c01b419858f87ee4ddae680b0626a60642e8a0bcf3eae9eed5e0319819b9b8ac064179eba713eaebc067c0324e80d80cc8fc53301d01991f8b7c0320338fc90bd9780663c620a317d80859dd1b61ffe9851ba07042b1ddfe98600826f411eaaea9052287b942bcaf1a946f4855043a8208d1066882b44129e174f0b3c85d142a8a0bf70487b1ca4110e0c870b43875ec2ef60afb0e9382a5c124e08c776f49c5c43c05ede984de85fa4452e1e58c6f4c7ecdb5d21f890612828942c4a15b7065782e7c3ebe16df537485d142a8a1ecf0f0f859e543d2090d3ddabd42468223e80d0f4c26f42af60b7b0b7d875ec2ef61efb05a38789c164e09977374adba63c060c99398785963cdd3948904de69ba6169616792b078329df7121ea6ed74c26f43f66e0e90ffe8200c3d4609a30ad1857cc15ee164f05af833f413fa88e905a5859e5fee20c017cc0a4605aae20c070503828743af6177b0abd85e9c11ce1da705b3acb041702565f0aea8ea8c141988e98ba285514145e16794904b39a3c1d309bd0fd9ad9a418060a03064982a4c3d261ef30afb8753c19be0afd0afe855cc3ee6fe6905a5b05a43c5e09450f4f859e4180217e370b485fb4143af98106038281c2c0e1d7b0bbd823ec2af609870e9385e9c11ce085704938769c2f2ec2c105f19b0ac16c6e96905c082fa42d6a1ff9040a963443b222c60f4b4c30042e8215d5044c85e142cca08490f088eed3c2d3463d3eee8cd0382d31d1d6978918f3fcd317450aa2878bc2cf2fe496324b39a6ee260c4d3ddab55c36cd3b069064a82d2df4d21fb7041f85515ab51fa698600b29a5b9521ee104f0aa50354d317450467729a6100217b30fd982274193a1d770bc7821bc3cbe174505a2855143f9e7d8f1e4b87fb43cfe35ff724085f54189af881357b85ed412aa155533f59143c3e661d2105e68764c3b5a1e7318b487b6b60d3a0690ebb821bc107ecd90d034c3005cb52177141d4825043dc209e10ef085e04148216790b288301c140e1e070ebd85dec15f617a7047382b5c3b4e0b67044b956143f661fed0b0eadac414ba0a3d0bf9b7f242d6a5b0ec1d4c3004137a0b330aa2b56a56b521d690f7e82ff42cf2a2d0dad4e56a4a82dd5a9bba88547b2b53090d3dda796a62e8a08cf0ae7824dc2b9a) (ReplayFast.packedGroup 6 0x1f84f422c30043ca209515f90876843af61675058b952fc3ba9a045b5ee8300412a20a110be087f04180a96010f4f6be16180295010f28825452f0a0ad565c265e16180217410ad0821138f0b0c010ae1bee163aea15750b2c879643f4216210ba072e162f820b2cc5c2c3174ea79f3859f7d859d411aa0b5cc9c2c7b153d0a0c9558c2be6142c12d5856ec2c55ec3ef61d7b047d8301c3b0e1e516e8282543ab0b561906038581c3af608fb04c39baabf30b08870543875ec11f616070f288254593521e29165f6c616141208870543b86163af608fb0abda7063030b0c010eba855d4104244decf42eba142cf261bcd742fca15750a16097542858242cf256193aee8781c10920afb0a94922d3750b0a876d42c23ec2cf23340f542c261c3af60c070b3c95863e50b157b14b09997ba50b0c010abd8261c882da28585c88c8cc3ca182858631aac13f90b15cd3bff6f2163f661fff044e832743efe0abf056687cf3e90be485524282bb43dda1dcef242c59e5b109a485d9829d01b890bd885058a85d348ba67406ec42d1b4ce80d9885ab1890b5bd10bc80534ac6a2169c6eb1050ea6b93e4162ad085b479823ec3ef68b04d042c7535fe0a1ec5727c7fc17ee0a08fb0ec387c5c3dae2201055e9887cb6cdf7058fbd8599c3d2e91f9215f96d9b4e0b4d570f2c71c163e8e1e9737e2a47e49aaddb058a8987e8c18c669fad582c26746161cb05864a9bb5b160b1667252eb6fe3660b1f153e2b74c163ef651cf7c8278c17100a1f15064a8880412961d4b7682774162e925ddcce82c2134117ded058600826f5aa0a17950fcaae3e55ff1d505bf8f9765b2a0b1d4d620279416ec7aee04d282c7d34893dc505b807955db0a0b1663066c7e4162af6537110d9875ec2a52457ad482c7b142cf25576c482c31c42cca0b84d882c7d34babdd1058ea6826bb220b1757046b875ec15f60a970463ad8637c0b1745650285bc33c0b7a6f7702c5a9c3e2e3ee1055e87ecc98de20910fc59fc13cc0b164b5aec6981618021f7b0fa38599c3d2e52370ba0a47e5e2820a58e502c74ac115654b50fa58572c2f764596f102c78243d7a15f104f88574415620c89065587d2c13762a3d0b5987df414862f08ea02c33a42df194058ec387c5c99ada40585319bfab880b0c0104de85e543f2a167504ef6601610f21eeef402c75d5f3f21574e402c778c3d718805dc7ca0014135e16793479823ec3e8e08c529e860016180209bd7a7cbdfe42f2a1f9557fcd755c13be167920107dfe6118ac1f8dbfcc5f44f635d7f9b4799297411f61f7b0b33b77e5b7f1fbf9863182c948835dbf9860087eccc3de6d7d0eee857742fe61e5d04248261c3af60bfb0603825443ca279dd355f777e61802bcf1717caa1035bf31d750abab57e42c4208432df7757e61802e9f9062c87e842e81c5f9b0c48574cf6cdf9f98600b87e41379d9f9840082b048161e9f984dea47e43aea1575062c85b55a3f309c30f01647e6d23609bcf0fcc74d4a5cda1f98bdc947b383f3bcf94b7c607e615963961480c6fbe62fb6083b0fa585b2c3a561e6b0b55b4503edf309ef045f831e59f7196f9ce7c85e7c3d7e164b0b3c85d3494ba17b30fd991b4cdafa0cbf0aeeb2e442fe609bb0ff98e3a3c5f3165d0bfa828447ba264df0b3a6f3e719f2ecf94e7cc2b35c9f1ecf98ba2859e4aaee1dcec67cc5d353281f4f98b9f856fc159a08c5627c793e62cf27a6f1660713e6a8de08fb0b3c969bb71f31ebd0bd987ffc3d6a87b90e8982c4c2e261f130639829cc2dee09f70aa782d3c2ede0adf0b9f82bfc2ffe15ff0434859e5eef3e279052287b942bcad97951bcb59e576f217450b176ede63fda0b7f0f99826ec2b760bbb0fa58332c3d96174b046d8766d60f1a3798600874544402c679059e82b5c3dae15d70ebd823ec3df617450aa28301c110e1f7b0bc3858bc2d3e468f334785d03b2f3b6790ba2858bc3fda1d1d0b0e82dfc3e66154504dd82eec2d3e1f4b0f6585d2c3b36f079053f83335b4b235ff060f831348db9b679e33cb59e62e8a162f2123b2ce4eacdc679910082b5c3dae15d70ebd823ec3df617450aa28221c3ef617870b179ffbc2d3de2798fdc9bb5daf72164b0f59826ec2b760bbb0fa58332c3d96174b046d8766df0f2dfb9623c8d01508f1c479fbdca11e63d8a162efc3cf03842c5e1fed05bfac1e5e0f20a7f0666bbaa3e0f30a4d2d7b6c1e61002174d5298829fc149a0a550b1685ed419825830efdcfbee4680aafb8f7dcfdee55f7355770b1773ee6199a581f213f7dee68da6f8e105bf75ee6138acb390b1785d35c4226756c3dcc7af42f661fff719c87c8c11460ca30b51859cc3eee0cf705278793c12de175f049f823fc17fe1dbd043e87bfc10d21fb966dcffce486621fef6f5cb46e54b72ffe10617696e763722201056b87b5c2bae7e990ebd823ec3df60b3d044385e1c803db1b98f62b6ae3a3730a450af28e89c2e761f4b0ba588fc575720c2eef5cf4ae4148a15e504728e89c3e760ccb0635833ad75720c2f0ea28251411b28d810f746eae73572dab9cf9caece3357322010f6b823ec2a8a0c9f3f4c82cf47d01d2b9d25cbff84185e1ec55d9c8880415ae1ed70aeb875ec11f61efb044387dec2f0e7e992bc682cf4ffde0c9ed25cc20041696df390617b82e42c26173b045d87d2c2d96174b065585cac2b3630892d6b782e63f1a0a4d7808b55c410fdff39851c8592dde71df398ae2a7ce62cf2cb38f79cce89c2e761f3b0fa58332c19d61679599c8a364185e1ec5559c9bb5d767343c30fc682935dd52087ed59cc2d2d967317710e8ea6464b91db3398bb2823951b027d30f19cc7ffd2c3209ff0eff82ddc2eee084f0627829bc12be155f051f87dfc3f721679060087ffc1666164b0462a18e42c2a17a9570c820bc130e15870ec382e1c2e8a1d7b0bbd823ec15f67371060387f1c3ef609c711f8a5f0456f61fbf0bf78553417220a510508824442e8215592912618e63f661fff456c82494102ab839041785d14e6e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa630f92b3055e82a1faf5c7c730563ffe0c6f5c7c7d05610021ebd5c7c831a414d21e6904b4854dc155e167d2f1282364189a08eb067582bac3e960ccb0b6582cec3f761f3b060d9b114bfd20a390e9787d14bc0e1f4f0ba2b2c14a469f7e584009b5743d79d7e58bd987a6cbc82159ad3f2c5a3c10ee1edf7172955dc3ada161d0ff6832fd2bca5e5f65c8826ec2b761dbb0fa58332c2d961fbb04bd8556debca9de58bd987ffc3ce60a63295f85933ebcb17b30571b5796d7ce1e72caf2c23955dca1f8d04869f2a30bcb09bd0fbd82a1c3e8e17270f4b8ce5d43caa7050b38822642e862731135187fc343cb09bd0fbd87d1c3d2e339753828780c11322580d772c5ecd310a173b0f9d87d2c1996179b0b2d87eec12f63a854d72b6b9375cb0ac10f7476b962e9a7ca8cd72c5ecc15c61e73295f8764c16ea781b0fae832443e19e2e584f7a7394aaee1d6d0ff69281db1ca5e5ece72c7e34aaee1d6d0b0e87fb5a9cab4e5f754b99c3a9cb15450e8f8d7fdb4b29d04e272c26f43e8ec11912c09795bb1cb09bd0aa2bfd943a3e08fb058c8ce5c3bf61f47608c87e642ce2098328dd997d3fecb15450e8f829941632dda4f7b2c570c104617c356b285474ec3e15bf0f5f85e7c3f72605d0bed820ec3e9616cb0b9d879ec18f6a3650fc68204d26caeea9045f64d962f6652bf0f3968d97baca09ef41b2f0465facb08fb0b03a8a13bacb174d7754b1994117dad65d8b287e35aaca099f046fb0593aacb55bb040087af582ca09950eca82e543b6e1f0f0b1f8340411021edf3e0f87ee544c9b165f702b4c1411f6e1658fa3a85963d2ea704e0b2f699574caa3a50f5f827bc3f72605d0bed87d2c2e761e7b6332822fc199abcf1301e9929b8ccb16630f0994afc7e25ba65d1d285e7bb4cbc119047d85d35dc09aa658411a729394cb16590f2c83265dcb1b2658600823442c120bf6f132c59e4f7b5a265aef7997bc2bbd8265ee32824dc17eea3a4ee32c7ea41802d0650f708278548ca0ab6fa32c75ec2ef60b470b4ba47e42cb1a46584de859e418a20c070b03875ec11f60a970fa39bf1523f217e94a6085963a0cb0c01727c8234415a21f810b448243c2c12457104438321c2d0e1d7b0bbd82bec152e17fb04938799d23f2648b0ebab8b147e2dbba5d042b8c13b74b08fb387fa5013d74b0a970f4b8265c3af608fb0f7d8301c3b0e16fb258c68e9610d29cf8e1d2c7ded8e0983a58411ad293fb4b16ed4b0c6f6963d621628eed2c7ecc3d8e08270b5387b5c2ab2e8850b4a6d69611f61d8752d265696137e1f4d063f696963e2e70ff1d1061697594ad4a50566859fc3f1a1dbf041182bb4fd5d89a58600826f42f2a1f95041f854fc3bbea50504ef606963a9aee04ff52c75357d4b461f4f0277a962d5215a904247ba962f6615250ff285e943ce669b5053182e4c698a0cf8d352c20c5a809c6a586008259ccb3e1efb06108331c3cb1eaa58f2694dfb554b087965c072a9610460aed71827ca97a54a47bb1de074a969af647bb2d2b9135b454b09bd0fd987a8c2b4609bf0fa6a0503394b1f770b7b949db594b0ccd6a52732962f661f655680879cb694b09ed43dc75296137a1fb30e898324c152616930f4987bdc3a9e0b6f066f82cfc17fe0afd0ab9a82943b7e08237052c2bb571f1a0a5c9c2878bd258a9bc545928319c2cce1d7b047d82c1c130e17e70b0387c5d0e4acf45042483254f1e18725860082a25e04a09a164d483144192a0ac90b5e62c978c4a95250544af4942cf23341047d87c1c102ef024fe92c7bb5cc09bd25860082e042cf233413aee823ec3ef60ba705f3a2e1564899525ec92878a42a520abd044b82bec3c0e309eec92c3004109209870ac38761c3af6177b047d82fec180e1617058b85c1c3ef60abd0b5eb5894170217a104d0b26a42cea0c51053cb8b13ac4b0c0105b885d0410daf384e312c312c3c2a1d150f8a832542e8ad8250ebd8301c2b4e15e7058b8794412a2c9a90f14bb094109215870bbd85c1c3fcef024f612c3004159208110f0885d243e7a174145c282dec3baa177b0b3a85c1c10da0b70ec12c55ec160e1d270bf3a4095604af025b1cf82dc3604b0c0105d085e13204b1e290a9487944140e16070bbd823ec124e1f470ab8830042e82dbc52cfd85dfc19dac2c10bc28287c2f3217b928f687fe43d3ddbc5faa283003378b0c010ae1a17143a2a1f15064abf71415121e2967a287945868ab8c575c07f7173b8a0c6770c28599b3b8b0c0161a2ae3142e82157b6ec29b1c43af6094705a38789d098a1e58c2e2c30055d8a0a897762855d42f4291c50ebd8301c162e16bd0564a7b13238b0b07165f82dc410da0abd044b82bec3c0e9ec58b3c82543dd8bda850b336bb171d8a167967a263b1618021d750aba85e85d58a1d7b058b82af42a52086d042482dc463461586f562c30042af609870ba082124d7ba082114a864b162cf2a2c4f162c5fd41621a2c5e66282dec3ef6177b047d82c9c66821e150f8a87e13998b0c016aa2878543e2aa34567a2be3142e824fdd1f4f61316100a0a18fc62cd2559189b8c586008570c3aea08210b1098d73918b4fdd06008794412a208210be0859d5fe8a0b2d249a8579bfe8b3aa5275687a343af61f3d0b0b82d739e8b0c0106338299c2cce1d7b0bbd823ec130e1de70f0b8581c3e2e08490f28825457e421d290410828442f821f3d059682d73c68b08fb4e0c68d175a8a5928e1a2c30042b8615750ed087e843ca22ebd0b2c6b516180e1d7b0e9387e13ea8b1d750b1087963aa8b08010f048cd04bb8208fb0fa38549c2e4e0ba70b3382f9c118a164b0ba2b1e143ddacc4506249d775170ab2450fa08204412a21e07057d8225c157a16bd0bae85b242d2a080505d287a7d03f208530ec087acc137693010fa5874842a420cab0ad58c224fe79b245860085d05f88a1e5104a8876843c225c1afe22c781c15f608970b5e859743baa3d32e622c30055f0aa0450ba0ba114180e1e070ebd82bec130e0897042482af41652) (ReplayFast.packedGroup 6 0xcdb90eb69c4dbdceb08010f5ebc9d414d216690f34825a42fee1d6f0f80859f43d5e0823553a85dc42e8a09ed44086a9d63e9e71370eb6976bbe4eb1ebd0bd9ad1d410469c750ebe82c4c2e261f130aa79deedeef19c75f23abd1d4139e55770eb6a5453e8eb09ed2db76d1d62b7e1edf723a651d754ca0876f23af6ed42e9a9874e23ac761c3d8e08270b538873d3a019875f7da827bc16b280750ae1981742fb6083b0fa585b2c11d60c7b71da601d69312dfb50bb8a9f93bf6b1dcf4fdac5d14f1bdefb584de82c6414ca6e5d055297b6411f61f470b93b046589ca1f990ba187be58581dbb58411a58643adacaa4d5dac329c2d4e1d7b047d855ec152e1f47538278ed6137a6aad2728879642cb21d7b0bf4832656281edb58f5ab0e9411f616070ec385a9c3e2e1f970beb8f0850b69c5b5a2598789b0b6b86b50b4ab0c542cca08490f2e82b35474a0cbd060e8794412a2a9350f46858441022a0b504c8855ec2df630f70ebd87bec16a615a706338265c3baa91f90f3a79ad77faa0c7ed35ae74543b0dc6b5927382d1b0d6b323304a8a82d4199238e6cd5ac2334f7d9eab58f529915410921de3041e87f4c1095d2b5dc7c875b4138a1fff565a85ea5396af2a526bd9907b396b1fff05b6825fb596b16ed0417732d7be6a08c5625a7d2d618ce16670ebd823ec130e1607505a712d7c66af0b4c25ac30043ca20951505a82644130e17410ebd85f05da01f0b58b3c969bc11f616070ec3a82d618021e5104a887644132238beef9ac55ec2df61d7b0f7d82d1c18ce09970462826f523f215750eba874d43c0608430b3c87963b66b7a6f0b0366cd618021e5104a88764413222cbf0ba0875ec10422afaf19ac5c54112a5a6f419ac23ec3b0eae18de9ac26f523f21d750aba859643eaad1f8c69ac28242c121e310518b761493bad284d29acc22419da0cab0fa5826ec3d6616b30f699c4d3526b0a150b328b324810df135c89ab80d5a26b1d9f709a644d63e5ee034f09aec8d5c06a1f890f4487b3c3f520b330b25a59542b861ec53aaf85824141216790600826f58d4a96950eba855d43af617550bd082d1cf27a16590f2c8270ddcb1b2358fd985dc5c06a1f890612858943d121773681a8312c3e2a0c95054a82d2d2caa15c3336f823ec2c0e48f30f289021c1422e1950ebd8251c168e0c670f2c875d42eaa1f55674a82863a06b08690b3ca9a53c06bc035044a93d7b806bffd53b8f9757bffab0c9527af6ff56137a1fb30fff87c8c3d4609a30ad18768c2be61df3047b8593c3cde0b5f0f1f85ffc19fa09fd0eb9823cc13fe1fb90434a8554145ec0d55a6aaa75522aafdd50591b8353fbab0c010b2585d142cf2d1d57fb88cd042d7a0abd047d8597416521f7b05d38599c1092b15504c385d043af60c0774226a75618961e15064a82d2c2e8ad1d58600bfdc42b9aeb950f76b2815a12a73711844aa255c5aa08fb0fbd85c9c3dce081705ab87b35b5aa1741046a82844141a32b5204376b56100209210ec0833042de20cb1696a87cd4dc1dd2d58e99822641889e2d58b038761c91e640870f28878441422084904e4874a47c42b6550b929cd8369ab15c3486a83254c0ba17db041d99b7c3e9616cb047d823ac18f616072043879443c220a112f28afc8321ab167937ef78356aa3ee155755270356148a0b150f8a83054122a915561aa8570c180233417fb8823ec2d7a1f7b0ea387d1c174e16670b2eac5543aea15750ba0ba1142fea1fa1050385dec3b8e083905628286418b1c35586008cd05fee208fb0b5e82af43ef60ba70b338597562aa174174228301c3af609870be3afc84109215b904ee8207c3afe1f6d0b25a87e4158a0a9ed8aadaf7414224086c8aac7e754549e155dad28599b42ab1ec54f2a859e4cbbe0a096ac2858233cab157b38e9828242c12f285064ab76136cab1f3d054a85cf32cabba550ee282c3c115e159f6d8a7e9563ddae304dd2afc954151e0b9f44d2b1014152a5fc1387f7c9577f2a0a450ba285515f8aa0c010aa08562504c9fc558600826f508aa1d690bb4832bd54d20b2f0fd49567c869608fb0b93a2414fffe0848c22ae099418021ecf0f0f9d57c3f526d5f0b04859c43c6217410abd85bec3af61efb06338265d23f2669edfcaebe54169e176f056fb6c535f2b1fb3494a83094144a16250f5b8743c2e1e0caf0baf87a242ee608690fdc859e51729eb958f76b2814e6e2af14c5cadd57d4d2a1f152d37823ec2c0e1f172043879441422e1950ebd8241c168e1e270633b96543f3a17550f9e87a342ce9e595ecca87b3c2c120a090458a87a4ac31d9958bb887bb5940a7371684a8c225512afa950f0fb9ba59d29e1958600855ec152e96950ba0a47e412ce15a10f7d8331c2cb1ce9584838789c2cae1f310469820132d2b157b054b97fbb4d2b08c52b078a784b4ddfa9584008214c2fa21eb30b78854942b761d210665876041036a6a4c94aef254181e0869718287bb59c0208cede4ac21a42cf25d9f047d8599c3d2e91f904de875d42aea1f550f018270c118a16590fa3823ec2c0e3ee10bfa82543512b08010f04a39042be235d904f874256195616ab0fa585b2c2e7609bb041d85acc3d661793269abe0e35e2b080127b3afbe51c821d817102832a41152308953c0832ac6df21f4b1bb876c57774a089531af7ac56b3a291f8d58ac26f42cce1e9737e2a47e43bd22dfb0aba78c5612961d4b3f8f70c563f665c8b61d27f4563e2abd15910087b5d3a2b08fb61d27b4562a3a09aed68afd4542a3a1fed065f7d4563b9e0bed0be7754563f1a4bfeca8ac7ad54a29e5158f62996134a2b1fff6c8a879bc3c7e961904ff764563d7a1fff730a87a542efa1db70b5787f7c187ec1150fc6a0455bc29c115ebf2bdf93022b0a4d0aefb72a5dd51de1584e785d14b6de1f8d05268577dfc92ff716582a7d84ab09e6158bd987ffd782a1e730fdd87d2c2e76b8f9063482abc3f5e0c6f690a9eb042b5dd2158666bf9244402fc150fa785d14c0ddfc1586629a633782b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0104de87ffc2f2a1f9505cf820fc147efa2d8434abfe3745bddcd79e6b48b5c39a0acd4d66823d4118a164b4916748b62ebee1ccc916e70b5845a1d4d7ee6708b63a9a461f5dd28570d2a9a9404ce16c30043f660c250512858943c4a1e890bb9821a4159a16792d37823ec2e8a1ffb0b0382f1c3f2e09515fe682c44104287cd60168787c2b861eed28f6700b63aea9d8d1ec08319b7f9b09bd3cee855ec2df61d7b0f7d82d1c18ce09977a7aa47e43c06165904e1855d30f9b0c012987a87a416229d8d0fe085f0523f2c5b50bfc7cf363f66089d064e821a4159a9ccd58e687cf3079b17157ee6c2254f4deb6cceee6c2b7c15fee1ccf6e6e9734173e083f4c02a8234784209870ebd8319d2a09a5cdeb66ae7338b9b1f7b0f4ba47e50231b9cd8fd9b8734113a0c9d5766a4735790a9ccd58e6c2c5c896691f8c8e6c753496bde1cdd44285c54112a3c210ec3823ec159a5a6ecf66e99042ba25130d766c21e417ddcecd8fd982274193ab654db66c2a54e1fdd6cd8fd9828943c4a0aef043c821a4159afe08dd66f6cd5dc19dacde652aa333359bb235062f7ab363f66089d064e820fc19fe16ff055f981742fb6083b0fa585b2c13760c7b5666a7336159a16794a666b3362f661d6d05f6879fc2ba631890659653376caa0b170f8b875ec11f6157b52a66e336137a1fb304d18768d2811a8cd8bd9981742fb6083b0fa585b2c3a360c7b18c0879cb819b09bd0462b0e9411f616070ec385a9c3e2e1f970f6b85f5c3ca209511100a16d5ba9a1611056482044197a6aad4e0c87a342af616fb0ebd87bec128e0c6704cba47e43cb2c38d0f3a60d362cb20be90bf49ed73ba9b08490b32a1ad42d29ad4db5f7a501411f616670f4ba47e5d009954db5f7823ed2119a54d8600ba5341379854d8600826f4598208fb0fbdba5363e8e16670f4bab7e3129b16796bfc7c536180209bd0fff82d042ad21d690b9b8303c195e086f0537855bc3ede08410f7eae1342b869e0d04d7a5134183a0acd0434859e418b20b470ba387d1c198e1d7b0bbd823ec3df60987056b8769c2c0e1f1704b3888043ca209517a26879d43baa17f50f088eb841979f44d8f468764464820cbcca26f4415471a0b150b8a9a3cc41c20c58dc26ec1353c1a09af6426821a5f4a9c84d846787b14159aa38cd826c75b5271a164b4f06826bc2a3a08696a8a859e5af19df8d8400876c57c0a0bd10be8876043cf20b2162fc75e36118a53d105a385d1c3e8e1d7b0bbd823ec130e09270b0387945a71a1d91042482a94e161d38db9ce82cbb271baa694f06bb453471b0869157070e3610860a18c1c6c7a3c2cf2918cdec6c23ede2023ee0cec6c25443ca2520d5280a06131b1b3233665a7d636110e16870ebd82bec2af60a970463a47e54e09f98d844385a1c3af60afb0abd82a5c3cce91f940c27c6366112e28cd8c6c7ffd3c1a16bec8c6c2ccd8519e18dff46a33e4135e0acd5f207fa37bd1a152f23ab77a37351aae8d7746f3c34119dae8d8ba6bb81411f61f470f4b87d5c180209bd7132855a43ad208590ae185bb5c6099a8d851cab833d51b0aeb0b658306b951b08010b40a783410edb28d8400826053c1a168ef146c33b5090215f0e146ef2342d5e9e0d75866f237391a0aaf558667237a11af08d7c468267c2c7e1d3f0f6f8592c1046848d04f687ee52a29848dd4828273bf11bc88d0ae185d35dc0ae88d847d87dedc2c9c88dec42b8c13111bf48571827c2363d2a9e0d04ef742363d6a808cc846c599c3d2ee804d046c3005be1a09bcc046c3004137afea56f86c5e543f2a5d5720106bc3611eaf134e786c7af5c61a097d0abe825bc127e0bff6d86955dd3c1a15c3598687afbb61b930d470687afbd61bd10572826ac36100215814f06bfa943d5db30de08c823ed0349930d8ea69d1bbc61b080176868560418d20aaf05b79bdbd3c1a1eaef686f04354a1a1e950b57b3ee4dede15df0f6f82934b9dda50dc28685d359c01850df486a6434dede9e0d7b7c664373c1a89a4f486c23d5221a0c0104de85e543f2a9e0d57fc644378a0a15c30ba6ac593821b09bd06018280c3dee0b3f42d2678363d6adef4f706c2e457de9ae0dc706a0cd555498e0d8fffaaa9411f616070ec38591c3d8e08270b5387b5c186e641f52fa87bfc2bfe0b770427b0034105e1fff21cc82055901a1d6d5c7c96f442fb6083b051d87d2c2d9615cb0e9585cec2d560c7b04e58c224a2a223f14c0682a94113e0945360766037d56a15590fdcb37d3901b65bb58068570da569b00d8fd9a441417661db30f859c343801b4399060082494102aeb190aac87ee50fea403b0b04828243e9208490ac8821c410a217c13edd61fd62f661fff0eb6ae3e4b7a217db041d87d2c2d96082b047585cec3cf6176b063d82564a2a2cdf505528227c3ce60c537dfc93c739beb1fff2f6c9d95c3f1a1f630f098598c87fda5f5a1cc82054a8de1d1d0eb6ae3e42b860b190b2c82d1c3af6157b0513979dd88eab4c10abc87a442b225ed0ff7ac7d945675bef58ba687943bdeb08010f5e87ffc1666164b0411b829418d20a690b34879a412d21537059b85fdc101e172f0f9782abc3f5e0c6f0b37879bc3ade0b6f0f80859f410d2ecf50fa785d1413da16796582981bbd9eb5c29728a6b3d7c9eaa4f4e67ac5515e6ea0acefa7ac77a4d88e17d8ea7ae9215890994f58b3ca5453c9eb0aed4b0c693d63b9e09bf0f47826bc13be1dbf0fcf831dc2f3e1fa90fdc859e501e9b0f5847a87d2c2d961fbb0aadb03d7ebca164cc07aeddd5960a1ec547baabdd43ada5576d7baf8c15aa2ab4e4c7bac5515e6ea1d1edbbac7e358eea1d6d524287b14aaedc775f182858743fda1ec52ecb88805dd5208bf5d3882135b5c9f3758fd9b15d4113a0c9d0fd787f7c11fe0aff5aba82afc1046fda50fe787ea52c321d6d3d69a17936aebc3a5047d87c5c159a0869065e715d7db6a164b4a3a821a5b2eb1ebd0bd9bb9d43cfa097d0abe8228c194616a30527876f410fa1ebf41d28208c185e) (ReplayFast.packedGroup 6 0xc03054987a4c13e608690566859e5dada0bed0bbf9b51d972209bb0add876ec3e960ccb0b6585f6c3f76097b0aad823156cba0a1f616082c9c2e4e177b047d82ded7ad9b65d8fffa8973acbb0c0104dea49742f2a1f95042a82e7c188216410b7e877f5aa2a08690b3c8231494a2739d0a8f64977de5a0bed7e2e689765342f5e5404e85933f8bb17b30b3c821a4159aa89d0b2f9b51d972209bb0add876ec3e960ccb0b6585f6c3f76097b0aad82315874a08fb0b03a8a1415de29a1482e8b285abc9905dffce85ecbc0bb1ebd0bd987b4c3efaff9d8f3985e8c14260ae34ef27be762f661fff0eff8557c147eb18d19c5859e57eda8a9d2f2487ffc2b9a08c57ece87eec3e9609bb65c887accf1be097f042987e34113ed4ad61d2823ed5339fd9d8fffb1a7412fead9d76ceff5958b99ad9d8600826f43ffe17ef14d0a87e43f1a089f6a56aa67411f61f7b0fa387a5cdf8a91f941a66a67618021ebd0b0387945416a157b0b7d875ec3df60b4706338265d23f216590f2c856843ed2ee59062185cd43efa1e750bc98218c18aa3632e34ec22b5f13a171d0add8285c199608fb067582315b9398a9d8fff85c555c321d876a56823ec113e1e9728f6a47e5823217eeee4ec7ffc2c0e1d87514285fbc53421f8d505a855ec2df61d7b0f7d8265d23f24e50fc4ec5ecc3d6616b3269a879cbd13b0af7490e6a2762c961745684a8c2242cf2cb055f8e82b159a39a09d8f6bb92b413ad809d8b31a4d93fe3bf51d61d26fc773e3af8010b8f67c763c12cb9104dd87d2c2b5608c561d2823ec2c0e1d870b538794412a2dd4d0b8882b2419920c49650e85a541912175d05d2af693a63bc3a5047d8581c2d4ee51ce18efae9523f28364fe8ec59e5960ac51d052285514159ecd1de1d2b52b5ea3b08fb0b0385a9c3e2ee51d8fcb85f5d0b69c51de5c8826ec2b761f4b066587eec12f65075275690304b739f11dcb0c826fc3f3e0abf0434b8c142e9aee1cc08efbcb5dc3a1f8d0666a2fb4117dee1d8eb6bd8743abe96190bcf7d8763f72b8f904ef87e7c135e1ebf043bac8742ee208690ba2859e53ec250751100728763b0e1f171e10832f3643b74d10b25ab3d3243b0c010fff8790412821f610f70827842bc2163704db85ddc19ee09f70afbabfb43ada801d620e87ad52c31c41d863b85474126e164b0ba2821a418a216790603875ec2f8e1fb90462a919558320ab728f6822db003b1f8d6ff68753418eddfed8f5a83334fd5e1676d7f6e7835dada0c76c7f6fefb43f6e0a8f0a9f87cfc13bef62d0a8ea83b42b9dfbedc5f685e3c2c9e168f76b68547541da1df6c5f6c592cdafefded0ec48253c3d1ea0ed05fba0fb62a3aed6cfef6c2ccdbbd9bded848ea62b3bbdbaded055fa83b559e9adedd076a07b5cbda0cff0b7fb57b63f9e151d4c56797b7d3da1d6d0a8ea43b43d9e7f5f0522859e5b1d9e9ed84de87ecd9edaed6d0bfe827f411e60a2f0fd487534118ad76cc0f6c5e2415eebeed8afb824dc2a3aa56cf776c2475dad9aeed8fff827fc3bfe17770627829bc2abe0a3f0fbfaebb38ddb0b4d505abebb67b024e50dd76c592d3c1ab18d36bfa7ed43ffe082f407687ffc3ada7f5f0522823942a8a089f0b3cb0e95a95a08fb6f528581c3ffeb4ed514285fbb69db17b36d8285cec3e761f4b066587eec12f682850f39763b741dab0ed567a85474febe1e2f5e8ab33d361db091d3f579d34321db151d0517a83b62e8afd24e076c2995719980edd8c687ad57edb1fff04ff877fc3efea56d0b5f73db63ffe155f0faf85b7d4559d76d8517a79542cf20b3351b6a7065620208fb054387b9c102e0b570504a34d43d9a9d6d054f98e7c2a8afc84d1b6c570d86db0c013556bd2d5f709bd6d8b038761c96319d6d84b8874cbdadb1fb30fffa95b413e615f70ba7877fc159a08696a52695b63ffe0b4d74b687714136e0b0f7f368257bd2db1fff68b6827dc169e0adf7f36857fba2db1fff6f36833dc3c9e175f0f7fbf9b6cc3edba56956779b62c9616790fdc8300594da1ee104f085e04118a866d6a36823ec2c0e0a50c336c2944180e16070ebd823ec152ea6ad43d6729b63ffefcad49368313c2abe8d8cc936c3005955a08d1066882b442b12080f064787e042d12a46d0ac78231410d27d9f6a36c7d1c2cce1e975e9a691b611ea0869683687c5444020ad70f6b875ec11f60bfb060382545562a0b10e836e3eb4148a15450ba28243c17eeb2651f8b8321c2ef617fb0493b3eb6c9160b10c7d6f86b5135ae6ad6ed687bb5f75a08fb0f4ba1eb723f2c1acfdd6c7ecc3ff616070f6382f1c122e3ee1363782545dc1a62470ff98222c16221d590bec9f5d413d2090eeed6c7ecc17eeb2651a93915c4190e0a870b6e87a742ef608fb05c7b2004124e1e173637b2e44c48e170b0402a1404121d89ad8f6282b1417ee090f0f76a5803c35b15c30462a06b3835b9ead04de606b6137ae6ad7b56823ed3d5b0ba70b339bf143aea08430eea7dab63ff6160704a882d641621e6addec6a9ab6137a1f470b3387a5d23f215750eba8596419aad1f8e556e8ab5079abea50f8aab533a55b1f7b465664ab65982eb1542a668ab63a1e1f2f0ecfa62b3f95b1fff051b87adc16eeaf0d41e69987da1098cad8b3387a5d8159b4ade35a85963a95b1d8705c3b92b611f60afb0f4b9bf1523f27d66dc56c7ffc159a15fecc56fbcb4157e1d4d676682c5c3e2e1d7b047d855ec152e16676056e47e54a9a1d75058aa98142daa5716f796c7ecd6a5a0c250f1287a252e5a1f9eeb96c308dd729972dcd9682bbc10f2b12d0f6787ea43d8a1d4d5d6666cb7745a1ecf0fd487b15a65a0c5f0fa6b44d3a65b08f5060082b342cf25a6f047d87fec2c0e0bc704a887945f31a16090be0aff341621b52d8ba6b44b5625a08690b3ca22342b8608c541c68880415ae1ed70ebd823ec168e1f7b50b26c4b7745aedcce896f04b42e2a1fa97ee68773b825bae2d0ee787b15071a16794f2a9da048dfdae2dc71687c5512998e2da30fab533ec5b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce40ec41c7ffd11061e8f0b5f82afd420588838fffb420c189ec902e841c3005920608d1066882b442b121d890ba787e042d1208690566859e5dada1d6d05f682e3cda8ecb910462826ec2b761dbb0fa58332c2d9617db0fdd825ec2ab6ad030ac7af40d4606f5e50b0768c0e1632440f0e93bd194164dbd038fff85935738229a10b076b40e11ea8bed4b008243db2061d7b0e939103c2c1ec503adce8764c18c6905d7bae7640e17f60c070f13b3eb412a1c903d701b040b12071fff0547828fc2a7e09df5701a43734207ae03527a7040e3ffecedd041787b142cf28a3ccf01c5bfdc7ba0abed701c20043ffe17710ba2b27f42aee1faf041f87dfc11fe16ff055fa62b43ada0bed0f3fb5cb56ffa737165c8b5455940aa53536a3b4255e31a09bb0add876ec3e960ccb0b65821a42cf20b6b0af585f6c3f760c6b0675825ec2ab6df8d34da82315874a08fb0b038254417c2e003727e85f45b3f21d215f027800e3d7a17b37bfea7ff553fa170317ea82b633ffbee0d05f78a685c0ba6bb51d967dff76cba0958dbfec570c2f86605d756685f6c10760c3b4f6687d2c2d961ecb0462821ac11d61feb0e8d879ec2d56176b063d85fac611269b54a9e821a4159a167961d2823ec2c0e095105f0aa7f5cbfa9d3d04ac797f78bfa9d3d05f7717f61632165905a3875ec2af6ce41428285efb53fbbae50400727f63d7a17b30fffbdbf42afa08a30b5187ddc2ebe093f05ff87bfc3d7eb12d05f68231410d21679649e7dbf610021ebd0fffa7df414d209690a9b87cbc155e0c6f05b787abd85fad2fd1844832ac3e961feb406e74bf7dada1d6d05f6b93f4175dc2fd8e9782b1559faa3a50eb682fb5a9fa0baed67ec7ca5fdea16790566b0c74125dd4fdf27eba3743a5de4fd8f0485ecd01ba17d1042987fac10360a1b0fa58332c2b960cab0fdd82cac2b760adb0b78832cc3d620aad0644879cc3b3a0a2ccfbec7ffdf6fa1dff05bb8557c147e16bf04ccbb5b43ada16790462b94f5f579fb7d84ccb6df376fb0bed76b676df61002897d0f5b82edc3dee16010580821dc10d20acd0b3ca4ab43ada0bed6ebe879db7afb17613a8b775f6118ae57d302e9039c17761ecb0fe585d8456f6c31d0f9b795f62fb60c3b0fa587b2c3fd617eb7e8ab3474196e953d0b029a6d312fb09bd0fd9a79f4180609f30edf821a4159a16796a52875b4118ad73ccf3ec21a5fb7a0c0104dea31f42f2a1f95042a831042c8216fd0efebd8b4baae1d6d75aeb42f42fb6083b061d87d2c2d961ecb0462820ac11d61feb0e8d879ec2d56176b063d85fac94a23089635e8547b18fbef2d0eb6bad75a17a15c30bed820ec18761f4b0b6587b2c3a5608eb0ff58746c13761e7b0b55831ec2fd630890462859e5677afabd0e8faaed5dd4a09ef608c82c6414ca08fb0b2c87b5c168e22010ebd85a54144e1d270492855e505826f9d220785b4c19620cb30bbc85bc3677b0ac57d5eba2343dae2201793a87e35c769fdbd8fd983094144a162505cf87e7d9eda1d6d0b3c82b35d6bad0bd0ae185f6c10760c3b0fa585b2c3d96082b047587fac3a361e7b0b5585dac18f617eb1844b1af43c3e0ac561d2a87a411f6160704a894834168e17470ebd85dec3a4e3a5f044cb26a41709c6bdca9ea4af4d369fabdd85ea32f5d6bad0bd0ae185f6c10761f4b0b65823ac18f69cbcc95ec5ecdb59aa8cd05b285e9412b21e7305c993c73397bc3a5047d8581c3b0ec6ecc65ec20043d7a099505ca834041102091f0be88214c2c5a1f5b046d87d2c19960cab05e582cac61127fb6d85ef52b52179d0bdb02ebad73217b1fff605ebc4f4187dc0bdf5ae8570cc0ba17db041d87d2c2d9608eb063db0e9411f61607637675cf6137a1fb3054987a4c3dee1d4f066f82cfc3c5e164b0ba2bad742b86605d0bed820ec3e9616cb0e8d879ec2d560c7b1844ab4f4143e9d3dd86e82d951a79ad3de16082c6569598d3d8bd996d5c3ce61d935202654f62fa26548f29ec7ffd0a7a08690eff614f63ffed93d043487dfbb27b1fff549e821a42abda93dd35aab863927bb13d449ef52b5e27bcf5d7f8e6c4f6ec8e0c9f0ae185f4410a61d4d3556879643ed2152535aebaa342df1ae3d8fff85dc5347ae63d0f91823fd07da1efef31ec7ffd147a1db70f878267c187e1e3f676e668f63ffe0aff0bffa0fb42bfd8a3d84de87ecc3ffeffdd741e8268c2b4615f30ef982d7c13fe1fa90a8eafd742c961d4d047aa79551fba0a9f0aa2a8db5307a1d7f0b6e854d5096a2bd304c6660f62eda9600f41ec7ffdc7baed6d0eb685474103a095f0aaf825fc2c96e5dd77aeb6f73ffbb1fb30fff85bcc3dee1d4f066fb3b743bfd8fdd8fd987ffdb7ba15f30ef9827fc2a3a1d4d4f2aa34d5c68a0a86edeec7ffda95ae3dd76b6854742abec3a57ac6823ec2c0e83dcf1eec55dc2f1e1e5f63ae60f77dadacddd053aa47e4132e1efb0b7da82d39bbb3233505a91a3c2af61d7b05a3b2993cbbb1fff044f855142f52d9dd76ce85fbbb3bba6b561d2823ec2c0e81dd0ae1981742fb6083b0fa585b2c11d60c7b6376607763ffecb916a8a9797c13761dbb587aa58039dbbe6dd0a8ea4375e1baed6d0fefb0373cdbb1e2f0fe787b3c2b9e09cf049b82fdddada164b0eb6ab45531ba1d79043485ecc159a16797e8e981742fb6083b0fa585b2c3cf60c7b0462b0e9411f61e730b038229c3dae1ff3053194afc12a2220105e794c75862998dd8567ba376158abb5d646ef3d742cf2cd1cf86ec5e257dd9b0dd8ff287c94fc6590dd8fdb82a3c3e7edf5ce06ec5bfd8eb980dd84299955bfebb1eb577766fd772b4ae6b4efaefd8b42a3a15cef7aec2255a95adea4e7aec3255413a2200fbaec7af43efa2ca10f698284c4c621f32e3aec7ffc3f1ed5ed0fbf6ed76112ad4ad1e1066d763adaed6cf5aec5d157ab9ab5dd9aeaf7b396bb08690566859e58199b35d848ebd8b3a6bb1fff0b5f8277c137e0abf0f47876fd0239bd5d85998592d3c1aef9d46ae876fde2398d5d84de87ecdacba) (ReplayFast.packedGroup 6 0x1ecb0415823ac3fd61d1b0f3d85aac2ed60c7b0bf58c2258d7a090f0b3c82b1546069d3d0b076738f3c1a1e8ef671e338c19fe1fb978516338e3ffee4e3051f854fc3e7ee7a2f271c7ffd66c6b8e30e89b9e8c2bfdb8e38fffbdd8c3dfe1dff061f87ffdf0c616bf4871859e5bec590e38fff829143d8a09c504178592c3f72c9fcefb1c2ccc2c961fb90fffab80dd07a082efbb1fde8d2ec61ef773d165d8f4ec616df73d169d8fd6c69e0d0fdca828c3b7e1e2f048ebdb0bd6c7151d4f0687afc3b7e1fb973e16cd8e137a1fff0bfe87c8c11ee1e3f0bff827fc10d2ad630a8eb458de239ad63851787ee59d869e0d04df82b342c96605d0ba285f6c107616790fa585b2c3a361e7b0b55831ec61129d3d60768207ba2c7151d0411826fbc2c709bd55d1a998c3ffa08030f9182bdc129e1e3f0bffae18c145e9e0d04df87b142cf21fb9451e6998e3ffe8a630ebb87e3c10de1fdf041f87dfc2dfef3cd46d16298e3ffef4630b9b8303c195e16af053785dbda946b86305dc85ee4119e152f043487b15c62aee8cfa31c3005c8c61d410647b228bc8c71fff6c31830fc147e80ecfc31c7ad56319b8638bb8ab68bb0c70c010434b818c128217b704fba418d3c1a83ed063b6418fa7460936f031c3004137a167967d187a542f2a1f9505cf87cfd3c1afa2ce7d1fb68d6f46f7a3859fb9e8b6f4797a34f0687e7b2f4708c553d179e8e3f72a0a2d3d1e1e8d3c1a1dbec3d1e828c2f72d3234f06bd68d960ae18cd5d1c74dc176e1577047bbb68d9519d3a38fffab68c2f6e0c8f0b5787f7c187e1e3f059f87ee54c45eda38f5abb5b35b4708c50fdca568b1b479e0d055f7d68e3b7e08696582b0a332b471fff6a51ba68db3461f23067b8793dc945d9a3e7618570d5345e9a3867fbc28b53470c0178d1875052945f1a384de87ecc3ffe92a30ffe877cc15ee09ff4f0698174137e17db041d87d2c2d9608eb063da1a8c159a84a30b3cb6a8c662a3340c351c3254152a0acd695176a8e18029d8d0b03823ec3e8e16670b2cb6f144201d2a3fd76b0db325470b330fffb728c2eee164b4f0685d15edf9dca386008592d3c1a17450611b6df418ee094176b67528e12def14cca51c253d9145e4a3849f82ffd94461efec251c3004112ab6cd047d87dec3e8e16677dc27228f3c1aed6d0f477c28e3ffe1d770fc787dfc2dfea0a3d791855dc2f1e1faf0fef820fc15fe9e0d47616bc8e1002fb230ac085fdc155e1d6f4f0687abd07da1f4f7faebdb0bf6471ebd0bd9a788c3afa0b130b898224c15be173f4991b4c8f3c1a15bec991c7ad42c96ed6d0eb6854742c5e17450659856ec1996081b5c56821a42cf208c56291b3d742d3e17d122a47148f624615c361d2823ec9d5a6aad0ec387965a63a1f69406e85a7b62474ead61d2823ec3b0e9c19698e8e39c2d3e0c490be89f26b3c4708015311832042d020bb74f06821dc1666164b5701a990b4c471ebd6911825f4149e093f6511830bd3c1a83ed0f5f7288f3c1a1ebf7b61824756259d223ca118743c3b3e0b9f6761a308c2ee29e0d0fcfaad742c960c230ba2a79f318471ecf4f0687e7c2a3acf6cca11fc08c3d6ab28d040087af53c1a1e9504ca87654172a0d0104408208df385f023840087825cf8609810ea882d44111e1e010b8085a3d9d86afc341f6877db5f8709995be187d2c2fb6605cdbe1c772c3a569b5d5ebe79f0f77861e9504efaad742c968902dde1f970c2b86cb5d0f6fbbcb5c786177104cc8592c1666174544be78f0e3b9e1fa9302e8592c3d8a17db041d87d2c2d9608eb063d859e5deca2201059e9794415ade5c3e76187b7c2c96acc3676e7e70e3dbe0b330b25adb0d59861545052282794139e091f0fd4bfb0c192a22010f6b823ed0bc9fec3f761833342cf281156cba7bb0e2bbe0a4d2ef773b0fad86e6c2c761c592d7e85f6c38b25ab80b6d87164b602175b0e2f120b37744e79b0e2c961fff796185544111e178f04278593d3c1a168f41f69125d1285f2c3860087ffd99861d410ec4828dc101e0c4f04a7a78343d1e83ed05fbab30e2e8ac042e661c26f43f661fff586185ff43ffa15f30f37827fc10d29e0d04dfa250c148a17450aa2828bc153e167947ee6c30e3ffeef430abb87ebc107e1f7f0b7fa78357e870abf4f01af7b55c05ef438fffa350d12860a4543a182abc18de9e0d0f57a0fb42e8a1f4ec3a1f0d0c10d2b34305dba2d0c10ee83ed0ba2878db16871eb578d4ab6c3668793434f06b4d7326871eb50599ab80d9db9c3438fff877fc147eb18d0f5a82ccd5c06082f0b3cba0f31a871fff0fc6a72953286854358c6823355dda1fbec2a1c2b34199a9e0d47f6822fb32871fff0637a7834159a1eaec4a1c7ffd3c86c6430bfb82abc18de1e6f4f0687abd07da0b33570187d3b3c8708010fff83204176e0b77047b82ccd3c1aae036546a990f07da1e36e321fe90c111ec042fd21c20043c121fff6821875b571f2ca054021b010c16a21f5104278593c2e020b095dbe854743b1e5f9d36a3b2e4517060ae504dd856ec3e960ccb064d85b6c3bb61fbb04bdbc10c11ea090d0f5e87ffcd02e164d3b9e878d3e087098f414296e73a087c0430b27a7835dada8042e021c2ccd7f0580438599aca357f071fff5ec187a54191e1d9f0fef830fc3c7e0b3f0434aee0c3d6a94f50eb6827b5a9ea09ceddc1c7b7d07dabb7d04e782f7c19dac382c5c1c256c2ab61f4b0b6587eec3b7637c90bd970e0e133216790462beaf37b0709bd0fd987ffd3c1a89036c4185ff4134615a30ed1857cc3be6094f04ff826fdd3060a2f0f62859e55c79e983843482b342cf29e830ebf82fb49d5a15350b6e826356caa08e76a30875ec180e9b34cf41c22b419daaa83735a85734da8ecb913bff826ec2b761dbb0fa58332c2d9617db0fdd825ec2ab69c82d541db51d972209bb0add876ec3e960ccb0b6585f6c3f76097b0aadab20d21da9c83b75ab140c103dac838fff831fda906081f607a8a683a9079ab5053282c6411f61eb90fbd85f1c61ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x159f0f2f8257c3abe0b5f046f8337d48269e0d0bcf6904e3d6a83ed0b67821a42c96e813302eb004bd02717db0fa587fac10d217450b3cb804c158a893cf009c587c2fa2407ae009e6d75c60a151d0b6785d155fc60ac5646e6bf8f6ff2161ee7f1f858c3adae7e30b5785dbc3f72d4a2f3f1c30043ffef1e304a087d843dc209e10bc485edc2eee0cf7057b827dc2bee921d51f1a783418eda3e38a8e824dc2c961745302e85f6c10760c3b0fa585b2c3d96082b047587fac3a361e7b0b5585dac18f617eb1844821a4159a1fb9635e82adc158aa464f8f1c30043ffeece30ea08334415a20a3706478313c3c9e094f05a785d3d39c6151d05fb8592c2e8a1fb96761981742fb6083b061d87d2c2d96) (ReplayFast.packedGroup 2 0x10021ebd0fffa684c2b020c690534825a42a6e0b370bfb8203c2e5e1f2f055787ebc18de166f0f37875bc16de9e0d0f57a828c177217b90ef282f943dca092f76b6a0fb5328608690eb682fb43e9ec31d05d7b93f4c0a99a138f0487ffd442615510f84858dc3fee084f0b278753dcf45a2138fffb3f8c3b8a09b70587822bc133e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 126, 136, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 126 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h121, h126, h136, h145, h155, h169, h183, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b68 b72 b77 b84 b91 b96 b103

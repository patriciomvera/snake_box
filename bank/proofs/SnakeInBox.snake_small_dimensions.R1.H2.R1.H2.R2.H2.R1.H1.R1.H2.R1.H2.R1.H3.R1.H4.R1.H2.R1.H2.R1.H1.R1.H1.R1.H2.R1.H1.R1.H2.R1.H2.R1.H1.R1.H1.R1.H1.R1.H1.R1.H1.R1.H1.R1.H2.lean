import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 31337759285257)))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929289) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10403078283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 92919941079177) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 1630279) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147913) (leaf 128107132035209)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 112713566560397) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 64327672078421) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974708232082422267924)) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 121510599237781)))) (.fork (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 135804116164807) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 141303956283625)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4342029)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4358509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4506089)))) (.fork (.fork (leaf 4440557) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 40401535092)))) (.fork (.fork (leaf 40535769206) (leaf 5702213)) (.fork (leaf 5784135) (.fork (leaf 47518786119) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5882565) (leaf 48995361355)) (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33a98600827545e1216191fe482bdc4c520bcf1254879942eca0d650f778787c3f320b95048e835043ff21ef106da82e2249531f8904ea8a9246e220db919b88322c2d160bd10be885ccc15661751117887fcc2f9609c90b9487e442c6a2f51052a829bc6c531e4505c2498a61802084904ea835143d320be50ffc8a4441a820cb50f14833c42c3a0b889fe4c3004109209d518a482f3c1a8a16990f4c87fe452221eef06a087c543c521f650490826a44592173304b982f442ea22ad1065f48b2610021f89059987fcc2c960d8104e485cc43f2217d106b982dcc2ee608b3055987acc16961df30fe585b14161216350f9285d1262930ce515248dc441b720c8b0b9987fcc7be12a49840087e2411d60aeb0b7585ccc15660db304b98322c181609b305e885f44157222f10650827243f220d809ec4c30041ac208e91238832bc5612173304b982f442fa217510bc888b442f0e0c47052d8236c18b60a470f7d8bc243f820d41043085f34197d2f099a68827526e130c010688858441a812b0986008212413aa1ff304758d9c4179e37111ef882bdc1a22161106a08316c12b60a5b06ad878ec2f0e08bb116885e4412a217d10f148cdc419d21e650bb2835943dde1e1f05788247447e3087104c44f7c63f120ce519b882f442fa21791116885e1c188e0a5b046d85cec3df622f11978c7ca4139122f184248275413520cd10f14829bc3c8a29109878c237416d6176b055987acc2d16091b14b84adc61b5209c899b8c237416e61f730559836cc2d160d1b14b8c26e41b7209230f7e87ef41879367186008784416220d41062d8296c2f0e2c71847a8d1c6153a0acc9238c300419f231311b5882f3c3c220b1106a08316c14b617db0bc38e6c445a13db185e885f443ea2085106c04e6c610920d510b54823d415993eb18b4e8bac614ba0c529b58c20043f123711185885ccc16661ff30f4d88e441a360db31458c7dcc586130b1846e825cc19160a1b0be88248c2e861ef9061e87bf43d713d31941885ccc12e60c8b0be887be41b713131840087e2411d60aeb0b7585ccc15660db304b98302c13662c3185e885f4410a20c511e884a0c6100208dd0599823ac3d3623910f0d82acc2d160db904dc824641a320d81066c830f273a3096b0bb585ccc3d6608eb0f4d8246c4da3371111c84eb4611f629109568c58342f9932d1860685f3245a308f50f664f34615ea0d409668c2ed4112534d18402822d42ff138d18f4c835e251a309230ba187d0c6ca13f5184b985f425ea30801064585a2c2e660ab3059982dcc1b0208d105e84d54612e61f730b99836cc3d360d1b11c84f94617861743061e4d94611ba0c9305e185f0c64a30c3d062982bac58a30ab306cd4d1463f120b690bb48272250a31ff306058282c2e660ab306d98286c15d6179b11c84ce463e860c5291c8c2374192609230ba187d0c73230c3d0ee18314a63230c690b2e48646133a0c529f48c5a2c5d230ab305b985f424d2309a11b804ea4672221e1a9548c3034197d32918b998772a45231f890ff98262c139217790628857e43ba2084b0459835ca5e230a510ee84dc4611ba0d031a304ec4613aa0d790f3c825143e713d1184e487d441b01351185b58304c72230ab3054d4a446422209d49888c2acc16d52111842a87fe27c23176b0fae4b846176a28609b08c25344c230a5b0b434e84618020849066e82a4c19460aa30f51857bc1a3e3fe105c48e5842f113fe18600827543c76093b059d8296c3cb608db062d8281c114e0d41058985ec4156a1e2490f0cc48441013ee18fd8878825dc30b3306c04db86171209610f1d8296c3db532e185498d48411261f130fd1893862dc61f529c70c2e2451c31e3b059d8296c11b60ca704538aa824ec316eb1db0c36cc13652b6186ad85a9c6a412361866e87d6c42c208db05e385af272c30af114b0c36c42f623d0090b0c2a4c18b6095b10d08296c1ab616e3069385a9c3ea61fa304494d1863e060c3c9230c5e2470c31fb106a04a1862bc61f129830c2124171217890578826c43c5127a18b78878a277431733050d4ae862be2081d05c448e8611c215e106c04b6861ab60afa9ad0c5ccc12d525a185cc83664534316bd18d0c28e41a8121a1862d8256c14b60d5b069385a9c554335210f894ca866a4208929150c2374189608eb061e87df419fa08849450c23ac19d620a18b99822cc12d61e6b1390c59743eb93b218670877841b0133219a9087ed24643091b0b1a87acc3f95352184ea82a4c1a6609330fa94c4864a0215c69090cb8843cd53e218462824925c4308b306754d8861b320b9916104e8861ab615c69510c300419ba1e9904cc8b0861a8234218b5e890863eb608db05e34a08614b61ec69810c5b647b812021861e8ff062e6608ea97e0c29ec12f137c1852d829ea4f8308b30b0d4ef06177a0a1295e0c27c4171133c18f6388f0614b61e3a9ee0c2f0c12460885050d85ccc189529c1852d85cea63830b8910e0c33c43c513ec18595877ac171a0b7504614eb06147216bc9560c33743f060d830b5e4f306698209229660c286c124534c1846e82e341b1a0b750b7e830f2418317d904bc4fd0614b60c5a97a0c23743c060b03061e4ed063f120b1d06494cd0610920cdd040a8575c1a1e171f06cf8317c130617830b5e87b1c2b8e0a5b06ad878ec1176224185c485e242de20bb10f144910611ba092317c085ef4187a16fd17404be0611ba098d0b7e82032770308dd05228248c4b020add0bde820346e012581846e830f43dfa1eb904dc85d9415312e8186c6823b43ee926818fc48324c3f26085304e448a063f120c3f064f8272269030cdd0f3e829627103173305954a2063fca09d49840c78641b712081866e82e0c3d0616bc9b80c30b41506098c9d80c5e0c130616bc9980c34ec2eb6097a9e80c35045a031e2904ad894061ab608ba9c80c337415260a4304a182fe4195d2e01840087e243e9e0ccf0ae78360413920cb31600c2acc18153401840087e2416661ff306c08237c1391) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d58f7185af271ab1e0d0b5e4a35670ca0986986ac33741526168704c38296c2eb61ec7065387c9c2d7a3d558fa98d48419c61f1292aac33742d7a3ae51e4a87b1a42ab0a5b06534f9562e060903061e4d9562da608c2932acdc4474ab27611eac4a956442a0a7a992ac87642c9922559a2a82a4a78ab1eb30bb98774268ab1ec70ae38296c1ab60d270b538b6527f2b0c010f89886843e4e175b04bd835e412f21e9918d04b6566a421f53057187c4a732b0cdd0b9d822ec602a0a5b06ad829ec2b8e0d7904bc8266475812295843187d4a792b0a5b0bec8bf02692b0893124ac298c2d7938958f7187c4a512b3d150b5e4c2563daa1f52904ac296c2eb60ca70f938aa824e2b0b9d0ae94ec5613421eb8958ac2e242cca2315910a878ea7a2b099906bc4b4563f560d9c9a8ac586c4a2b08b3043583672522b08e30ff14c456120e211586838296c3cb61f0705538cc82742b3bc104614a856143632158b998b092442b0a5b04834f05618e21ea8960ac5f0c16aa0c84920ac21241a7e1e9f0f144c0561802173b045d8296c1ab60a7b04ad8a19257cb1e9906a04cf9668a21f5c91f2c20cc3eb93de58fe18314c183608b304cd4e796474a173a94f2c28d468a236e504914fb962fe20c649772c5ccc13e536e59dd087fca4dcb35a10fae4eb9619ba2a210b5e835e46f821ec69672c324c13160c4b0f4d82de418a617c304424fd962f860c5297b2c35e412f21fd915104ed962f6a1f1295b2c256c3eb60d5b046d8b9925acb1e5b04634d59618b6095b0fad8296c1ab608db06938b9962d4e0bc7066e82a4c434235210f7182b8c112634658b5e891963f461f529c32c5d6c3e4d28659c688350260cb0a5b06ad829ec12b615c706bc8ee961a8217990b5e4ce963d8e16bc91d2c296c1a4d3da58f2d82c9a5b4b09d504a283514105d39a586008ea943ff20d41047d85f6414b609fb06c24ea9613aa0c5b0b2d8296c3cb608fb0afd87fe43c6a0b849452c5b4c18a530a5847e858ca414b0801046e8240c2e060c3d047585bac2e660db304b9826cc3ba20bd10ba08a4963ec20d809892c7a6c1b3617330559825cc1966315905e84a8966eb20bd09912c282c139122258fc482ca419112c258fc48324c3fe61e9b10c882722604b3d891e6c85e44798a2881057b87da44d8a09d5047a8c7143ca20caf1a4c8c4c46d62389898e2c30041a820c5b052d85e1c68e126c58ef68c5143d0e1e5b0fc38b1c2798b3005057b83004109209d5040e8b114195e1e5104a88e51419d21e290b9d822ec14b60d5b0b438256c628a0d409ca2c9114428a314584868d112428b0c0104248350418b6095b052d8356c3c7608bb13d082e22588b0cf915c24d11611ea0c4c9222c30041092168704c38296c2eb60c5b0b9d834ec63820d4095c2c212413aa31851e82832a419d20d510f148a7042fb5318586008212413aa0af5061085944690a0ce90f1485cec14b6168718424d2162f120d3b0bad8261c610b2a9106264821616660cb304d985ccc15660db3050d8366c2dd623909e82c23d42c3a21050f2d824ec3d0e3e050626484164bb208489f02c300410920b890bc48598415520d4106a88316c14b617da9a02c25342f1209871402c5d6c1a7530058fb489fe2400b08db06c34ffe658a20cb297fcc2bb43d3a3bf893fccaae467f13bf98b4e8afe64eb21f5c99fcc23d47ef20caf0f2885f4412e617330ff9823ac50720c0104ea8f7c4179e0d450421889a42d0e0d87052d8236c18b60d7b06a0825e418c226389fbcc33e478f23bd90be88c4c46aa12b79846e8324c19ca28310b998322c3b960a1b06dc826e412461fbd0f7e87d0c2df20c3d0b1a82bac186630989e3cc300413aa0b81051085f44626209730fb98fda42e660db305e787a6c1a3623910b018a1a4143a168704c38361c14b6175b046d821ec3e4e0d7b1d888b8441af12ab98bf08c564179e0b330659826cc2e660ab306d9825cc14360d9b0b75877442ea208f5169c87944195e283911c84b4e6180209d51bec832bc1a8a08431434898e42d0e3f4106a0498e6180208431434828741b0e08db06bd825e43cc22419065f4a0e62c0628690f438796c3f0e34709becc33e447223bd98b018cf6257b30aed172c4cf66109208f5143487a1c3cb625d98fed87e1c1aa216a9056648766121a0d409f6cc25ac2ed617330f59823ac3d36091b144c48b66474208009e6cc23a46e322299142c4936658020aea9c6cc5d041b0128d985e185f0c187a0b4306294bd662e4a17449bacc36cc3ee527598fc48324c3fe61e9b1758827227ab308010bb087b841b0125598fc38796c3d0d295990e08350262b308010b7082d841b012e598fc48324c16660cb30b9982acc12d60c0b06cd87a743eba38599f588272250b308f50f6685e1c3f0e0a5b0f2d8316c2e76093b0f438966415ee17e1113482f3a4b33084904ea85874189a36991f4cc33a415d21e289b4cc3004171217890b308e18265330c330b1a48a6613aa34990ff282bda693309d50bf08e2662fca0bce944ccbd044721309985598366c18a53f198b4e8bc6610660c529b8cc9ba445a1271984e4822c419112b19862885f4266330c010f1d834ec14b6175b062d825ec130e0d4104bc879843c992e198f2d824ea6c33080105768322411120ab106b88360278330cfb160cc796c2cf53419869385c4a48331e4d12f485f3250330a5b05234c06612d6173304758dc4461e137e9844489fa615661df29df4c200412d6176b0b9987acc166617731ed8497a64c220a469cf4c25ac2ed617330f59823ac3d36091b11c849ba62f0e1f8706238296c3cb608db062d85cec13f60a47049d87a1c3df623689fb4c25cc3ee6173306d9823ac3d360d1b136848da667520caf18988a5a417a217511dd44a5a612e61f730b99836cc3d360d1b11c88580c50d12a69844485ea43eb9226984218a1a278d31f8904b985ccc3fe638698f4e8272250d308f5050e8253240d30c0106bc825e41b32083906a04eea665a20cbe95d4c2ec42f11) (ReplayFast.packedGroup 6 0x17331b81c25cc17a1270384d08203276070db904dc8248c16321fc305ac836026a070b591fde4940e19420d809c81c25ac16d6176b0b9982acc3d66081b0b458246c540709b90491834143f853c038f6282714138216b09201c25ac7007173305994a00e19ba0bb10bc4878ec16763b0d052d8236c14c608630f6385af4691a34ac9afec256c1a8125fd8570881d273fb08010ee082a6263fb173310fec59ac2cb93efd8459879ac2cb936fd845d8356c12b615c71eba8d23473293cfd8400825ac2ed617330f598582c2ee60a690ee882c8471b1377d99e0882024efb16191dbec21c43cc60d2506038281c14b61e5b062d824ec6e12178898bec29a42e66160a9f3ec27542cca21151b36499f6123e3a7d84388798c58f9327d855285a943eb21f70963ec57c42bc6384c923ec21c43cc6394d1d868f5d42f113fbd9366836025f7b1635194882cca4f7b375d0f144eef63f1239bd0b1a822a44d021ff31adec5ccc3bd608c29cdec2f2c537b08b305f58230a437b08a90b1a4faf63eba0aed0f76836745a2a1e3f0435829ac2e660843045987acc166617cf054582f2c2fd622d91b9ec58d4118616f906dc4acf6138e15c70f2d8356c2bf6177b0fbc82612727b16a106c04a4f611e20b08989ec25841a81213d85038b86413112e3d8b9987fca6c7b248d1040498f62f120b890bd88c8f613e20d40911ecf95411b93c3d9888877ca587b1709064482d9411e1383d8571878ca507b173b165a8296c2dea168706a385b1c1a4e363495eec2d9447b933dd8bf289cd247bb08010fc4823743bd217e90f078263c13921e5505b8832925dbb17331a004db7613aa08d505ec83004769a15e319ba859e43f820d410ff882e842cca178505838bd761ab61dfa9baec27542bc60cd50bf88599266bb0c0104ea83374128a0d7904bc87f642fb23ba498aec27543d8e2255052d834cc5069265d8459826aa74bb3c1d06c04a97618020cdd0b438349c2e26341d04318298c44aa16bd0f06824e42c9a379d8f7a835024f3b08490b9d821ec120e1f470f1485fc42cca176d0f06824341671319d8424827542e6a0ad5066a89a7657aa1e289d4ec3004109209d5066e82a4c5eda0d2705938296c3cb6173b05fd8241c3d8e0ca70fd38281c3c5235210f1985fc43ea6166506328218c3c7216390fa285af41a821f95062c8e8762ce20d24950ec5cec3c51321d9a0e88e946be93c1d8fac85dc43d49341d866e85c4c3e26086305318d48444aa0aa70b5e8796c3c1a296c95f6c2a7410d933ed846a8f7b247db0b710b524f7b618020849066e8bdb41a4e0b27052d8796c2e761ec705a3878a471da1e390b1c85af41a820a630b7a831c410d938ed9b368d7d414e21e630b7a821b25edb0cdd0b8987c4c10c60a631a9088954154e16bd0f2d878343c72296d86138280a62db1e5b0bad8341c100e3a6c9b36c2fec120e3a6d8fa28219254db0c010588878441a813c6d8600878ec1a7633b5052d85d6c2dea0c5b04bd8261c2c9a0d79048685e641a8133ad853d825ec14b6175b0b9d834ec555a2ba90f144c6b618b6095b052d8356c3c7608bb15d08aab610923e9904ea48ab66e121f5b1c968a2b2695b0a9304538269c7aa928ad84ea8337418b61f5b1e7a8868414b608db04998338c1a4e0bc71a4a4b4b66e121f5b1ab28e4b611b60bc710404c4b613aa0cdd1016833a42de2338d05c48298c10c61e3b059d8895414b608db0b5e8329c114e2ed49016c212413aa0cdd14e68298c10c62cb5112a878a42d7a0ae905d887b8c51c2178894e6c212413aa338d0bda82ba4741936cd9ca68f5d24d9b0919058c83652559b0965044a858d2459b09d50af88578c11aa0bd90b328241c1a0e0a5b0f2d829ec138e348d19ba4ed3614f6097b135a8296c2eb60a63065387c9c6541394d866e8316c12b61f5b052d8356c11b60d270b5382f1c6a42348d0f898f3d411260ce3124a4e13662ea09889426c212413aa348d19a08571c19d20ae906ad822ec3c51338d99068af0462193d8d866e82a4c491a348d1d468296c194e35210fa982b8c53aa3f95144a4ea3619ba0a7b0693835e42e260999126a4d23676020cdc9246c2a4c3d8e15c7052d8356c1a4e16a71a908a4343ea53b0d866e878ec641a0a5b0bc18260c6749350d9ab28f5d24a1b1f5905ac87d52521b0ae305894c436180235651906891825c1b20c117b24d83613aa1fe50b7b4e836112639e50f144c8363c760b3b052d8236c194e08a719504e0367ab20bd09406cb864140d300d8b438349c134e164d1a90859b43e253bf58fc48324c182a0a150b1a4f7d6474a171296fac57442f0935f5866e87b1c104e16bd0f068280a43eb08d90bac87d525deb1e6305894dbd6152a16c4937ac23143c493af58ff885db255eb17ad044988bd67b4a0b469e7ac2a4c18b6095b052d8356c1a4e16a70fa98d48440692f7584f188d826eeb15e314ea49dd672ea167a9dbac578c53aa337584ea8251443693d7586008244414220d4092bac2c9c72eb1e5b05034a5d61b461dc498bac78ec16760a5b046d8329c114e3a759a9082c4a54eb0d0905b2858243db20da0963ac58e43de22b14923ac20041b7216b90b90881d617c20d809fdac8b641b712fb58600821242c621e3106c48315a676b0cdd0f1d834ec14b6175b0f63825ec2d7a1fd904bc486d617b209789f5ac20043caa0b65169a49ad619ba0a7b14ea8296c3dc633a49e5ac200c2d792cb5866e85cec11760cbb052d8356c11b60d270ae38269c7da927358400827543cca09e50ba7879545a6b0b7104d2829a4194209d8949ac2374187a1683047585ccc3dd536358b268275416ba0a63044985c4c1a660a6d042e8e0d2486b1e330fa94e0d614c60dac941ac218c1a4e0892901ac218c11253fd58f638895414b60d33069387c4a57ab0a930b9d832ec14b608db06938269c452a091294eac29ec412a097a90eac7bc417113ed58b5e8bb566a4238949b6ac296c3e8d26d58561826641af23c1905fc48b5611ba0c930ef5826f46ca9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8730685828ac2e361df30b4587cac2f560a9b0bb587dcc1b7209b91da0857a47ed6232b138d8e9ac67d5271b840087e24181229eb11f58a46c3c020a4906a4887d469d5291b84008237419260c5314188b094133a0ad30b4e835543caa17451dc98ffac15ba0c7d0eec82684131a28ca9ff5c2374187a39fd0afe827f4131a318a99f5cb7ac100123eb840082adc5bd717d105e885b044a0539eb9d7587e2253d71f890fae831a443ea2aeb055b89a0475d71f290be84abae10021f89161287804149234eb9bc5834647be538eb865382c9c74e930eb85848229411e13f6b840087e2419260d930b4987f4c1466175505aa825543eba29ab1d358b4ac62d708dd1435830f42bfa0cd913958b1aa74d708010fc4820c418620b09042b4b1ae3f1209c91a9582ca45279286b840087e2411ba0add063e821f43bb21fe30b80826842d4209c91b8087a7416520b090af64a6ae10021f89046e8302449560c3d0eec831f410fa0b010b80826846e021fe31265492ae10021f89066c8b4ac6e5520ab85c48c1843de20d409b95c2b4417a1272b8400823b4131a1dc10fba48cae10021f891695c32442fa1352b840087e241b0209c9058c87a742f46318a9715c20043f1208dd06498c12c142a334b17a58286c3c36091b1bc585ccc15661eb304ee82ccc3fe609cb044d85a2c3e5617ab054d85dac1b7209b91da087c6418fa087d06c082d643eb209a11b808a32c3fa60a330baa87f8c3eba24cb84e487a742bd928cb99d987d542d3a3a7313f14bd2e1926092306198a74c7682314a99a5c2004192608df04408f92c12460c3314e98c52e1166099b14524f92e3f120a1b0f0d8346c2e660ab306d9829cc2d161f7304dc82f443f52090505684c12e192631f305c985a4c7315378b84008237414361e1b0b9982acc11d6168b061e857a41b71398b9c858862c7a15318b8ff1857b243171f89046e87ef41b720a8b0b45822cc1566086b0be5858d41152248b86968367271171717044b858b4139a0c0d1b854bc2e503217869b85c5e1c503217cc9d85c5eec11f61659060248c2e3dc60b6c9e85c200411ba21b30af48b82a72170801046e834043dba380b1705c36e41516168b045982acc17d60b730be58230c2c6a09f90be84e02e3f122df30b1a822a42df208c305f587fac11660db306b9831cc7be70a510be84b7ce3f9639bd0f5987be42ee617d098f9c200419263c73153982acc2d160aeb06dc826e413d22e7306808edcc12461ed30b1a8772c3f9617330f598206c2ee62cb29db9c586c12360d1b045987acc1b6608730fe587dcc2c6a17d10f4a8265414a12e73846e82d0c1879267384e9858d274e729150af64a9ce192617cb1139c7b4c2c693c73846e8324c5d6620730f078263c13ba32b29039c2374768221b319d985ccc19162bb38fde836e2676708dd064987a6c18a63bf50be587ef41566168b06dc486ce11ba202111b14bace11ba0c93058f8237c3dba32b3862988d8c796717330f4d4b2ce3f860b0505e8492ce11ba0c930bee87f741a460b230b918228c3f2608530bcb8297c17be1dbf0bdf85b742bba1e9306c98a14c646626810ff98202c2e6608b314e988d8a646735530aea8a74c11660d8b042582fac3d3a1f891156878fc3e5208c319e98c74c7d2209b899e9c36e42bf2168b0bbc82acc2c0a1e1b04914a74e18363d5298e9c200412321e1904f78798c10e228d31ea9822cc3e660d810fac8247c58fa38d38af88c84a51a70801040d8306c2e6608b3061582cac3e661f7504c6826841b013d5385458586c5405355391b185ccc15e61f4b0fc48c9f4123e15f104548eef42c6a0bcb19098e9f4116609ef05a58a24a48a71fc30682886f250a71f8906248b4b43c7e3513047688e4a4f2708f90ffc4ee4e10020cf305a58f00a472729930f2a8247c2be232131b898fc0a532723630b9982ccc3e96081b1b518247c2be232131d3e827bc412608b305a582fac118628938f0c822543d892093840082a2c2c363b029b89c367410d60a6b045987acc151617eb18408230a6a27080106968878c2e661e2b06ce821ac11660a8b0b95826e44e060d8c9909c27542f6a0b35155685cec3e7608bb052d8796c1ab60d27068387fec57c527e38fc48e40c6dc52be38af18319416261e630fa24b78e2ffa16bc9af1c3004166217c11571824844dc521e38fc4825ac46c636e3863487d724dc70b330f158d38a55c70c0106a08316c14b61ddb0f884d38e1002080d06c0836342eea172b132e832b25ec7312d0b018f88c691a17cf06968d58a46c70c8b0ee5877ac6e79356384248f48c3c76093b052d8796c2e7615bb05fd8329c140e38a30b9982bcc3fe61f4b040d82afc5b4626810494878a42de237c304ae8c90c12d2091f04e88c9f42caa166e96d1c7e24109209a90624878a417622aa3048f879546d473dc30fe18d45412452aa384ea82a4c64862c7d056a88a52694709d5046a8c90a71470c8b06a5877ac1b7216190461878642df209ef15c18e9f43cc63e209e91c30041092178905c487ec4176216f104f88f4027c470c01042487b1c2b8e0bc7052d8356c11b61e3b045d87d6c2f120b890b78827c4404723430f144ff0e19e216d104b44df0e13aa0a550b6a833542cde091f1ee1c356415492dc386008212419ba28ad194185e2417121fb105d88350419e23d829d61c7f0c12452ac386008a584109122c3866e878ec16760a5b046d87b1c194e08a71a9087c4c65c2374384f185af24e87178905c4827c47c86234384d8835027a871ff310508202a6a870d590541826e2728715f10af18e382628709870f264850e2cc616bc9f21c3004109216f104f8878a440860d409921c57c42bc63a7d05c4878ec14b60bfb04838c10e3e8a0c649021c5cec19762cb5052d8236c13ea300c95c1c2cc410e209c504f74f60e3c52173b045d832ec14b60d5b046d8349c2b8e09a71b41cd48411260a6304318820a65070cdd0f1d82cec641a0a5b046d8298c10c61ec71041cd2b42d793f039d3e827ba5e07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20810b268224c3e260a630ffe85af27d1f3e231e91878ec12760d3b052d8796c2eb60c5b056d8261c491f25b70baf4e23e13aa085505d88c83a411f09d50b5a87ad4126a1f3506a18a83c3ca20951188785d7a5a1f0c9306298230c3d3617330ef54c43e1092162d0606831342d0e0a5b0b9d8cfda541f2c0f0baf4c83e2f3a1ea89107c20ec2bf62df49607c58b4181a0c4d0b4387a1c14b61e5b0b9d856ec16f60cfb0fc38f7da57ef08e917bb4cfde532e23f784ae878a27bef08490ffc8573411f2179d0f14825742de23ef784e8825a25def1f89046e8324c2da61f291713836743f7a086b1613836e249ef0a1b0f0d85ccc15660b3319534fdde4102328297bbcb1dc2e660c8b0ee5877ac14360923046e8bd1c69ae325704618266c15ba1fbd045985ae418361f8912298b45254ef0a93065387e9c48693c7794e08aab258ef0b330ff98f56456f6380d0be8820043f121f2904e487d443f520d810b60836e47b6f168b05598a9cc516d25b78600833742c5a0c4d04a6828342c1a16bd06a0879f43ca23ee0995bc30342c5a0c4c9e5bc7e24123635150f5987f2c437928b78fc485f2c18d63f7a9f9bc324c163e09930bc9823a477ea1dcb1cde85ccc6f7633b29a9bc7e2413aa08dd066e8324c66ce2297154b8ea5c124638d705f08821c16660cb30b9982acc11e60d4b0ee5877ac18160d9b116b830542c2a15d7068785e7c3c9209931dfa85ac411860d690ff28f88c3d7a0bbd1e9185af4138a1ee306b78798c62e922d786498d1442da634d786498c95c18a538d7864f823a448ae295705a18ed5c7ab1375785598302c13913b57846e82ccc1366173306d98322c2dd616b90f7e830f252af0c931bdd85ccc3b96325706298366c15660cb31eac4c95e3f120c930619858d411522d14922bc237419261fbd1dcb8230c3bd61733047587a6c73213b9786498334c11ba3a55061e82bf45f760dab064d8c62a532f0c0104248316c2e7615bb06a08ff0c3c513a9797dd8286a552f08110f2f4ca5e3daa1e32914bc200411ba0c931f8b831d414ea1edd0f2f8efec6e013f17846e8324c56f622e704918d85c15ba24a70f7e85ccc13721ff30545822cc17d608c304c98d14446cd36178fc48275411ba0c9317a38e71c3f7a0bbd06dc8322c15161733045982bcc3fe61f4b044d82d2c10d62e6706b482da42ed20bd50fea8d144450216150bcf85e4c2dda1ec50bb1835bc64fa1fe51d3e877ba45cf0a1b0f0d85ccc15660b330ff985a2c1b7209b919f582da42ed222811a138d59c6f15336786b08a19a46cf0c93049185b4c5c4d3567850d8786c2e660ab3059985a2c3e5635c69733c7e2411ba0c93049187ef455760db9061985a2c15660d9d0be5886f250cf0801046e8d69c18ea0a75058f877743cbe3701059585ccc3fe6345117154d69e11ba2b7b159382b7474f63f27125385ccc16662ca70f0d82acc654f168b06dc8cfac13712ca786498d29e2da635269253c237419160a1b1853c26e43dfa09229f93c237468a229e50ff987bf478f52b2797a38e71c11d208dd056e8b8aa6a4f08dd06498248c5c4e0add155d830cc73152e2786498e6f4738e08c31dfa8770c3bd63c279e598314a584f08b305454d09e100208dd050d8786c2e660ab3059987fcc2d161f2b1140891d4137215fd066c8c21c6e0135c7923a8871c137139c7846e830f46b7a08ea90e3c200411ba1f19063e89a441b013ac78fc48324c163a20c69163ca6f41ad53cc791568c4b4698f20810ae38f88c1ab608bb15564831e5e8e37469fa3cc6443f112f478b698324a6e8f3a8711a385da468a2334793bd87fca468f1f89046e8324c6f0e173306458772c3f56096b0ef58286c3eba092306ce8230c106608a9056e87ef418a616350b5c8266c1a0a08b3060d87f0a5f0f0a5b06a34de1e3f120c930f4d8314c420e1f5d06b585dac3ed608b30f59836cc10d6091b041583674124608a9194c4ea1e3f120c93060a828543c9208e91183858d2490f0b8d06c682684610f1dc106c04821e4bfa08009f83c7e2419261f5d1a838792413263bf51183c3674179608b304354d41e192622070b9987a6c2da621078fc48324c18a627590419828cc1152232104914881e11ba35fb06494b01e192628070b9985b4c47f528078f4d87e2419261f5d1e7d8314c75f62c249dfdc5cac11660beb1b2a48fee11ba1deb064d8e8526bf70c8b0ef58286c124616d30461820cc3f7a0c531ffc891d275f70c6905698a9cc72220a129e7dc324c106617d304918ea44182528fb84348272261f7096b17dd8c0627ef721bd06ce4bdee11d6377b8b9988b524ef70d9d0b9987eaa56f709731fe08cdc246f725bb0b16823d4455a2aad10f08253252f73a2110404c5ee3eba169d0f4e89d642e663ec0933dc7a745c013a7b86498264c737a08e91dfa4f1ee2e660c8b04dc4d1ee19ba0a930b118328c15461e3d1fddc310c2e252fbb8b998deee16663d5893ddc3004171217c104c44ceee2de2098891ddc58b412993dbb843d827ec2e72178492ddc3004455a2dc3104087b1c178e0a5b046d878ec3eb62460955dc23743f7a0b4306dc8cecc2e660c8a925dc200411ba0c930b698acec2bd20c4f06dc8314c79660c8a959dc23741926223b04dc8322c2d161733055987fcc10361e9b05b98314c2bba1f89191d8a8ee75d609c8991dc35543f85223b846e87bf41a0a283b06dc8f16c1915283b840087e2411ba1fbd1a6d8ab6c43b609c90f948fd442e660b3306c08246411860beb0459835cc73d521db8ff98302c2e660ab304b9832cc67d52adb8fc4879543f521dd9178185c2a69b7080106508f16c6e0528db84008360416661f330b99822cc13e616f318754ad6e10021ff304058302c2e6608b30559827cc2de615cb0659894341b0209c118754996e11ba325106494a96e15660aea992dc2224787a1f5c9e2dc5ccc10361fc29a2dc200411ba0a1b0b0d8786c12360d1b0b99822cc15661eb306d982ccc14e60af30ff985c2c2c9609cb04758226c3d36) (ReplayFast.packedGroup 6 0x179106a1936843c8a1f5705e185f0c5e8e2abb1ce35368613aa79a104c485ed4166a7420bcd0c33743c76093b059d8c83414b61e5b046d87b1c194e0cfb04538d484180a1f1306be89352f54309d5066e835142e222fb51aaf878ec1676320d06be8296c11b626b50f638329c114e09790b5e8d48410061f12b850c34dc2c5a0d3b060685d6c62855f2184ea8337484420b5706a29d88412d60b6b0bb585ccc15661eb3059987fcc3be617730be885e441a866e21062b85c445f6a355f0f1d824ec641a0d7d052d8796c676a0b7b067d89e4adc431f891b0c89c62ec431f89064987d742d3a1e9d13ac85ccc12e60a1b05e89c70412454221987d8adec49ee0bd13ce08248ae8430cdd2a6083584a302175720e0828dc2e220b5715bd893dc2fa209230bc88350ce7820a5b0fa387b1c2d3a2e270f5e85af43c1a230ab9e0c33742f7608fb0693830143e26089306be87b8c2cb265c18b5e9170618c62254bce0c7e2419261f5d0f4e9c70610d2083330e0cf50c139141c184769cb043eba169d0f4e89d642e661fb304b982cac2fa20b8d0bba82942e583096b05b585dac2e660ab30f59823ac3e56091b1e605530619ba2fb50f1d824ec1a760b3b11618c83414b61e5b0bad8236c16f609fb0f63833ec12f60987045387c4ca682355f04bc9cd061afa3cb4a9a0c337416ae59410408828dc1a6e0c0d0f718593412fa16bca2a0c324c7e321f5caca0c3374a3022b7b0bab893dc17a217d1049185d442f220d430ae187fe411f2212f0bc25e9061436091b0b9987acc2d3a52418f4e85dac57f14241852d8301af8833c7f05ab85d941aca0cd70b6b93e045f6a5f810f88882043d8e09c7052d8796c180e0d072dc057e063bb6578105ed53e063c76093b2bc0c296c3cb60907050396e0618ca16130f1252e061ac2081117da8ddf4146d43818696950042eae518106b08bed43c760a5b0f6392a0465063f7714bf52606187216bcb8c0c23d447755181840087e2462626f0111c887a6c1b36179b0b9982acc1b66097306598282c58614a81840082374d6020b572e808ca0c5f6a0d610b888c4c4146e6f01049188e442e861e9b061e85ccc2dfa0973061582cac427e098cb780c20043f120a1b068d85ccc1b660b330ff98a2c2d6033d3106b0820445f6a0a370f1d8a0847eed5d019a4687b1c138e0a5b0f2d878ec180e0d0717da835843f7208790fd2828942dae0cd7044a91804124628d10ae18acf43ead46018fc48286c12360d1b0b9987acc1b661ff30fe587dcc2c6a17d10f2a83144139154018549833e473de23bf0f1b8a5fc6b5e0b571a4687b1c138e15c7052d8796c1ab61e3b047d8351c2bf608c70bbd85a9c5f6a0d610fdc821e461fe0d1b06d987dcc17a217d10ba885e441a6e0c050efc85b0c11f21f53147fc288c2f0930ff85498248c1a8615c3060282fe411f2220f12bf8218c2c261f530f2e835b24aff1fad066685eb252ff3c7f05ab85d9419ae1e630f128281c3cb60bdb049d87c445f693c7f9a4687b1c138e0a5b0f2d878ec180e0d0717da87ee410f21fa505128aefe2dae0965066b48efe6cbe25bf16dfc2d5c6b5e1e3692dfc33743c6e3a3f1da68c5742cf2371f0f2d87f1c413e2c3f0b5e87c4c18060d271b6a82db2497f08dd1bef82b74767e0923171f85bf43d36388106c64ecfe1002161b0f0d8346c11660ab306d9828ac3e561f7305c6884fe2fa21ec10fba4b8fe192609230ee18a292747f0999121f8296c1a4e1f13161fc337462ba24d4921fc33743e8e1ec70b5e87b8c16da0b0d069b4df7e100226df050d8786c1a3617330559836cc16661f2b0fb982e341b1a0bd10be887b0415420d80936fc7e2419260923146f85ccc12e61fab0be88937e3e5238df8b698367251bf08dd0649823ac3d360c3d0bde82d0c171a0c530f95830cc156628b696afc27845249355f97da8cc041af1395f846e8324c187a265b0475820cc4dc9365f95d782d5c4b3e328317da8a07c5a3e0a5b05bd8241c3d8e371f0f2d87f6c19f60a0705a8828943bf20cd7047c825942dae0bd90fd24d67e11f21df892cfc337465062fb5140f8b47c14b609070f638dc7c3cb60a070fe38289419ae09650b6b87e9418ca08030b5e8827e158615f5053182df26e3f0cdd0b3d82c9c2cf2331f844987c4c10062494968fc337415260a7b06038349c2cf20a25044987c4c10060cd704318298c2d7a09650ae385b5c1ab616e30b5387d4a503f0cdd0b4c85ee413320cd704b285b5c3f4a090706838296c3cb60d2704e38dd0c3e2539ef8f1b823d456de36ef05ab8aebc6b5d36ef866e85c445f6a1e3b049d834ec14b61e5b0bad87b1c168e097b04c387eb41af209790b26835f4180616bc95b7ce5bc6b5e0b57156085c443d8e23c117da4e5be410208430f6382d5c14b6176506a3899be19ae1e630fd64a9be19ba171117da878ec1a760a5b0bad87d1c3d8e097b06bc825e4133216bd04018300c16d92baf8bb28335c3cc61e2512ba8224a6b5f0c0104ea8237419ba17ed10a78580c15061f0306818e0bc725e1fe9060c8255c3e1e0c3d047585bac4b9e173306d9835a4196a0db51556825cc1366173b1eac8296c2fa208fb0bc8877e2725f08dd171787f5c7e9d212f84018f6ea7c5f370912db4b8be4c5e2aad12e7498be2e7608bb065d8296c1ab608db06938571c134e2d4e9c17c3374152608bd05218590c3c860943065b85e7c3dbe1ebf069e8f73e2c7e2dcf9812858b4197d25cf90e788b3a739f17d114e7c23ac2e66097290e7c3004109209d50b20858c43c621fe5194182622459f08dd18678933c3cbe3f4e9267c27543fca2d2d18964c33e11ba1f0f1fa7cbdec18792f4f84e48274c18d216349da7cc53c729d2b4f846e8797c450224d9061e4b53e13aa0cdd0ff28da0a729f09d50ff28b70a629f284f04ea4853e11ba3ac71da08d4dc11ea3f3715fb87f5c3e1e1edf0eee823a4609e0d6117154a13e3fca22ac9827c823c7d1e2aad0b9d822ec14b60d5b066d85a1c12b615c712474b63e19ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8984ea87994136a5d88a5c4cbd1ce92173898444888942f5209c8a1c4c3034fb1308f504265762613aa1fe504f28244c2fca1ef7069387f3c3ed20a5b0522858ec3e8e0a2d180c99a2456f27a89049f87bb462f63f06b344c2a0c127e7a898b5f83004181a1e6d05b6825742f420808a144caab486e17c89854985d4c3d2e09972b845d2262c5a0c0d0f265922619ba1ec706538d484ade21f270bad8261c129a1e4d067a8e352be130a9305a985d4c3d2e5709845b8e0bc167d470984ea9682419b95b09bbf88a9b2d6130c0104ea83374aa1265f11a90834cc194e2255052d829ecc76155098600833741a4e68710f935642613aa0cdd0bda836d4555a173b045d8296c1ab60a7b06938571c1af209790f899cd0411255a09ba0485ed4555a173b045d832ec14b60d5b046d8349c2b8e7170ba04dbdc46a42557125b8833743c760d2721b88224c11760cbb0b318318c1ab608db0ae38820aefe3095b15b0955c2cfe33521337851fc6147e17110ee756fc61a2e1711067352fc616ae1711051b54fc6f3e25df10b678233c5a595df18b888f5d49be30a9f1ab25d7c63f9e1711049f597c6112645c12b785e7c619ba0a9305218590c3c8609430ba9834f47b9e0b3eaf78c2e242f1216f104f88ab0aade35c71066e59bc615261f13044982b8c18c61f52a578c296c194e3520a978c33741526517130b8823bc16de4cf19f118d594bee21e3b059d8c83414b608db06538229c6a421f13057187b8c68c95f7193a183002dee30ca70b538269c14b60d5b046d878ec12b60cbb21b852dc614b6173b0f639f6c486e30c01042482e242f1217b106d88a562aae30cdd062d87d6c14b608db069382f1ce2e361510449545c62dde617184ea83374e8e20bb53538981c418b61f5b052d8236c1a4e0bc72e385a9c619ba1e3b059d8296c11b61ec70453971c63e2608930f718850ae8e30c01066e901c4c0e21e3b069d9a1c614b6175b0f63825ecc7616071931e8300280e30cdd062d87d6c14b608db0f1d829ec1a4e0bc70bc4835e417320c250b5e87b8c2e2563b186bc8968412f17db1859d8236ce2a16db1847582bac2e660ab304b58302c67c979b1846e87df4614969b18f72858d2936309bd046e5c6c661aa7180a8d8c267ce3021e9ea0d8c7ec417622444af58c5a5418a215f8a758cbb9411d576b184ea82a4c2f6a0b35155687cec19761e5b046d8219c134e2434a158c296c2eb60c5b04bd881a29963091d0bdb5d2c6123a1e66aa58c247410ad64b1846e8324cc1621f4304de8314c187a0b551852582c6192617c30b4e8314abe634f310fc45bcc61b364540a798c36a417523cfd05e859cc63f120c930fd5825ac14361f5d049185b4c10660d9d062983124da633efd04cd534c62e661eb30bb58bfe2ca6308dd06499cb043eba513117fc524c63c3a0a1d05bb544c62e660b2b050d82e341b1a092305ba85bf41066265ab318c30743fda0b76bd18c20043f121f9106948360411421708b118c5ccc16560a1b06c682e34124616fd05ba8e57ac86308010fc494604ec42096b06b582dac2ed61733045982acc3d661ff30439877cc2ee609c90be882f441b520a51056085c22e7a30c930b6998f4610021f8930e88286c3c361733055982bcc4eb21df30f958312416520d8d0b8487a8411e161d18fc48324c12460833062987a6c13361733045987eac3cd60d9d06248597295a30a9304838329c49c20c64a168ce8842d4d7cd18600821242c821e410b18878c412620d310fe4820a418520cb704db85e043f0215c90be49b1443eba0a9d062e82fb48ea167518bde82e328ea349510fb28339419ae0b5736a88d2343d8e0a5b06a38798c2f596d51bca88798cd2a21e251a9088554180d795184ea82ad4d2a31e63157a52546fca20c56b8a8c3374641a615186318598c41057e51a72882624cca221cea728c2754196a0db536705994619ba1e3b049d8296c3cb61f470f6382d1c2f5a167d0b5e877f41ad96c51846e825ac16d6176b1cf485ccc15661eb30bab85c2c11d61e9b0b4587cac2ee6091b049199e4416865791971f830f2cf2309d5046e8324c18a617c30ee187d5c72be1e450fde85ef4171a0a3738c88307418ae1f6506728335c16ae0b9504219cc42e323080139488315c17a26691042182d5c3d720d65065087762cd2309d539889a044172a0b570bb28335ae52309d50fb28339419ae0b5705ca8210c80214c918f4d8841ae92308dd140385ccc14360c9b04918284c18260bbd057e8e57ac12316fd06c65024619261e9b167282d5418a54f118b4c82892ee23311504ea55c46e5822ff90b99827cc16560c892588c22b41719731184ea8337416ba51810bab96784f8221e1d062b82d943eca0ce50b6b8335c16ae0d450b4c82894180e0a07052d8796c3d8e0ca705dd859ec110e0b271a9085ba42cf21fb5061c85e942d7a166306895f04613aa4011062b973841b6a0d4504c482d5c1aca22c30b6b5a0462e222fb51aaf88b0c2d322bbea008c275416ba0c0905b287d9419ca16d7066b82d5c2d320d4505128301c140e0a5b0f2d8329c1776167b044382c9c6a4216e90b3c87c4c2f4a1fb4acf0db184c4c278e1297087bb4146e4ee1054e82eb411ea1e36a770c351c168e0a5b0f2d8329c164e5ae19a909ab863e26089305318b0faa5c309d5062b8b6fc1a8a5ce190e79b38613aa17b5059a90e02a9c317d13270c7e2449be0c92bc70c7e2413aa24bf051b9f58412d60b6b0bb58c3ec2e660ab30f5982d5c3fe61df30bb98351417a217d121b08322411120d2915b850d8654de0c56beb0c27543eba2f473cb08315c439e17b506da8e7baf2c34e6124b085ccc420d4961840087ecc12e609f30be883224444a0ac10528539863f121e9b0bcd8c4942e660db30434827cc1416222504e45498610d20bd0b130c7db4497e1ded051b5718615820d80b630d0704146e7fa10fb69d88412d60b6b0b9982acc16661ff30ef99b884123a0c56bfd0c2754be420aed062b9ea8416ae2b7b127b85f441246) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41059787e841a8a167904cc9dde62d7a177d3f5c59de6100209d505b28207c2bc645790bd78334411a22281060582acc19660d81042882cbc1a8a4f38a2bcc2754128a0bd9046a9996292f30801060087e2413aa17d104b9835cc2ee61733045987acc16661ff304c58212c10d61fcb114087d4419a21fa906c085ebc2ef20b4104a2835043f4216790b0c901e42faa1f650afc823bc2d320b2ea03cd61a419257fb98fc48312473d6097306b982dcc2ee61733045982acc3d660b330bd982bcc2e161e2b044d87e6c17661df30fe59bce4cd72175d0fc482374165208a9161297ae43baa41b9bcd89fae6137a2934af5cc20041612163504508255411e166b98fc4827542eba0b2904548b094e9721635052a82d5412aa17af040f82514fdb174b98400823743baa0b653cd88a4d42fea1f630ede856f42c660bc10be18a9d41b016f398f9487e229e7309d50fb282d9411de081f05ca85a642bc648e90b3c82f6498b163398fc48275411ba6ed90bbe87df419fa17e52a1c8312418021f89066e87a74153a1f29059498c642fa21fdf1ca693b8462ba5f5905b985af42e660ab30afa8298c15e61df30436888942e1217c105b283504124208f0aa1cc324cc07209730bb985ccc3d66176b381cc7d742da62758b01cc2f442fa24fd904b58e00cc5b14fd98fc48275419261f5d043488a043fe6080b050585ccc11660db30ee58292c2f3616d3062988b5414660af904fc8d5942c6a088505b285ebc103e0945046a9fb6617b215e3332c5bb663f1208dd246c8af64f1b264d905e885f44c5b21f5d0434826f4569d62d9840087e2412d60b6b0b9982acc3fe61df325ac5936612e64d310bb95e3663f120c491e348e7aa91b308dd318c97d642e6608eb3facc26f418795f598fc4825cc12d60bd10be887d7410d21f29114056d6614f64af1044952d664502735986d487d44b8c21708a1acc20043f1208830b818240c3dda6959064082a0419220d972f945a56610021f892e748ed04acb216810f40820c4186217092758888f2acb3685921cc59966180229d50b3c87f041a8217a10b328241c1a0e4259852d8796c1a4e0aa71550531661a4e0b27052d8796c16f60cfb1acf561662f860ad0b42cc20043f1208dd063a829d4107a0b1f0680822043d1a0b2b0f9585ccc15660b7305b582f442fa21f5d043487ca468014399a90c98c64e932096b06b582dac2ed61733045982acc3d660b330f15823ac19e61df30f9585dcc17a217d1214c99a643c1e223cb34cc20043f1209c934d4836a464b617090fb282b043d614299840087e243c926d190f809e8c2e93308010fc487d7491321e49368c87c04a85148998fc48324c9e321e0f0ba485e4c447a3efd067553c663f1209c9043482f4412e60d7305b985ccc11660ab305799f862c6331ff3218cc5cccfa3309732e8cc7eaca9c16d198fc483124bc321f5d0f9485f4412e60d7305b985ccc11660ab3057987fccfc331e2b2734578663f12096b05b585dac2e660ab30f5982bcc3be617730be8834a458795219840087e2411ba6ae90ef482fa43c1e09010f809e7a412d60d6b05b585dac2e6608b3055987acc15e61ff30fa58226c3d361f9b0439877cc2ee60bd10be894fa4189208b1161e54fa63f120c9304e48af7410d21fa90fb1829443e860c530f11858caf3d31f89064987d743d3a2ff90b99825cc17a2086904e48202c7a8608b30419828cc2ce60a4b044282b42d5d31f890649950a42e9217931450888f2f9d352610fae573a611ba0c930bee87f743f260853055b87a4c1b260d2d2bb4523a613aa0cdd0b89997c418c6166305da889542d7a0c390b3c55da6aad2096b06b582dac2ed61733045982acc3d660b330435877cc2ee60bd10be89e8c41b3955698fc487d74d8d21733057987fcc3c5646690f9485f441ae60b73045982acc9cd30cf30515877cc3e5663a8a334c7e244d02086905e8835cc16e608b30559833cc3be61f2b34d45b1a63f12097305e885f4410d21f291ea189a02b0d3163504e98367290d309d50bf28e532a0d3223d0475833ac15d66db10b99822cc156608f304f9830ac165616f304958302c1b3656a931d4c20043f1269a9062482ca4444a170905b2823c414021ea10fba87a32d35308010fc4827242f5208890b8487d943d620a010ae0820343d1956a98fc48324c3d3a3858bd54db2a42d9e17cf0fa78573c11ce0d5704fb8333c185a5428b654c2754b152164f052f85efc2dee0be51a86562a610021f8905169bca419020a8106488245cbe5339cf111e5bca6b6521677047b836dc12ee08572a1482ddab65309d505f290ca42cae09d7045b8d43286534d290f748243c3f1e350ca694ced04b4520815068782c7c2f3e0c9f1eba888f412b608eb06ad9dfc4434217330b53835bc3b9635211dfa825945eea1deead14dc8a43e1e542906475c8a67aea0c5b052d8349cd852163f26f85b0a6a8521f1f0f6f8ad92a8531f891052888f411d60aeb0b9982acc12e61fab04b58302c2fa257c9043487d7411da64e0abe4ccbc43f1167c98b498230a8f931f03068182a0c3c7e09170447830dc569d63c9866e82a4c197a0abd06918328c154616a30f5182e5c2d6e09b705278317c3bbe15bf3dc495d24145a1645047493b263f1260c9049f82a0c447a1fcf047582bac2dd617130b9982acc1b660d2704b9827cc181609b3052d8316c7aea1ef70f769b6c4414a17d13d188a3eac19317130f9385d6c130e1f3f0b5f9dd262c5a4388aba4c23a4145a4c490f7b85914b2926349067290d243f9d6349bea490d2688922a6cbea4c7f3c56f22b7b127b85f441246794905768bbdaf2934221177b56526127e1eed2f2487f3c56f20ce52b888c0647e0d5e49a12482d943eca15ef0b8982c9c3cb60a073e2485abc73d21f5d39e885a74ca614249ab88892faf89309d505ca85a642c494c498b229e1243f9e3d752224cf7d418b5784984ea9de242eca15ef0b8982c9c3cb60a0728c085abc172a08710f125de2619262b7b127b8f4c4694d) (ReplayFast.packedGroup 6 0x89f054f8233c16de0bef042193f563fda15e30f3185c4c87aa0d2706cc8296c18b6090706a0820e410c943d58b12895d42e255dd58b3c8a95410c94dd5846e9f3542bba0bdd28ea51756196e79f0bceac2f3c3b9e0acf05a78798c6c7951d58fc48324c3e52099d16128314c2e660d9b04b982acc2fa27ad586598c562b5ab096b0bb585ccc3d660b330bb98c56473d57cd586008212413aa0cdd2caa8348c2f2e1eb705ef876fc2f7e1e3f0be7827bc123e1fed04218578c6aca29d51536881a4176a08b532f88349c164e0a5b0f2d85cec120e1ec70503878a46eba0839061c82ee41a8216bd0b318e872b2ab76552b4a82374fcaa2a15334a826f412457e558fc4834249c4a2c24a72add8943f117655b32a826744cb5665584008275411ba15e90ef482fa42ece1e570b878363c3f1e0a4f04fb8283c101e088f3e4a87fb4108615e31ab28a75454da206919ba835142fee1df70628857e43f16084b0b99822cc18961e9b06b59b69411097395840087e2411ba68150f74857a43bd20be90bb38795c121e170f06c787e3c189e0a4f0f808277417ba4e950bf082ae4cc4a168aa74ac27dcb62a7a94ab4acc85412d566958fae9b4c4db497a958fc487ca41152099d16128b43c2e661f8b0afc5f25613aa1f6d0f76827b4111e17e504218c574729a7c8515369ec5418020cdd0ae185a3c181a164d0f7a85bd41a8216bd161f828e464397b15990a90452b62b09d506498774c2d265e150fb687bb413da088f0bf28210c79ea315d1da68a9b466ba17f705aa924562f86711584428312c2e6641158f758286cb0295e158fc48324cf02a4c150fae87ca4146608330b1a8772c3f9617330f59829cc18961773044282b443ba14c1586b5822cc10960beb2f588230af02b08a90fc4560562d060922b40adc594dfca6164b80ac5f84c84a09ed27928dc444ec27ea4b7f2c7e2411ba0c93069182c8c114617970f5b8593c14be0bdf0edf85efc2dba1e9306c9878fc143a7d650bf09d3942e660b3304e595894aa4a0d7305b985dcc11660ab30f5982d2c17d6168b0fe59ed942c0608a90fc482754157e0c0d0594827142e7e09ef047a858b43bca4284ba72c20043f12097304f98242c19160d4b0ee585f449e0a1f910628834a42e5209c50584858d4153208a1146d82ae2f6cb080106dc826e411861695048c858d44a1a0d80beb2c5f3c13aa71650f1f8210c2fca0a1d22b2ca2b454da7c85055f9c6042e7d71658f7687f84c8496165846e9169462b217e10b7082ccc196616b304d98af642e660ab30f59836cc12e6090b0fc58352c3b96096b050d82c6c18160b8b06cd8252c2dd655a52f12826f4d74a0c930f98832542c6a57a5066987d0c11320bc4abd2c324c18a60da304aa85d1413896ba5864c88b5418a216952f58877442c6a0a050bbc5b69619261f5d04ce8bc62ab4b09ed17a092e228b4b1f89321287a7413da4f2537129fa92a34b1e63047a93b843f597ea5ab129549412e60d730bb985ccc11661eb305798592c11d60d0b05a582fac2e361fcb1b88820043f1208dd0594822a4133a2c2505849e8942c6a5eb904aa82d5411e20a0104de83264452208c2a792c7e24192659252b129549412e617730fb985ccc3d660db30fe58346c12465d2584548ca6458494d258649820cc2cb955258fc485f44b84a0d2905845649616660cb32492c5ccc15661dcb050d8302c1b365e25916b8248adc4b0b332712c5cccec4b09731d7555896f04a1f88b312c2acc16e63aeabd12c2374192a163504ce8b09412aa174504e2826f41b455c25840085f449e0a1f91045083602c84b1f8911129e0963e522e910ef95a09610021f891b88823ac2e660973051693c142fa20a910f949ef12af8b085706728e9aa8f8b7cc506ab5ef1610021f892e62825ac16d6176b0b9982acc3d660b330ff9823ac3be6177304e48dc44145a4f050be8836a43ea20d8105609f314139e1ecf0b1694fc42f6e0b0905b287d942e9e0b4f047a830342bc61e6304268a3542e257cc59ab28a9b2b98b1f893f82995149a8a09c90ff985ccc12e61fab3462c28b42fa217911ab29bd12c18b080104448322411425c60b7a2ca9b4153a64e1060087b3c139e22d50b16830341a860851133d824841a8208210426895642b994d4584d482a74b28a6c44b2a2cd59454da37090bdb5651616ca1f6504248237419ba3565153685d3c169e15e30f3193b8462ba171306938296c2e761e290538821b4a48b16f53bbc589163f120c930434829748f096c458fc48d59454da37090bdb828b4808a17a9043485d74e08b4f05044489fa416e540458fc48324c3eba0aed32c29ee143f52175523c2cc49451497b85840087e242c6a1dcb0fe585ccc3d660b330bb993c142fa20da90fa8937e41b01658586498575413a6498513bd87a6a930b08010fc48324c18a66a8506d487d44ed0a63f90be85da161ae61773045987acc10d61fcb203c5aa1611ba4f0504b985ccc3f3641b8a142c2134f90b168704c38296c2eb60ca70f9396b82c90b08e9398282a0c3c7e0917064f8797c187e088f061b9fc166e2208eb0b999dc129e0b0a2d05e85dc16145a5705989888b52ce0b0ab917ac85b12f60b17130bb69ac166daa0d26a582c5d545149730584ea8237419267aa9051690d643c7e0917064f8797c2c7e0c8f061f82a7c111e0c370b6798ce415da09ed243485f949dc2315d1da69fee4eff20bd11892825cc2ee617330f5987fcc2c161f9b0fe588a04bff250053c02858d413a64405a0dc8314af00b1e5506aa8207c2f5e15e322bc540163f120c9313ac831a444e55ff98eea858249ff3175d05345dfe610021f8924bc85e44cef249f91140836a43ea21fa931fcd37e41b020b330b9987eacc9c14df984008324c15820b090ef982acc2f962673145b527e610020c0104ea833743fe60c0b0b9982acc13e60cb33a7c82cc415820d810490823441a8217af041087f04128a16790fec85af414c62becba7cc2004180209d5046e83374161208a106c082d0410a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f892c8e87d7464b6176b06d487acc2ee64f04ac8ec7e242f52086938225c476101a0d8ca88ec5ccc1166096b050d879acdc3b51ed0fae538763f120c6905d48c96acc3b3b210400518763f127a1d86249687612524c2cb50ecca442c694a1d8ae187f32e43b17d90f4254876173a086cb10ec3374152616230b3e8218c188617fd05fe8dd741a0e17070f2d8236c154e0ac70fa9835742ed9401d84ea83374152616230b9d87cec11760cbb052d8796c1ab608db0b138349c1a0e1ffb04d38d48416261e630b3e8218c3e8a0c430fa985ff415aa0864b4f6c275413ca7eecb8f6c33942d7151eda6928248ac3db084305ab507b610860ce6bf76c33542fe22be2b776d51b410914eed847a87cfaeddb09d50bf2827dacddb09d50bf28773af5db0bf104869ec142c9a16f5161f54bb613321e9914d050bb62f862c24be76cd59462ba7c853a76533b62c5a7d88ba76c3004109271810b268a0f42dea1ef50f148b0fc1a82095d05f89ec1410c65d2cb7b6d75b415254f6d866e82a4c19460aa30b8951db619ba0a93065182a8c2d7e0c0d3d8254db6180208490b18834c44cdd5d6d8b438261c14b6175b065387c9c6a421f13044982b8c4529496d8f3185892e2db21212692545b612d6092d0b99832aafcdb0c9304b582dac2ed61733055987acc11d60a9b048d8bd0418260bd30491549b611661e6b1fa3509b612f20c39041c8ee92d8db3fd504ea531b61a4e42b10f93551b62e76090713de511b614c616f50fd6561b613aa0cdd0af18c674ef5a17130f898298c176a16bd061c825e2ef5b0c0104248275419ba0d2705938296c3cb6173b05fd8241c140e1e290bf88dd7418ca0839061c87d141a8216bd0f31954242ce20c59045a83492c35b492d13ce85a14ea695ead84248275419ba0a93065182a8c3d461f9704db9f5341a3d4aad86498314c3d360d9b0b9982acc15d6371112538aaec4cb554ad86008337412ea0d7504ef87fbc2bc61e6d0fa390964118d40ad84248275418b6165b04ad82d6c14b61e5b06ad85d6c1a4e0d07045d8201c3e261e290fa285cd47dc95d2d866e8298c587e16bd0f068d2b42c9a08db055682b1c3cd9492d8424833742bc63a9d13ce8296c1a4e17130f898298c6a422cb50b5e82a9c3c521e0d0f2d85fc4118e176cb116c7cc4192a09c5058487c942c694c2d86499ce543cca1dd50bea85b9419ca0b650fb29a2d41b261dd30b4996f343dda1fe133e68240c2e064398b3e6de8d43d3a63d10fae56f36999a4dcd21e68210c3f9e08cf36e650f36153e093f05f695732db9b1ded2ae653736147e08430ee75573613aa4ecd06478257c2c7e081f047785b3c2bc6348d0f638798c14b67ccd124653b3613aa084305e782b3c2bee0b4f0ba7882042bc61ec73cea8296c3cc67ccd86998349c16256ccdb88683492999b0c01042482a4cde9a0915068a82c54102e1dd705878227c153e08cf05b793f5417dd6f4d84248275419ba0a9322a68328c15461ea304a987e5c136e093f068f87fb4fa9b171306938296c2e7609070f14833547dc9454d842482a4ca3ea1f6d3d2685c74113a0a3f0b778587c1a7e08f50f318578c1b5a22f50b895193617320b7cbd26d663419ba424d045e8265c196e1f8f3cf850936109209d5066e82a4cc71a4a8d0fef8345c146e081f047785b3c3cc615e318ae85c4c1a4e0b27052d8796c2e760907065382e9c3c5235210fa98dd743f2a0c39208685af2c71b0c0104ea833743fd20819050c857dc181e160f0f318578cc669598d86008212419ba097506ba8785c106e1f6f0ff78798c2bc6171306938296c2e761f470f1485fc416d94a8d8600821246aca6e0d3a46858c41a620cd728d2878dae91b7e0d0af19443413aa0a932770823d4d61a09e70f3185c4c1a4e0b27052d8796c194e0ba71a9087d4c3f2a0b9d06a18574ad61b0c01042482a4c54da0b4f0f3185c4c1a4e0a5b0b9d8241c194e1e290fa98dd74173a1fa104369c4362ce20d40a886c7b3c2e2e2a6ca086c330c4e297e0d8ba78779c54d96e0db53a833742bc6640d051e87834596a7c850b26823d419de1ecf0b8b878dc482a1e63061c85fc42e2623a53c9a590361802084904ea833741526162305ae8c5749dc27c850b5e8298c2dea17130b26825341a4e0b270b938303414b61e5b06ad8329c14761fc705d38251c6a421f530f1682e74198615d3043682df43f2a16310b10879c2a3eb0801046e956d41ac27cf50ef482fa41b1e1f8f04ee82f7413ee0a0f044787fb42bc629d519ba924542fed7cf58fc48212411ba0c93054996b5462b21f5d059982a743e520c5d041985ccc12e61eeb050d877441246175104de85a0c1a86177d36ba83274147e08bf069f877b42c5a71810606897a417996d75a2ba935d619ba1f3d045e8265c8ba94575af3a8323c17da095f068b828dc103e08ef0af19e1d4a0e95e758ff69d9d4876a15f6bb3ac3004d4ea52750f20834dce0ea1e36b53ac287c3fde7075060f549d6d8ea1e170fb78798c2bc65074b63ada1d42bc67875283a8225ce0ea1716bc3ac33742cc665c0b43ac33bc15de7075be429c602a0eb084904ea82a4c2e260d2705938296c3cb6173b065382e9c3c5235210fa9833542ba60cb50bf89d4d2876b0c01066e87fa41032160f1bba879e2ab6b08010fc48237419267a350fae87ca4165208330be8825cc1ae60b730fb985ccc11660ab306d982bcc18960d0b05f5877cc13d60d1b0b848248c11e209bd0b41833f43e020a0104508230c19320a8511485a2d6180209d5066e974d43fd20819050c82c3c2f1e084f0f27857dc181e160f0f3182fb42bc66d3506478210cc66b43d5309a822d42cf15d35ba1a9b4d63dda1fe12b1a5d4d61092173b0add825a43c5179358424827542e7609070f14833542cc96135853d825ec14b6175b065387c9c6a420d12ab1ac7e243d3a4a351d755e8d610025ad50f8097862946b08dd04b985dcc2e661eb30bb58b0942dba15dd2ab45d0d618020849054993754122a0d15058a8205c3bae) (ReplayFast.packedGroup 6 0x5790ac51c23743eba099d30e88a854cd860add31615fc8e19ba1f3d04cb858f41a7a1e1f0f778798c10e25b238424827542c4615e30af88c84c13121e3b069d82cec14b6175b046d85cec17f609073c9a8789c114e1e2904ac85c4cd3da1eb9062182ad44ef94e23864585a2c2e660ab30f4d82dac3c366a23b6d28248a9447518122115c88e455a08712384882043d8e15c7052d8356c3c7608bb155685e2288470c01042482754878673c30f48836443bce09e705738578c3cc63a7d05ca85ed41b6a0b1305938796c19f64bc386a187fe2e7873cc704779b70c103d43c38f0b87fbc3ede6dc38af88c84c74f975c386008212419ba1fe9050c87d9c161e160f06078798c10e2092506038281cdd870a5b0f2d85cec127673fcb361c7e249e861dc304918346c1b661f290fb985f42c5875cc30fae87a74a9855cc3846e82dac15661f2b33a85530e100208dd30e88286c3c3617330559878ac2d161f2b05c68363418fa3b15040653d0e11ba395f061e8248c774208eabda1c324c60321f5d04ce93244955a63438b99820cc59817d43846e8324c2fba1fdd069182c8c2e461f23045187e4c10a61797055b87adc2c9e0a5f05ef876fc2f7e16dd0aee87a4c1b26513d045c9280cb20678430fb69710cd8860c1d2e3e85bdab8874c433621c339488854c43b22183074df0616f6b221dedf488870c1d0b7b5e10ead0660430f32827543fca5f831b065810ed50677830b7b97e0eb43a6f838fc4989f4139177838604834b49d062aad045d8356c2b8e20810f1f9da0c123e79830b9982bcc3e96081b193e8575468b616551d615e60e1002097306458286c2fa20db904dc8d50c124616c1146987f0a9d0724b317b15da0e2bc6401cab41c7e2418927f03304198a0cd5070ce506b29140c2ded52838bce821b2c5077b7d0b7b953f415660cb3347e878fc410215c705e38356c11b608bb0fad8aab46e122f62b041c7994f6fa360cbf81d6c0c2dee0ce5242e85d747d7a15d51a2d892ec12455b038604827543fca6d03125983594d27a091f05448c84ada0734c70f1f823b447260d652281da4f471a6091eac81c3584fc061f6d0bf085bdc6c1a34c723015f80e3f127a0306248f564166617330fd58922a8c0708110f1f5e80e7ab20b33105087cca94075fbd367e8799419ca176506b285bdc13de091f220183584183a74bca201d0ff4183a1f8911619dff412d6176b0b9987acc458e1ff30bb98ac64139177fd8fae9eff44d023efd04055eff6109209291317821c4e7fb2aad0f1482bc4131143fd8fc483124183a74bd3bf888b0c6e121e3f242e87d7418ba08692782857c42bc6097306b982dcc3ee61733045982acc1b66086b0f958346c1b1a092305fa8570c1b3a7b051af18318ced620988b67ed5df42dee6f7d307e553f63f120b7305b59e3f63eba58fd843493c12d1fb168b0f95836e4befa09b8b07ecd834183a24b33c5e57df6490e0800b7bec35843c3a40bd1ca755df63f124a7d062497272f6fb08010fc493874f4fa173305998206cfcfa0ab30f6585f2c16d61e1b0b1a87d74124617a90fe18222417e61eb30f45836e46a0609b8bf3ec20043be6168b0644822241b7209b904e08e4f2f4fb1f8904f9825ac54d14a7d8bf0971f44d02627d8ff990af42e662362ae3ec200490fa0ab30659877cc2d160c890444826e42e62393ca43ec7e242f961e1b0491822a449761634afdec200413aa1f6d355e879946c1a1de504f287f9413de091f24de968744d021ff304058302c2e6608b305598322c11960cb31e0e8fed416320d80a4dec795416e223ed0fa58232c2e6608b304f98322c3b961f330b1a88b647f6a0ac505845aaf6a67a74bd2c5e8c4b42fc216f6a15ec7fcc2e660c8b06dc8ad6c137174bd867285d942dee470904f75e2f6a17a16f6ac5ec275415267d3d3f9e85bdaa17b0c0917b1902f64c5e2aacbf9ecbd8c2f6a2aad0b9d832ec14b608db06938269cb67b08930f8982b8c48ca2cb4a99ec3584ca7a16f73e9ec7bb43c7e7c85055f8303499da173eb29ec30244c5e2aad12599a4f62eca0d65133e827baa27b09d50be7973742dee0be5311e938f67aea1f5b046d82f1c691a0c1d1ab2568f6e47a6a3daeee928f67c46348cb91ed6424729d523db8c082afac47b55dd3eee90f72f87b1e3b1410960f2d87b3e231ab2960f4bee1543d8fc4832cc15660c0b1c34560f619ba1e3b069d82cec641a0a5b0bad8236c194e097b04538d4841af2097939a087c4af7bb0c0112d083372d7bb470917b1827bc12ca3943048f50f76183a394ebeeec3074b2115ddd95569b77611760d5b0ae38d232abbb348d0ae38356c11762aad060e8f88a93bb08010f9082032a3bb0c0104248ab042c3a1ec70ae382f1c14b60d5b046d878ec11761f5b155692b763c520b890bc4833c470c142dd905583002f9bb2d5f04005737618127a9d0f328775416ca1f65048f827bcd73a5e5d06b09dd743f125a1d04e48302c15667ad4b7aec7fb4efe26b08bbaec7e2413aa15e30ff08c56416c21e3f059987ccc10861fed0b99822ccefe229d504b9825ac3e160a4b35848cdd43eba15d906a2859bc10d21f05055782be43ba15e5dabce8578cb4ba465d3c2e878faccbb0ad50fa95197610861fed2d845697613aa785d0f1f8210c3fda77f136369ac24176a56f106938296c2e7e64890b1682afaf0bb5769382e87d7490bb3be911635c1763f1217a9043493c1416e60ab30ef987cac96221708abcec7e24b43a61c0a3cec7e24668e09c8adcec35743c656b9d84ea87db43dda0d090f1f8210c769a315d1ca68798c2bc62a6d0b89961b4d6120d27059385e5414e20d45052d8796c155e0a0737808349412460bb905cc8570c6be97a9d84ea918742fca5c9d0fb687bb43c7e084322b25f276c63209c8ae4ec7e24ae3a31590b7082ccc19661733055987ecc12e61dcb04b58302c3eba26810434831a43ba216353b8ec27e414a1571d8fc49747413921ff3060585ccc1566097304f9832cc863b17d1306293c12ba3b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31753ad19912c1a4e1727052d8356c2e760bfb04838329c190e1e291a908335415e21fb5063282e543e89644b8424827542e260b13200e85cd4156a35210f149dc442d4e0af106ad8262418ca1ffb043887d128f170a931a9089c543ea56b8b858985c4c6a4242d1104058e2e16f61f7b052d85d6c1a4e1ea71d3a5d62e11f60cfb052d8796c71d5798bb64582acc19661ef30ef98222c2d16162b0f9585eac15d61f1b054d836e4137208dd064987ef4187a09fd125385d6411b217330ff985b4c62d56c8b8be58786c1b36092333059622c2e665f0aac45c237419260c8b06dc87ef4fe16169317135fc2e514a0c92af85c7e24ba4a0c92a785c200411ba1ee90af4877a42fd217670f2b8243c2e1e098f06c787e3c149e1eb9054585a2c11660ab305a5821ac16e6710b06db82bb4a9c1710b84ea87f94a9c208ed04479668c101e17650f9685cb42b89660b864987d0c2d2a329906295a82e100208dd3a05857a43bd21e0f04c787ae4d8174e2335e95302e12a2388eba05c2754e926480b0f3287f947682500b3d295202eb2660bed37f95402e192609930bc9859dc19ca48d2b7f9d31ccb7e60d1d05c782e7c15be15bf2b1956fce87e60815068785c7c1b3e0c5f396950fce109209d5066e82a4cf4a6176506b2933cc3e3a089d0bc785b7c137e0bbf0b778587c2bc615f106b687d1c118e0ac7052d8796c11b61e3b06938271c2e0e23f10bda82cd4162656f10b328598c5bc54cf38600833742c46537304a08206414320b0f04278793c127a173d06078583cbf6615e30af882994120e0d07052d8796c2c4e0d2705538310ccfe1537384248275415264173389983454162a0b6f05f792a8c2bc615f104838296c3c760d2711f885ed45de94173866e82a4c197a0ca305518354c3f2e0b3d0af78347cbf6675a30af888fc41a760b3b0bad8236c3c4e08a71a3d531ce7682607338399a1cce2660c5f3fd987bdad0e70d0f3fd982edae0e708153fd9879dac0e70d9f067b9fece19ca7a52afd9c212413aa0a932ad9834743e3a089d0b4b85e3c1b3e09bf05df9e94c1aca161f0af1857c41ada1f473e998231aab670cdd05499eacc157a0ca3055185a8c3d460d530fcb8317c2b7e75a33d2985d941aca15ef068f857c4a7457ab3860083374c1660819050c87d9c1a1e0b0f05c78213cf4a6176506b28303c2c1e15e30af8829941a0e1e5b0f9d8aab474f960b384248275415265633040a83454162a081705cf87e7cf4a60d6505f78578c2be24aa304838341cfa670a5b0f2d878ec1a4e165b04e38dc2441023b6505c4564ce2bae17373e689e94ae26756330b8f82b7c13be7a53067285d941aca43c306bb558ce8aa63b4139699e94c2eca0d653ee983234d7a64a2304ea83374132e163d069e8787c3dde1e6304388578c2be25b233ad185e5413123b7d0f1d82cec2c320a5b046d87ae4120e08a704ac9ef4e162617350b325af4e19260c8b0b4585ccc15660b6b381c5f74e3f1271d3050d8246c1a3617330f59836cc3fe6176b0fb99e3f4139171d386498248ceda60aeb36d882acc10660d9b14525db4e1a5a46d30b1f92b4a8da75ad322c987d72b5a7096b1e599364a95a70d1739e15cb4e3fce179f3da958b4eb1a637092384882043d8e15c7052d8356c3c7608bb3c69caab485b958d38fad8e4b4efe148d3846e8efd43b9617cb0fe585ccc15661eb304758cecc2d16091b1853830f2f6a73cc7064f9754c77ea1dcb0be585ccc15660b33347e5754e2eca0d6506b79b70c3bdd5553b8b68d302caa709ab06565154e76825e530b3b8339477ea1dcb0be585ccc15660b333f3e5794ef4a60ce50bb282bdc12ce0c770f319a94af4a730192f4987d72d4a709d506969564c12d60b6b0bb58c06473a21733055987acc2eca0d650fdb823ac3d36168b048d831dc14ee0b9504918578c2b864d9305bb9998c96c60d270593829c414b61e5b0f638281c41020d250b0c821643d7209591afa5364e11ba5cc32bc85564e3eba599322c9c324c2da661d0acc9c7e2414360d1b0b99836cc3fe61f732c7e82722bd270c9317a392ab4c6862758ab49d4a4c10da0a710b38878a4ddda0d410fd09ebb2a5270c01066e85bd43dea16bd06a087c3475e974938fc4831243c92094904949ed0c3cca0ce50bb283594f9a20bed27119a98c14ee0c7705db82bdc3cee1ef706bb833dc12ce6312a589c7b1c194e2081195058c4e1802084904ea833742bc61e6325b19d38cd0266a13052d85cec2b76087b054387d1cddda46e30f1482e0419aa17f12b3185db412d20c0304468274416716a13842482754180e0d27058985c4c2e6a0ab505da90074ee220d250f14858646eba09590f5c5a04e1802084904ea833742ce246e3052d823ec1a4e0b130b8985cd4156a0bb506998d484803a7711124682a9c2d4e1ea70f148796c1ab6175b0bf88dd743b76095b0fbd831942ffa0d410fe285af42c720c61053e823e412d20bf9062e87edc73d21f5ca371c3004109209d5062d85cec2b766eed06a0878a417e20c61066a9598c12d174e386008212413aa17b5065a82c4c1a4e0b27052d8796c18b6173b0fa39bbb4140e1e2904ac85fc43cd21eb90bb6858643cc26ccca5b1c3004109209d533318349c164e0a5b0f2d8316c2e761f470f639bbb4140e1e2910408256419aa17f10f5c85864acc6176d30d682434196a6cccab31c25743eed666384ea82c4c2e260d331b1e5a98e10920a932c3185c743e3a089d0b0f85bbc2bc615f106b68798c10e21f4717c385eb2b0c70cdd05499268c197a0abd065182a8c2d461ea306a987e5c2bde0d1f3ad196e8a8f47093b3dd1c796c168d5ba38f4e9e68c2be2093f29d1c21c413121e3b1ff08296c121a1f4705b65d68e13aa17b515568e794162579a3be5182372b3472d2d1a6391c22934708490549834b4eb8652a3048a83454162a0bef3b51c2dbc3cc608710f128301c14b609072551c578c2be20c64a951c2374fe464a233e51d628c12d6176b2e619d28e2e661eb3047587a6c1236) (ReplayFast.packedGroup 6 0x78fb866e835e412f2206905cc830e4684160fb840082754128a0d450f57858bc2fa24f050428823441b017b7b85b2825942cee0d6f0b88824748e11637b84ea82374128a0d450f578f9442c5d757bac698a9b440d24c6d053d8a75414b616e304f19e16c9625617b86198314a82f72f473b3d5f9ee11ba72c10fae988c44eb1767b86499d2447db223fb3f368f09ab4f773890fc45a9ee11724a7b8fc48324cd4161f6d303d87b24102a1fe70aeb8783c1a1e0d9f0bcf8317c1326179328059234c3cca5d52b03dd3c2c76824a5b26dd57eee13aa15f10af1835b43e8e08c705638296c3cb608db0f1d8596c2ff617071b8487d1495460b3505c4536eeebb60d652c5d556ee2cca65bb8ff8835028b770a8b2e1d85a2ab3772da10b035a6ee3c76093b052d8796c17f60a07137a5faee13aa0a93163e8262410c61e3b059d88b0c14b608db0f0982fec120e0ca704539997457c57cbb8af192a8c120e0d07052d8796c1a4e09c7104087c4ab1775181385d5a2ee9546231515d05c2ee3f12553b04e487fcc10161733045987ecc12e60c8b050d859cc96760922ad9dc237451b20c92a59dc20049e0a17d10528828042d820ad1058287ae29a771747046d8781aaa770d2d349d594ee1802084905c88e22c1a2d693bb89d8324a9277423b0af65c4eefc76513b86b9822cc10d638debf1dd3c142fa21f51066882004192664e10b6987eac6a2a1733049182cccefb616c106c0508ee175617ab2e1dc22cc1566086b05b995382a87759a30577825bc2bc60c0d2b6d857c4d73672daa81dc7fc42c721664a01dc241c1a0e0a5b0f2d8349c8f3577db864985b4c1b3a2d15043585ccc1166170b0f4d835cc15160c53278287ae43b861f510eec5d76e3f12635b20ad827241a5a69daacedc770c124569db846e8bd1c955a35150baa8248c7b6e2bb317135bb6edeb60a5b1d855db6ededa4cecab6dc27543fca2d2ca36dc2d3412a216ccad6ddbdb42c996adb869e8b73c167d72db866e8f88c410235652fb8878ec1a760b3b19068296c2eb608db06538261c114e35210b2687c4c12fa24d4a06dc29c43c497f5b86008f40410916f5b86008316c3e8e0d4104f882db28eb71ef506388593410da0bad0431831b4ba59635b86499d66c50620db90b9983464143624a7049187d0c4cb60c3310d95a56e17ee0d2d1ad782a3aa2b71e193acd836e282b71ff3050585ccc1b660a1b0bcd9622c1245665b84ea832d4555a0a25212085cea94b71f890624824a4f3161e650eea833942eca0d6526cd5d16e13aa0b35065a9f104e621785b866e82a4c3d8e0ca70b5e8258c3ea5605b8b9d822ec19760a5b06ad8236c1a4e15c704d396e6a8f3709c7055396e6e410267f0b5cdc2754166a2aad0f9d822ec3cb60d5b068387fec60854d9ba8c09266aeb370c8b0b4585ccc156608eb0f4d8786c4721499ba99595a6cea36409b053b82fbc1a3e1de704b78798cbe95569b86008212413aa16410f20858c412620829065b826dc2f021f81066b85d5c172a1e630f128301c140e0a5b0f2d82f6c12760b2717da92c4c3e21409b842482a4cea36471b048a83454162a76a30f3b51c6e18020849066e9546c3cea1e170fb7835dc3cc6087138a58351cdd860b46ba8ddd70c176d551b84ea9d5ac3dee0af704b387edc18ee1e6305ca8578cfc35411b8b6191e2afc370c0104248275419ba638b3ac59006c2f6a0db505898349c164e0a5b0f2d8316c2e761ec70503878a42cd2736b3c9a834942ce20d410bbb858e41a7208f90b5e82b0c17f1401b86008212413aa0cdd2a75907ac14b60c07069382c4c2e26173505da834cc6a42401d3b88892342d4e1e291bae8356c2ffa095b0b5e8216414fa0d2505fc859c411f2163906a0507ae1802084904ea8316c2e761ec706539bbb43c523521066a85fc4e6d60b1305938796c140e0d250b388350418c256633a9a553ae180208492c699ae2c1a4e0b270f938296c3cb6175b0b9d87b1c140e09870f14882043eee736b0692859c41a8217770b06933b2e6d70c01066e821643f3216bd06a0877c41a727934bab5c275419ba0a932d358328c15461ea30fcb878f4167a15ef0b579d68c172a08710f12932ac140e0a5b0f2d824ecbe555a6ba135989ac3cc608630f779272ac4d71e6304f3509ae1802084904ea981ac3d220d9104cb8279c15ce0b950af19d62c74fa09d506da92f0ac0d715e33fd5501ae180e1e24bfd5c2754e7560c2f0f778c5d4eb465f2b3f658296cbc960d2705da82c4ae757084904ea83374152678ab0b218250c2c7a0d3d06579d68c10e20b9526558296c2e765f2b0f14824ec16760cd505788796c11b6793505038229c12b20d250589858643f320bb50f5c9972c19160a6f0b998267459c94cab8b11878ec2c4e0d272a158feeaf15709d53ad18c5d4be560a5b069382c4c156a15f13fe557cae1802084904ea8316c2e760907216e878a419aa0af10b3289eecab95532b86008212413aa0cdd054985c74113a16970f9b85e3c2dbe09bf05df833dc2dde161f04578798c172a08710bd68351c168e1747052d8796c11b60c5b048387b1c164e1e070692821643f3216bd06a08278c3de20d393de9550ae109209890bc482bc45a023708b415c337415261ec7065385af43bc61f52bfe5c300413aa31753ad182e244f766dcb052d8349c1626173505da8d484ee2216a70b328356c3f4235fcb6e5c300418b66eed2ae5c7e841a8165cb86008316c13f60d410b1c8261293976ecb3f658aab41176297b13175fb2e769e377d34a55bb2e109209d50af1857c4642644cb0f1483354648642cb052d82fec3e8a4ad0a165c27543c761627069389eecc43a78cb055a87c4a8997401d13175e32e180209d5310e83354815a1f1306a082ed43f423e7cafa5c212413aa0a2f04b782e5410e26d4b052d878ec180e1e25046287fec1ab608bb0f148aab467756d4b842485cec17f61e291556823142de2213d0f125a52e629e21d512dd5c52e18020cdd06ba87dbc10e21facaf25c212413aa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f572c6b8314c11a61f430efb9dbb43fda356515369135cdeba09a3040787d94152a1ec4a26bddbb43fda3d8cac6bc5f0c2fee76ed0ff68d59454da1645230e8af7476ea0a0ea7abc5914124577578b019f55aaeaf1fe1325359d5e13aa0c930fc2825141a8a09230bfb877dc3e863f64a1abc7f84e2397d5784069d65c3fc20d8ca6abc237419260b330f9985ccc11660b2b0ef5824ac2da608c3056e85ef4fcaf49dd0b465795e100208dd063a829d42d19565797a393242ccaf74a70f32820d43baa0ce50b7287d9416ca55a70fae82a7418ba65970b018248c14361e1b068d85ccc15660db3059987fcc3be61f2b0fb99565c9b9a0bed2ecb8233c2bee1fcf05e782b3c169e174f0b67882043cc615e30f6388e94ccc55d97bacb8210c3cbe72a6bacbc210c111d5597a7e39f69acb2f59970fc787b7cd12d5997ba4b8233c2bee1fcf056782d5c19ce0ccf0ee782d3c2e9e0c0104249f69c2d9e15e30ff69b1b44342605b0f319bdb49dc2171306938296c3e8e5692ba4bd125c3dd21f0f344b5125e812e17670b0b9a25e8c3a0d2d0fc498c64c12f624504e45025e10920a933c8b824541a2a0b150eeb87c7c113e165f05f782dbcfb4e0a9f0af187fb43cc67d17a1ea85c4c1a4e0a5b062d8241c3d8e7bdd04325e45e1802084904ea9305c3c8216310f18824c41a620c290feb826dc2dae0cd73ed3828dc3fda15e3201d835b414ca0c650fa3830e43c6a0a5b3c3a901aa982f08010fc48275411ba416706469d79c10ea083d066f8777c11021edd0eee85fbc2ede41150b9987fcc2e160c4b0aec877b4eaf677f1232e8ed3462ba09452c36836bc125228fb05425d79e8c3a0c0104ea8337415264ae7065e8328c15461ea304a98347c2bde1fed27b697ab41a4e1795052d90f54e84e0c5b06cc996ea95cf62e70b6f87fb4a95962e78fc48212415264f67064e8363cc48a09c92613993649e0a17d1045f834fc1a8617510bc8830342c5a0bcd1785827329ecf67673ab395d9ef38e2a6cb3b3c200413aa08dd04a29f59c3bd20be904ee82f74e22a17f6beb3c7e24c48a09c906969309aeacf1f8937ae8203cc48a09c90ff985ccc12e61fab0be8834b4c9c14167bad39f69c111e095f049f828fc11de081f3bd387e2413aa08dd0af193e9cdf4e78fb19ba835142f5e0b2f0fa18c4c4137a0c3d067e9219c2e667a1d13ac5219e12e65f59278285f44984e08d1057c9e7a2df4f0bed14ea53e9e17da6484bbd3c248cec420a1b0f0d8346cc63217330559836cc16661df30fb99ca9afb4f6da73b109cf42db4f09030b819bf1aeb4f68590f2f5569e11ba096b05b585dac2e660ab30f5982ccc3fe61df30f95827ac2ee6091b0491826f4f54e1ddd27e385a0af54f08dd395382f74df8e1682b953c20043f1239eb278285f44e6b209c8b653c7e742ba54ca7ad0e82722e94f772736139929e10021f89046e877a417d21f010b2297474b43a09c90ff985ccc12d679e9318c5dc9e100208dd041e83404110216452e8e87e24d24e1f5d32128d00413921733040596d1c12e608b30be8879ac2cba09f92c635a49e12d65e19176e5c49e18021e4d04a6824346f397e278400823742bd21de904fb82914157166278b7a8a6828c4f442725139b6c2b44f0c9b171e96f1a944f4427047582bac2e660ab304f98302cb4f56c278b229e51a984f1645318c5d09e13aa1fcf0bf291db2884f08b905228dc4494f5682786069db6a904f0b8d06c6857043d420d80a013c3124bf8d7fc785229a71abf8f16452d0e5bf1e2c8a4398a7e3c200411ba0c75053a87a328f8f17030481941a2b78f0a9b0b4d82acc1b660b6b0bf99271a878f08bb1cca8356c2b8e2ac0a6e3c821cb38d75c78fc48e0347ab20869151d5e71e143a28acace3c30b4d38f0a83353d5271eb4f61f5cb8e3c25e4f7ba0d78b0e3c7fcc181617330559827cc196622d9064455b1eb2126c3cb363df3749e0946c7852d87b1c69195ac78fc49ab1ef9ba3aeaa563df374767d72c786008c6b4a18e2ba0a163c5d0414a17cc7840087e2411ba0a81064882a44187a29cf0ee85e31e2e0a1f54ac63c324c2d260a33350e89d62a18f15f1069d85d6c12f6097906bc820e418725b8706a059d1e3f12097304b59f3a2b68f1ff30b9987ecc12e63df2a9a3c7e2411d60aeb0b9982acc12e61dcb060593c142c6a1fa904e45e51ec84a571caca3c28b4928d6947916c9f9f2928f08e91dfa929ec5f761dcaa0a3c596c62da0b5aaf23cab0448422a6ca723c3374f3f65507064f830b49b0e0959041c830e417b21eaf042293e1cdf0e16770fb499fec14f6097b052d85d6c3d8e1f270b5e87af4d9f617330ee58efd43eca7d8706b75be1e555a4786a7c3c300419ba0ca7183285a9a8f0f35210f0e90e1ab70f0c01066e85e642c4216bd19e085a22870f2361227d5f61e6a4216630af18344a9b0f09d5066e82a4c12f20a7b0b3d879ec12f60a5b0f2d8356c2eb60c5b05fd8241c3d8e0ca705038321c1a764f07047485914d90e3521350385b8c13c61f530b5e9e16ccc0d6c8786b79921c2cee1e1d216e5921e3dda1fe10fb28efd43b9617cb0fe585ccc15661eb30599877cc2ee6431ca783c27541ad20b351556859dc2c8a1eed0ff09341c1ade1f450fb287e9477ea09711bf485f2a9a0f15e30f31984d2aa0f45fb0b3b87da4145a67fb053d825ec14b6175b065387c9c6a420a1d19708224c53aa086334155981e3f2a0b990b1282e943f696a0784ea82a4cc26a0c630fa982b543f6a17c504325b01e18020cdd04ac820e418720bd906a085af43d5e1ebd0bcc827d4d9f617330ee58efd43eca0d6f0b318350c16f967fb86bc8cdd412f278fb0f578256410720c3906b78211454421f651dfa858bc3b96173332fdc5d0cd9f545fb95569bbeaf3f70c01066e85cec11760a5b06ad829ec12b615c72136835e2ddf70cdd327d8316c12b61f5b052d8356c11b60a7b069385a9c178e0979061c85af4123a32e0b67dc237411d622a11ee0830f2c9f7091d227dc8b0c85b9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61ef050d85ccc16667cdd32b79babc1a8649ef24779c88ca3ba6874a4f7c3374152616433f57587be10020cdd064982a4c12460d430ae19616418a62d0f04cd8366c3d7a08b305598232c19661e4b2d6383604168a692f05a085c14160a656f37579fabce1de48efb91182d3ae1df476f04b88369416c65caf052d85a1ce4460cef057794774e301476fb9b78296c3c761687295783622e6df0c01066e8316c3db61ec72e57835042d7a08030ffe82582cadf09d50b1f82cbc127e16cf0477835146dfa2aad123e505be7ab27e6fadc79a4babcdf0c9324379f1bc1246585916128314c2e66099b06658772c11661ee50ae59e31c2c697c6f8f0d8246c542a0ab30f599a4bc15961fcb05aa9a6c2b0df0c930b699763a90df1f89062487ca4133a4d2f35d797ebe12e617730fb985ccc3d660db30f4d85dac1a366a22b5d7c200419261dd10be883484915e65af04918246c542a1eb30be98f842cb5f5859161285cccce6159af853d825ec14b6175b062d85cec1a7678d2bf57c790c12866adab757c337415260ca30b5187a8c3f9e16af2776857bc1b5a4d3b3e2454abea3ba087106779c60415dd5caf86008337418b61ec70413835042d7a2ac10686828e4140548af846e9dcbc1246585916128b43c2e660bbd064d85f8aee5f08dd050d8586c3c361733045982accd25e170b0b8d82a6c812217e30aec82b742f454d2f8539859cc2e6608b304b58286c13366a22b497c20043ba217d1069082b42c25f5dcf0400504be12ca1744bf17c7e241926169d0f4e910bc8a820c5304b585dac10660c330b9987acca2da0b330ff98582c2ee645cf04e497cc414d21f5126e7510be10021f890f4d85e6c2e660db30fd9825cc12d60a0b0fae9d884f79e09c922e7821a43e822f10bde7c7d743d3a2759049685ccc15560a1b05599bcc412455dcf8ee890b1c17a14dcf8400836043e820ac10be85173ecd9e17330f4d85a74c39e091b0f5994902c39f08dd0491915041ad622c7045985ef4177a6552b367c5a7411ba1eab0ef58230c177a17bd065654b3e5cb21e9d18ac990c2f99f08ed32679ed3c48067cdcba67c78ec8d8e7c3cb267c23b4e5827b4ebc67c275415261df9060287ed411f216c3184a5033e947a7c3d05c485e24180208490b78827c46aca2022bda7c23743eba169d0f4e9f9ec4eb217330595877ac1436092304619150415ba17bd04cd85a341166092b24ee5253e9aae4dc6b8a7cd594bee1514fad9d8248ac29f098714029793afc9f160332425793e83621788b727ca96c6e214e4f8b789fd6aec9f1f8904e4879542c6a0a95168a5693e19660aeb3fc75293e14c630d4b927c300419ba094d0f2687bd42dea0a0d0b068b082e89f0c010b438261c14b6175b062d834ec1712178905308e182c09f0b3304759fe3e6e227b8eafc7c7bb4f06d6f8f842482a4c122a0b150f1793c4416dd7b8f916c929eab71f0c930599832cc2e660ab3050d8366ce0ed7d8f858790ed2bb1f658f06ce87d7410d608b306b55963e4ef62758a2c7c27942fca174eacc7c3664ab75698fb7478337c3cbe79c737b68a9b4fd1f0d5f38c085d7add1f1f89230e91c3c139209a93a479ea3e19a20d55064985d7413a66c8f3147dee149e0a16092e47cc5f412e56c8f98ac834245f79748f8bd7831bcf38e6f6d18ae93b8454da0c01042482a743f5e08f52d6d8b63c121a0d2706a08296c8eb62a1ca387c7fcc181617330559825cc19663159278285f44da1e1f4304175b43e100208d106c082144115e1f2f0b979a09c165d690fb5078337c3b7e0c6f17a3978dc19260c0b050582acc1b660cb30bcd8c56418a617c3332b5a83e11ba0c93317b85f74164617230b6e857743d260d930b379f50cc01e1ff3060585ccc15660cb318ac99d1c7a85600fb51b87d74a7ee173304b9827cc3dd60c9b39fb85a0c3fc2576933a3950f4e54d73f78b728204aa7ef0b3306258c564d84e1dd50b72927dc2d0609eb0af582acc3d660b7305f99ca9a93ef08010fc495da43d3a09c9066885ea4cd8e0b730559877cc3e5617090558822b41b021e8d04d08788c150962f7a03b953dc5b4a092f17a3978dcaeee0c92aa7bde3dc50a21f432f1b5e3de100208dd0649831d42cea0d010f6e877741b5e507706468bd1c96ee57778ff98282c2e660db3050d85e6ce0ed4b77aa3b87d7418ba6bb73e3b87d9416ca176f0bf7945dc2e66275905f6824a490d2315d1da691974b0d951778fc4825cc12161f8b0f5587eac16364115064c82e8c94ee1f292f58878143ba14a778fc4827241b3a67470f04832b2f8ef1f892b2b85ccc12e64fb7215b551de1926096b0bb585ccc3d661e9b048d9c1de9dae0c52a83bc797c3fc275a6a03bdfcdcdf6e1fe1342c5bede8f6e1e5ea7dbc27e42d2a1dd10668827228f6f0bed0baf9a09c1abd6bb7864985b94fb6e0d610b69952dc9b6d7db78fc499094b23a09c8a6dbc7e24192642b70b9987a6c4eb20c530baf8357c12520b290f9482d543bda74890b1a85a1c2f961fcb052d82acc3d661df30bb987c243ba209710ba89d4d2856f0c930ee5858d414660c5329368266aa96f1f890b4a827244eb20cd10b99825cc13f21dd0a85bc300418b61edb189e5fcde11ba78373f1b87fcc18160a0b0b9982acc1b6609730fd5825ac19660aeb0bcd8bd0462b2665733a38e7ac3efa4541149a91e743d7a08d30fa182cbc3e5e172f050e9a314e3617e37ad1b978de3f120c93351b87d74b06e0c531892821a4994d5a37ba1b9a8de12d60b6b0bb585ccc15661eb30599877cc2ee6315939535d0dec86e1f88aa1bdbdb4e30164378fae82674c12d7837b41b91f1ab06f4bd70fc45a0de447a2761330e5c0de3f120c9336138c56416660cb30b9982acc3b96096b06058366c3eba73d7062992f5e14ba4ca6b9ebc7e241926099d17a750f5e100208dd04c0857a42fd21767052787c0413ba0bdd3bab97b5cc3ae575728ebc2f8c2d0561d78b7285a0c3fc26fc6af6bd9d5c86ae56d6a76bc21142f860922ab6bc324c111e) (ReplayFast.packedGroup 6 0xd1b0459836cc10e61f73309785f441b521791052893ce49bf1b24186498248c2b865b3b0bd78db74103e16d3064989d6418a60bd30ee18fad3988309d505498294c15c61e5d0f6a87c4c474a2a76e220c300419ba09792976835e3b0830d6118ac834241212718135848cd741af20b330b59823bc2f5e16190b9987acde6025b8f06a58252c2e8a36f4e7c0c27541086348d04c182cbc107e1ec704e38571c1a8a0a5b0f2d8356c157608fb0f838369c118e0867045d85dec2d4e35217ec08c5641a125924fec0c7e24109209d5054998c64139209a90f14821542f3a095160c0b9c0454420a530571879742e1a248d0f3685ab43d520b350f198570c144609230bd78346c19a22a24e0c0c275410aa09517380877e4f19e0ae30f2e823e4166a0a230f196da07860208cf0fe78773c19ce0acf05ab857dc2d9e0bcf5e808253d910220810f638271c2b8e0a5b0f2d8356c2f0e1647045d87b3c11ea461d04e7830342c5acc818fc48212551021e2904d48257413921ff30b9987ecc12e60a1b30978248c2ea24a1cd440c5e759601c88184e7830343d9eb08184ea9db6c99da09b5049a87cd42d0e1e8704c38296c3cb6175b0f638329c3f4e0ba70f93b9c043cbabb00f380e1c041525a7018fd9825ccc25d87018fa98218c8235bb01866e82b8c3c660913041189253960309514580c350c2b99f3018599832cc2e660ab30ee58302cec9dc301b02783394924a5a4ede80c82153a01dd01a0f68345b3a03315928c07b406e37e1fb6d680ed4042ecede0138df8259b6a03080104ea82375dc0216b506a2af8042bd21de904878363c3f1e0a4f04fb85ae4e3da6a0b0408835942eca0db704478283c8b7e080edf00e7805bc030c095b0067806e37e4ffef700dd9fcc6fe77ff0f5eb98056c0352cf373f7580612d62e3d351b7980619ba1e77067b87bdc15ee177727ffb700417dacc0105bb8a9b4bc8e0c5b0fad8296c11b6168705e385af43eee0a0d26767700613aa17e50fbbae0059803679f0fc4961bc18924d2f2fd7826743e52692f0be896e3cf9b9b80184ea82a4c16ee08430b16924c4e49e16870f438c35414b61e5b052985b0c18aa0863065382e9c8f154fffab4f85edaefff73ff25ff85ccc16665e7f0bdb8f564d4154bff850d91dfae7ff63ff2f3f879dac7ff08dd25bf87d74d0fe6b7f23bf8286c1a36173306d982ccc13160c4b04759595c3ee60b79061e879943baa76ff373f833daedff08010fc482124c0fe586f373f92b1c17863021367d8321412521f290f7b85ddc3eee0b7706c08256415b217510be8858b4181a1ded047a82d0414ee0d61062690f1c2d0e1e29052d85fc4a16d477f86498248c2da6507eb5bfdb9fc15ed4b7f846e825ace946176ab1bfc237413ba5e7f06db575fe12d60d6b05b585dac2e6608b3055987acc3fe61f4b0f1587a6c16961f2b04f58246c87ad5e7fb43f9b9fe3f127a1d2c375d9fe100208dd06049c6fc2bd21de904878363c3f1e0a4f04ee9e6fcd8fe63beae3fcdbf4d77d6c7f8fc49eefc1ac2447f3b109ec7a88ff2f4711635e1fe1036091b1d615a1fef482169d0491941feef7e2d0eb03fc7e24b0de0c49269797ebc3e52692ebbdfc324c2d260833116387d72f77f36fd15569aefe183a40cea5dfc7e2413920cd1309758efe13ee6a0b0b5c85d941aca080f050782044111e45bf848e98b4af37f09d50f3282f942d7209f6b8dfc5fb4ed7d51bf847d833ec14b61e5b0f63859ec691a0d78bb5fc7e2410924f3f2f1f828a42c5209970fcb85c5c51026cbf06b09a9ec8e3e5bf0b65fc34b4897e0ce735059637c3f1144bf8fc4961bc18921f2904ce934bcbf5e17d12a2f8345c10865437044b53cfe1802084904ea859043c8216310f18820a418520cb704db85d5c3fca713f06c4878ec14b61ec7349f82d5cd416494f1fbb828dad27f09d506a29d33ae27f0d61353d9f34497e264cf125f578fe3f12084905499eb7ce0be171d0f8e822742f1e16df05df822bc1a7e2881261f83584d4f6471f23f8530fecf3e08010fc482754b0de0c49059487ca4133a08a9269797ebc3ba217d120b783484a8be1dcf051f8351411ea09d526e69e77c2f6a43df0b7798f7e10e26950a1efc3314a03e0ad1050d951dc2e661f5d2b2b97eec8dbd79dfb2cf87ec410e216ef280f822fc15a20a1b0b16951dc2e6633190fae9595c574246df84b28587af5bf084904ea82a4c1a2a0b1505878227c3f3e165f0f179917c3fca679f0fc49037c119e6a0b2c6fd61bc18921f2904ce934bcbf5e416ea06fc27541a8a08010fc482754b0de0c49059487ca4133a08a9269797ebc3ba217d106909517c153e465f0bda9057c16de08710b4c9be3c180e0a07052d8796c3d8e167b1560835e282bf501f34978286ca8ee17330fae9595cf9767c5ea32fd717ca03e692f050d951dc2e661f5d2b2b9a2ecf8bf096505f75717e16de08710bc48a034df1d545fbf379f372c8bf1f8906b09a9ec119e1711238f82a7ae0bf0c01066e9667c12ea09df0bef82d7c5102799f3dcf99e7ef4827e2f04915ee7e3f12586f062487ca4133a4d2f2fd785f44d25e1f5f2dc79f37412be559f84219db6acb3f178923d182eb2f33f569f05675667e180209d5066e92c7c3fd20819054782fdcbe3e1fe52e4f857dcad3f6a0b1eac82ccc196617330559825ac14360d9b049191504db4a586eae4fc27541a8a0a79053d859ec12f60a5b0f2d85d6c2e7616bb069d8aab417120849260589e82be3f1f8906b09a9ec2bee1711064791c7ef99e7b1fac3787ca4bf5e17d0a58fc34b4863d731f846e87ef4177a1dc4a18fc20043f1208dd054e961bc18920929059487ca4133a08a9269797ebc2fa21dd106b0834842ea2416f144098fbca7de501f050d8586c12362a150b99822cc3d66692f059985c2c2c96409105a585c6c3f960b5506c0858d4118209650aec85d1415ba2974a80fc2374192609232c2c8b09418a62d0f0b998366c3f7a0bbd06a582acc3b8a0bc50f25904baa7df08e520bd58fbebcde))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca110b9d87cec19760a5b0f2d8236c1a8e08c704d3ae84778221f530431bfd83d4230c4d12ac82b3394230a937208878ec12760a5b0f2d87d1c194e0b474e0887d4d78231e5d0571879b338230863054e836b3582309d505498774c3ea60c55043182a742ba5e411912082123482308d7044aba08308230d650bb282b5c74fa08d6cc08c793cd2b5e8118fc482d251fc209730fb985ccc1b66166b068d947b340234a7b2c928f56300230d63290e7ff8618924d24dff0c230c738e2d0f05f58770d6f81cfe1b1bd8248b1fc308010fc48324415221dd0cbf0c7e2419261e150f6bbd7830fc31dcb041585ccc1b661f6b14037af863f1209c91a008282c2e660db304b585e6c8a81e3e1860085e24680a1e3b069d82bd414b6175b76f0c316c130e0d410b0687933ebc34e470fa76d78618023621066e657863c3a6dc2f2f0c7e242c6a0c95054a827244eb20a68ecf0c324c559a095519c86a78619261e5548f0858d414bab740e8f0c7954559991e18f2a82dc414d1a1e186008337412821fe9060c828642cae0d0f0f8782e3c2c9e1e4f04eab1b841ad20cb506daa8b838dc3aae10f32830d419ca0d6505dbad3842c1daae18474828b503826a7b05db8f564410a695af170c5a1cee91a2e18516a0704d4f60bb71eac8aab4410a173b05fb8296c11f60d4305fc6d38613aa0a2d253d8358410223d59064782ccc196609b30b9982acc1b660a1b06cd85bac12465b3b345d823543feda0e1843885e24501a0924ffb0c2e741b59bf6186b098f23bec31f6505b2823bc103e1e631034931b4b6b1b7619b88833948c4e16eb1db088b638ec3083506728333c3e9e17cf04fb8573c2d9e0c2d40e0bcd86185a0a830fa785f3c13ee15cf2fc770d86185a0c113fe37f5862bea3834deb0ee2841125dd6184ea83374176a16b566b0c7c4c11261ee3124a6d5862bc60864eab0c2374107a16170f8f8337c2bbe1edd0eee877b532c3cc610516a2285fcc21f89063485d541aaa1f5d04b585dac2e661eb33c3f7f9872cc28e610f32833943eca0ccf37ae85dbb1cc309d564508333c2fcafba0cb30c275419260db5069a85ad4f38ef62118aeaf18504c21f5d0fb5836cc105616350f69951dc1b5e335d64508333b04c309d54790a718378c309d50672a7186199e335d06a298bdb98c309d504f6828b5df421e650eea8342419ca1f6505b285824f38ef62118ae9bdb4199e176f0bf78cd7440d20d4505da9a63d5d42eda1218c89d63ff432c3f0b7a8e0d414da5adaf7d0c27550f420d550f2a836bc2fde09e57b10ab68466ea17e1066761e877742fba1b7b69fa3b774309d50bf287794199e176f0bf085d7c181a93a15ed0858d327430bcb0fe5822cc3d66086b0bb9953837b4308950497ac2041abdeda1ae4793c135b430c933ce38c574dedaaea12782825cc2ee617330f598582c11361e9b0fcd87f2c960a163504ea8324c153a175d04e9829a418a60b710bf787d8c2bc616330ae185f0c67da0daed750c300419ba0cd106d785d7c181a164d0b7a87bd42d7a2c3f06a0824e418462a5d052d8d7d35543d321060487da43bdad8a10b22827541a5af4a10f32833943eca0b65066785dbc2fde757b6650c3514128aaa20fa50e9284199e09d50bf2b9286f90a7e8ed250c5f85894364250fc49309c1391b8a184319293bb1431f890624859141a5a88a0e450c5f84ba3988a1ff9082dac156609eb6050974742fc251d6e050c33942dca1682ff90c7e243eba0c690baf83035ee420ce54790c5f84b239f7218649bec842e661dcb0fd587bac2d0616e52c347ec863fe6275906af823d596421e652d6d72c86e7ae17cb0559827aca3add32184bb8a2056a41e321b963bf7047a46090d0f06878ec1a763c6d052d85d6c10f6097b0f9c825e36a4309d5048ea5487d24217b5155685cec19760a5b046d8349c134e97c0f490c337499e20a92e490c2754191a0a83066785f9411d2b6216f10be8838243f62105f68c5746acac440ef10c7e14108a0c4506d7824bc5c1af62185f68ed336c4316457910758863eda1eed04bba188490d23d74c310c7874e479fa21f91082fb4625a09770f76941db544309d506da834d4c5edf22186b082fb4fc9dd221860083374b07a40cf0bc482e242e761f3b165a827c414b61e5b051e8350414f60c7b6a10c588476219421864987fcc1416173306d98772c2f362acd04aa8314bd0431e190b626a08618021ec705e38296c11b61e3b0fad85e2417121fb1191e6008618021ec705e38296c11b616870fad8f34418998fc18bb283594a655b7c193e08248baf8316f104b665f06b67a0a92f3e0c30043c760d3b052d85d6c18b60987192a66f0618b6f3c0f5e0c300419ba170d05868b083e7830c0104248350413e21e8905d88cfdb878309f1272760f063da20960fee0e1704555a3e231e91878ec12760d3b052d8796c2eb60c5b0fdd825ec130ec44158e0617062e7608bb1cca8296c1ab617bb053d85a1c12b615c758e0c35e412f2164d3dee85bd43dea1e58c0e0c3025bc021f6d0f7682bb56d0208b9066e82a4d7a02461d7560b8b043e7a08bd052182d4c2ea60997065ba6b0693de163ef560c27543e7e16bf049f85f9410867749146a93db3c58309d56a60a03042d2e1f370bc785b7c115e0d3f045f99bb49b9a0a3f06a2b2303a98309d5040b8775c161e089f0f4f878bc133e0a9f06a285f941086c8c1bba485a1c1b0e0a5b046d8316c3d8e0d7b1536b110301830c016ba0831041482171705738345c112edd017ba0c30356101b741854a8314bae8309d50bf2aad04151e0c8f0f47858b411ea084306069bdb41099ab4184eaaf5042e5e0b5f0f1b87f7c1a8a394d15368210c62ba3b4d62206f5079a829541051b987b4d04e0d36e6a0c300419ba097504af9567c3ebd954184ea8e5359f028941041f87cbc54da315d1da6835158881a9418f63835ed8881894198ae9bdb4769a7749059787e2413aa0d456c2098c641392c44115369e014fa3217330b0585c2c3e9608eb0f4dac9042c36) (ReplayFast.packedGroup 6 0xf671853987dccd25dd671865387c9c3ea608632589719c70c420856c338f29c42c6eaa71050ea22c4e3020936d538c7fb48f89ca71cfd8a070584e1f271853d825ec14b6175b0f6387c9c5b1dc271c438bc6443edaa4710b88b3ec413aab47106a285cbce9121f2eda38f1ec43e5e39956bd8791c6b21252f0d238c27542eee1f770fdb8351590e22a6d062d8296dc5c1c871f8d8bf6c310e3518106b0bfec360e3168706c38296c11b60c5b0f63835ec66b9ffb1a498a1885bf6388b17ed867ec7d762171143106bec6e302cfb18b438f1dcc29df7b18fd4858d36f631f4306ce75ec6555ae320cbd8c324ccf92165cd3d8c33f413b1c7b18606bf7030f6317553cd87eec612ca09a4ddd8c200419821ec10be87aec61a5ac3b0d5d8f328413a9cbb18fc48324c8c3ad60118ac87d74ccae71c1278270ec6aece1ded5ed87f6c7b1621776ded8f1ac42faa15d55758a86c4112a08dd066e9e71cd0ea1e6318aeb02c5bac20b270f2d87f1c1a8609bd149a85df42d7a16f523267c6c62d0e0d87052d8236c18b6a940d0d8c2754f38e88b160589c49c1a8a1f2f0b1685cbb5d632f41057582acd9d2228b6db58c2754176a0d453f9b9a63d2561c6b184eab22c41b6a0bb5069a825141a8af8b1230e9a43cd31e92b14c58b12c325631f894658827243fe60c0b0b9982acc12e60cb318ac93c14da1e17d0c658c324c19a20d5518929b23c18a60a5d3147712c610de71810fd77e2c62eee98b16c58dc6043eed98b184c385d6c3e4ebd60e458de71d816188b18b438261c14b6175b065387c9c6a42bd60e058c300419baf62118aeabcc412f21ef533136bcc618020cdd7b108c5741af209792d6d878343cc23ba4e398c7e2419260815060a828543c2a1fe70f6b8783c1a1e0b1f0bcf8217c18be0a2d4c18a34c42c060843064fa07443eda1eed0b3b8db3450998d31f0988327d2262f9310fb687bb46aca16771ebaa1883f26381d1048185c0c447a08eb0b7585ccc1b66097304d9b80c3a2630c1d1a86644c62ddad830f098c275544620db505da834d4128a1eaf0474ba0c42c6a7b7b0ef7830043fda35650af188b0c54da29d50f899b1b4e29e0d270593859dc14b61e5b0fb28241c3f8e0d6f36039663c3cf1a2318ff68d59454da97e10ef79edecad8e16770fb4858d43b9617337b108c5758242097919ae858bc12b265fb0f576e0c618460984ec18c220d03a198318bf282753d0631dcb0fe585ccc3d6608eb048db3f84936222a0f018c23a4f9ba4399307d859dc183a5b291ab2a5f84b2123e23691063f4611d21f89064987d7533a21e9d0b4e8bdec4cb60a33052ebe74597a20a170beb8272397a31f8959e89f31c1391b3d1840087e2413aa1fd10418830c42cce165704eb82cdc116e16b70bf2a734410ae0c1d1a86830748e125909046b8e50c559a0ad6fce8c7e2411ce0d5704e466746f98e1f8978e882924d58d89d1be6e85f43e3a30c9306ce85a4c3f12165d06a4821a4414981d18fc4af1443cca0835061ab9b442d92d6d0e768c324c1b3a0c531e5987eabada3ff11740887d73cda308010fc4aed443fa20831061882324199216670b2b8275c2fae0b37045b85adc1492ecd1042bbf3443fc2cf50fe68c786c15661df34e68c7f842e11ecd1da68835942eca0ad74af08235b69a30d574468835859ea2161b0459821ac1a5a2f4706ce7634612a24c0b0602826ec2eb616fac468e18843c3a348d1ca687b1c2b8e0a5b06ad878ec11762aad123e90b7411ae0965056b73d4611ba0c9304918bd1d8ea20add2e6188f955b21c751846e93d0da3226090dda8fb94476821f8971a8b4d442e927cdd0599944743e65d351c088bc64326a3ed9105db78d479aa2f1910fc48237419261e490ba48264c2f26c55154a8735463f120c9328c0879242e9209930bc9ba5458aa30a1b048d85ccc3d66166b0bb589c83d2a308dd54a8c248d02a21f5d04b582dac2e660ab3047587cacc1220c3cc0a8c87f42e660b2b0fd59554c1b39ee51846e82b75e4a25cc31da087d742e861f89046e8324de32217490bc985ef4171a31fd05957a94618020cdd0f3a820dd0b21f251846e85ef4f9ba0b330f9985ccc11660b2b04959f95b78a31f89064982c743f120c9369c882054182a0a1505f387f9c3dae15d7068785c7c1b3e179f062f85d242f2680510622823a42c6a1dcb041585ccc1b661f6b10fe87d7300a309d50b17859158f2216770ff283075af221f4f0b4f834b46b5dd79184ea835146dfa2aad4ec871e463ed216350ee585f2c2e660ab30599877cc3e56661d0644abc441111d3918b22b164327230a230f2e8e0f347230a7b04bd8296c2eb6173b069db90433b2336cd2e3f7b647762215f6d6c8c237419262f4706298996c3d3617bd0b9982cac1719c5918696aba430b230c01066e825d41aea1e170b6f8277c2fbee51106bb7c646d81681c148487464611ba0c93059587cac2e660ab3047587a6c3c360c3d2ced8314b5d232f47474873a4613a60c92c748c7e25e5220a1b0b0d8246c2e6608b30f59821ac2ed6ca91047487d741b3a1649264872a463f120a4906ce7ca46124608e95e48823ac15d6173305598772c1b3634d6de48c23741926b891062988e44186608330ee19defc516e1f5d0bde82accb5a60d2b0f959f95b71231f890f4d8266c2e6608b30fd5825ac3cd61f5d7ff083673212371bf7680835dc176e0c5756807fc462ed61eb30bb9a3f833e231f53062ab9c035e234827040073c462e660db304f9825ac141649c6cb88c32c41b01e711840087e2410620c310f848215b76230c0104ea833743fd20819050c8583c3fee15f104a2823543f4a2a55053c70c4618020cdd0f3a825d41aea09df0befb94435a230a5b0bad85cec1a76b5119556b9043aa23084911fbb7843ca2309d50ff283075fc222aad0b9d87cec19760a5b0f2d8236c1a8e08c704d3b844416bd9111842185933c2230a935d0887d7b822351814088c8214f9b9fe1185afb38443ebdde11842485cec3e8ed7c10f14738461526)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9294694a74a52a52fd298ef7859dc8b7e0d6ece94dd2c43cce15e7316987b9b1a530857046b82b5ca96262d2ca94f14a46e220cb91898714a6410a3d59353d7e4a612ee176f22df85fbb32531dcb0be585ccc156608eb1b88ac5236253094d0f26833d5e1e1e129850ea22c450d1c12984ea85f941086b829461482755e8520db505da822d4128a1fed3ce3a22c5685208f514348593418020cdd18ae87834121a2d8f0b5e835041a4e0b27053185e6414b61e5b0f3c821ec2d761fc70f9c82df4b0da08cd0fa68f05318531fed55b87d0a63fdac8b0da14c2a4c14f6097b14eaa05c414b6175b0671b59c370530849054985c74113a0c9d0b2987fb4117eefc9069f740a618022e0d12aa829ec18460a5b062d8291c1a821ed104167bf2613aa1623047a9c6042c5a1e870f2d87e1c168e092705668e0d43d860d45672476f26180209c705e38796c11b608c70fad8c8f412d9d3c98649929ec7ab20b33065985ccc15660a1b06cd8248c2da60d2d64a47372694f63d590599882142e66a700cae4ef5243eda0ced04f6825dc11d20a2d06af823d55e92ef490424827543e8690c90491b63242e6609730fc58772c5a2a34d7192b824a418a2169504cd82e6c3ba21635045987acc2ea20a550b828572c2f1617790faa97ac4164a16190f0c85dbc2bca08717664878a42e7608bb052d8356c3c761ffb1e9182314ccb5ecc984ea82a4c19d216f12f789bdc43c76093b052d8796cea6a0b4706aea00443ea5d8c98649829cc3d36340106299982c18a258591e2a87f2b21930a1b068d8d454796e2a150b99836cc18a20b557b387bd266b5e092ed7a4c26a42ebe084904ea858b5c9e216870f438261d9f620a5b0f2d85d6c3d6a09350b9d87e1c1a769bc10f14859442f3a8b00c9a4c7e242ea20da90bc282565f761fd4986688b0537a9308e90fc4834b4145a2f4743f09763d30920c49269797ebc500e2c070b9985a5418a20a1b0b1a87744d25e170504917252619260c5306198a2db62930cb334a37452614b60abac8a4c21c4da95e149852d8796c2e7616bb7f24d302c3c51be4984ea85a64172a0a2513ba835e39c93bc496db8639263fe61f4b15ee6d926bf1e81d0eb24c5afc2c5a1f3ef324c337570920a92e324c300413aa59af05ec857c411aa0a7904c287a643bf60d4106ad87b442bb60960f124c2db411b60ac6e124c21c42d32665b50706f127e3620a4d05068583454423ae506bc82b0c2cf6b7710f2d8794415b61f870ae687ab43c41b8498521927bbb093c31106bb661262ed654770f59a7e2412360922f824c580d5541b0498f2a9ee13a0931f89064987fcc3d361f9b13ac827250f620c52efc4c5c7d8e619f898649bde2410660bd31a8887d73ef133de506496de263d321e510efa8fb83cf130c0106a0b0f042e1afb898beca0f0377130c5b04ad8296c1ab61e3b045d8aab47a45f3898616a44c36713a88906b0a9224185adaf1557887db411da7e4f4ec47762612bafaf0cec4c23a4109209d56b448d23418f208790fdc87b1c138e15c705e38296c3cb60d5b046d823ec3e0e0da70afd8219c1176177b0b5387d6c6a423d75042b946043f6e1f770bbbb06052912b5f10f14821dc2daa09d1147f75a27a2620cdd042b8c574a3021fb70fbb85ddd6be208777544f7224194e0aa7052d8796c2f8e0c275e4485af4587e0b0d061187f641405bc8984cc8827bb9130a931a90b52243ea69489043182e9c7b4a0892ea44c288d9881948984eaa7c441525a489861b823a4145a4e3d05bba07042c060bed39826a22611d20a2d4904830dd9c1216037a84a188416ee461d04ea8324c17daf62118ae8d59466ba17af68b8b0c24176a08b506a2aaec56d62698f6eb082cbc112a0c53069382c9c11de1dd3052d8796c3cc60ca705d38350c8f161fdee184f0484e38edf610597823bce06e0895495891c3cf51e2280fa84e942416ee0aed172c993659761a5098604be42535e25908fc84c2754cc62e4711ab28e50c7c46d221040f825141a8a17af059785954559a1dcb0b99823ac3d361f9b0f4e85a744eb264b0e704e07054c120b76fb04caab4dbba5908eb04cf88c691a35656910698261802084924988e5350c42348d0f638571c14b60d5b0f1d822ec555a2803256e64827b5e2aaf10fb6823b5b8120857351eb19c3b81309d55778b0444b47a1fb70bbb87ddc1a8ac1211a4687b1c138e15c7052d8796c1ab61f0706d38219c117616a71a90ad7c580120877059a832d52722e700e004c212413aab5f1043bb2fc5f7e20a1b068d85ccc1b661ff30fb9b3bc413521e29042a87ed43daae700fdf8c275419260a9304918350d1de2bdf0e5f8c275419260a930599832cc2e660ab3050d8366c12460d435ef8c570d58220c5304698f6343ea616130f2e8ca5b6be3a9f174f882ccc196609b30b9982acc1b660a1b06cd85baca29de9f1be6eb87c353e309730fb985ccc1b6608eb0f4d8346ca29de1f1840087e2513a266c70468833441b021f913e4e7bbc78222aef18546950a39de386f10fc463bc63d360d9b0b9982acc12e61fab06599938513a186f1ad6382723f5e309d50b6a8fbdbb5e31eed557866bc63eda66315578e07442c0609030b81888f411d60ceb057585bac2e6608b30559836cc12e609f30ee587eac12d61e6b0605826cd1fa1d4f18646828b536e1e4f1847a877b4656dc4f1ea108350309e30c0104ea833742d7a080304bc879e41a8a16210f2c7c3c619ba0a0d0b0685af581e236110f63703c618020cdd057a833d45841df718b438361c14b608db062d87b1c1af671c6dbb8c300414f60d7b052d8236c18b60d8706a0858341499db71f8d89c60336e308430474a19c356e379c744588275419ba0a930b1182d758162315d6eb09c49c176a08b506a28349c164e1727052d8796c1ab60ca7049382e9c128e1e2d06069f3b5222216f50f7a8b0fc2d7a09c32e578208c3ea608633653745c63f12179b1892836cc19a23224c0b8c337414f6097b052d85d6c3d8e1f270b5e8298c9625) (ReplayFast.packedGroup 6 0x9d5066e825043fd208190fb38255c161e178f04278793db2b2b559045caabc4191e9d5905db82f941086091d0f3c829ed5a22097aceacc2754181281c1381b8580c2fcac158daacc57ddeb520bb762acb14a4e37dc5599b88899546262a0694c08765661ac2a9596b4c857db52b308b955788323c2e220bb740e09c0dc2c061e6560acc7d9416ca0a1d31c66f966146e163f049fbd963dcb31fcf05e782d5c3b9ec798fb2cc28fde8b1b65984df9373570521dcef32cc27543fca8259692c87f3d55e2093f048e8210c2e2675a304538236c16763d22e92cc22e524b3a259612c78966150681d0d12cc9954ad3dc259f34c9109b04b30d61462c822e4ff8e4a7b049f8580c123a4ec8c62ceabc4ebe1f4598400823759532c7990680822043bba0ccf0522a9e643cbe9f9905728320d2b922f4706b08b8ac19260c09332b9689c18260bd3062987a6d9e22179acfccf0e641ac2d79904bb9995c19cac8a1794c75e6613aa1fe5048e8b4b34f338c99064971e67b73281d10541aee662c8aaaf0edccc591417c6eb9984eabb665873216cf7ad482ddc3fca569f0b01998c55551c39984eaa8ba43cca1de50ff282795ffd1ed9986b0b26642d9e959940e082fb4adb617b6caccc580d33320c09230eb5804d84e1e65050e97313333309d50bdb932c4509dc99984ea929ec6e22f5a90b01823ac15d6173305598772c1b3666313f279a0943bca1fe504f2831dc14eed9e1116a75a6694f63711734cc23ac15d616eb36d885ccc15660db304b98302c136675c6e54cc22e42c8aa298f94cda49c3eba7db73212baf84984da29984ea85f95d93208435e4cf04a454da1fed1ab27b2661926b3890f2fa326731325e57059587cac2e660ab30f4d82dac3c361f5d0491820cc514998998b01b2483d1330801046e826043dd215e90ef482fa42fd21767052b8795c121e170f06c787e3c149e1f0104ee82f742c8af719e08c87db50a3209f7758c8358494f67e4f2b6d836dc15da0ce559d47ac6613aa0be34a8c836dc15da1eed06728223d45d21de504f291874101e0a0f472485ccc19160d4b058d9f89c121215c51b7a8368b2a3309d50ff2b206596d2088ec28cc27541172c9190bf2bd0643dda5a3d06db72467c2320db70f769dbb4111e394d15367846613aa0be5271e70467683209f7430c8358413aa17e50b2287e249c7a0db72013836dcc94e1f65040791975d832088ec30cc27542fcaf4190b22af0641b6ed21906da830747c46348d431074866183af60935df830747c46d6091a469e7eb78330c09230e87f85d8335d7f0fae9e7a4c6324f18fa0cf04a4111db419845c82914145ac01906dba20643cca0d650bb28283c101e45bf0447b2066102259c6c40cf8ea41906288105418223c123aa019ab6da8ba380330c090672a4ea3ffd3bbe9047b85edc18ee360d053b859dc10ae09770f3382914145afbe91b88823ad15d2377afdf4eb2a53c01bbe98fc48324d57d20b1d71f46afa617ce1ed7058f8217c3e9e0a454c948efd3c7d31f89046e8324d93d217dd0b918228c1b2e0ab70be78247c13de0a450516918754bd2c8a104e4697a61002080b06059871c11660ab306588232c19663a5ce4f4e07a411ce0a450516bfc443ebae811068187c0cf98d81e98b228200411ba0a2d437482f5c1a0208810f6e87774199ef049645085f84d24e7621625061ba610021f89381b8780414920d577388b2ba78b52ed68c574c23ac15d6173305598772c1b36d9e0d174ced057ed20ccf04fb8239c1aae1f4f0be787fb5e9d21f695c747d3a6145a16457c74ae3a50382160344589c604139df8e9ec74ae3a7355217b6ec74e07042c0608dd066e8588c16ba315d2770a22c4f38e71274bb4878b4181a52452d6d6fda6148acb6906cb828b55ed31fed0b9f823a4fa8616034458948f32ed31e4704a38296c1ab60ca70b938d48496262d8f0f89826b5ff41cb698516b9ea5af5208e9040087e2534d2fa6952b487d243c020a490ff6a6aa5dad308570bf095f142be61df3045982acc10e60b731ef9695a61002fe69054087fb4162e08f547f0825cc2e6608eb1b888adec3e2e17e10b168799d9f62237b0b0683133fcd3ce690ff6bdaa3bcd30c091ad7679a63f1209a90624b55839cd3b66930278dded0381b669b318a6aa43eee17770b16b84a42c06d3c8fd34c2f9c3dae0b1f4d94669a619ca0d650bb2be4a53a528d297134859dd2f520d6ef134c275520d2160310409a9ec138e1e5b0683b81a47ab21f6d0599832cc136617330559836cca8760a1b06cd85bac14ee17770fbb9453c2c5a0877046a8578c181a503b4010641a7ef52e069df00a81a63e063711065c823ac19d66db10b99822cc3bd667470f35a5ec3ef531f6d7554b7ec3af53c7a9040065ea6123aa0a8f3d4c20054752c7a984c08359c14ae1e0f0474aaea5b5520db6d5d4c302419cad3a90bf0acea68b767e26e9d4c2bb5275317e1325378ea6d81616b8d1d4fcca50d520c090fb4a36a417ce1ed7058f8efd46522604ec6d4c7fb56b51f5a9dbb0a07036b53080154d487a058b5217e11d35716a613e61df30b9982acc11d61e9b0f0d89b43535308010fc4b86a415020c9105488fda43ba1e1a9fb54b92a50381c1a9860082754491a15e30fca823142c4a1e250b108d2031d531f434a107daa7c94220810f638296c2d0e0d5f727885d7b0d5387294554825ddb553091d4d54cd31dd553952104ea6aaa64c5e2aad16e162aa74e52cf295454b0aa410ae54b15054ac2a385538ca93318a72a43ccea0a90f73672a668a2e4a95654c82147ab2635ac654c22543c32b8a91a28a22a5c95337110b75836cc13663d5918986e2a610021f89064885a442bf1a8a98fc5bdca4109588a990428f564a2b5b0a9840087e2410620a315208682a68e1258d3104087b1c2b8e0a5b06ad878ec11764288e794c352c1696f7298b99822cc11d61e9b0b0d89b434e530c0b37278a1430e530be70f6b82c7c11d29b299dfa8772c2e6608eb1b889651be6530c350672835942eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa9043487d45110afc85063a829d42c2e1fd7565c825dc199e1fe51e638797c6e02172b0459821acc9c1fc85ee42894541ad5dc8584008324c3eba7d190b9982ccc3c561e9b06c08314d77623515145b82acc3e5617ab0af6950a41246098d0ee182033110b0c9304e9a43e3610b0801046e83024ba3a1eed73828580cfa86e89940e08585c3fae0d01044087b743cbef4b90667b23e50371e7058fc48324dac0ae5056c82820043f120c933b4282f442fa20da90fa8937e51a0ae8995e829ee141b0209d37e82c9dec1665bd058b0b87f5c3cbed5617a5cb83e4199d8d058f1f8275413de0abf0ef29a09bca0bd1050fc48324dd20a93a10b1ab64163f52513b27827a416152a08956768878fc155ef741055f7441619260d930b4985d55d13228b70559832cc3be60d9d0435822cc1ae60bd14102b03e43cbdd6058424ae0142b921dc906afa68130c0b0c23050185e145eba0a26cd02c200411bac2050af4877a417d217e90627a48163e0209dd05eebdc63840b173f76026081610021f8906d487d452e220b08f602e07043fbea005045c9109d2bb2604eea02d163c13a99405846e9f4642e6608eb68249fd63f00b980504ea6e0162e7ea8050fef660162d9e17e5685c6a017d132bff904ea85c5c19de1e370ef29816c4829a00584ea87b3c3c6efff98bf2a6dc37ff3171704008237537f288f90b9987a6d77f21fd70680822043dba1ddd4cb0bd2e5b1f20cceddfcc324c960a7b84cdfcc212413aa08dd064985754152a08955b7ca0704fa3217330b0585c2c13160c4b0fa5823ac3d362759682482de4884e0c3d0629bf5243d7a1dd374fc826d42fcaf6f905ab82d8c4d39e9f986008212419ba315d165a8b0fc2d7a1e290f06878c41a620b570fab82db43fb21f47069b8296c18460d271a0e7dbe667ba09d4db7cc212413aa1fd70f1485cec3e7608bb065d8296c3cb60d5b046d8349c2bf615c704d3b75846a4297c1049a827942fde0b7149d090c6419261ff30b0587d2c3d361f9b13acb978418a60cd10ee9836bc57aa0b630b198570d2691d8f98fc4b95e413520c49647cf83e41abd88f98fc4825cc3b96f7b105e8643e727421634f07cc23d5cef2c0f984eab06e4125e175f06069db6c3bca09e50bb785fbda3c20bcb0459821ad6f61e77984248580c2f1a20810fc687b1c138e15c7052d8796c1ab6178706a38591c11760b870f1485e752af2176f56bc836e43c32092f664091b6b5af31f890b458f6dc15661fa905b993c132af31e637b3c795e613aa0a935b3c85dbc3bca1e6306afb39e441021ec70ae38771c491a0a5b06ad85d6c14a61f950bdd8301c1a4e0da70b538201cd716411b60d4739e7116277490baf7d9e614e25282db3cc7e2574f216350ee587f2c2e661eb3455c8d00374f30a5506af87e2598f21f31495c827246802080b0b99822cc3f660973064587c2c2fa20bd1052887864157209050eec731e619269bb90b498234daf7209296cdc824bc542a08490549b06e42c06208105c18248c3d8e09c70ae38570c14b61e5b06ad8369c10ce08bb0b53abee43c5235212dce87d4b5f730cdd0f7182b8c2d7a42d14a4475ee63f1292b904e48d004101617330459827cc2de6293ccddcc7e25ab72bdb904e48d00418160a0b0b9982acc1b660d4b058d8792c2f3657a4dedcc324db372092f272ab06e42e6616030f4d985ec1245d5b9850d8586c2e6608b30b2587a6c1696171b2bd2766e618a21e190be8825cc1ae60b730b99822cc1566164b05a585a2cce09c1b9fba085d7b037309d50649afda43bca09e50bb785fbc2fc2f2b9064abaae42c6a095504ce8314c3d36173304f98352c16360da331167aae63f121fcb0f59a2ae62ee63aeaf95cc324d257216d34e5c64ae63f1209c91a0085ccc3f6609730be8a3aa414a19cb9cf348580c6e25acb9fa5c828b411d2f458fa5cc27543edab8b904bb87bb43cbec4b98bf28e53454dac128dc5cc275417cac8b90f2faa2e62e22c128e45cf5884691a4e3d585cfd8247c45d0b98b1face242d9de0b986008337410ea1e7504ba835d43c2e17d7041b8227c2dbe09df0bef823a5ae73e2390fb6a4ce411728b3940e09813c6e2217330b75836cc136622d92b8262ce7ebb26a7b06bb835858621933984ea82b3d94720c0905f28275416beea390476abbc58622c111069787d7c1a8ab5f105d7b38e46a42dc89043cb84e414b60da74a4482b8d78221ed50f2e8288c198e1e3306ad8319bc27309d5054985cec3e8ed5111556af04410aa1f530b61b63439c730849065382a9c134e0a5b0f2d8236c15761dbb065d8aab498161e290b78b7623d473095f0b88b6123947309d506bba0704bf1e17e566a082d7bc4730be37c1cbb0e41aeed2595578aaf642e22095ef61cc30250382b649381bb58042c06095f0f3282d943eba0a1d062e952b3f073ebd9045caabc412be0843752883024e06e1f65050e87dbc153a164d0f3187a1cf7460dacffecc337415260ca30551b9963dfb30c010424829042c5209970fcb8345dba021717044bb1f662c5ae128c3ecc5c5cf90a7749044b76f6613aa0d451e8a7af67a4b2abd9d5788339c3f9e0acf05e782d5c3b9eeb98f1ecc212415260915068a82c54102e1dd7044f87e7c2cbee5d9492c8233bebb33711132ab576611d695d998988ddebcbb309d5045c85f9555e20a9f0421bbb6454da17110f088316c3cee0a5b381b8301c3eca0b65050e82dbc17de1e6324b6ad78413c67d16f76ceeb6418121fed6b6c63b6613aa1e631668b7dc3adb370374b6cc7d9416ca0b6f05f78798c2bc67d16dd6cc79dc123af2d8cd6cc58b56251ead9861187f6414b609fb04c27cb6613aa1e9f047ab036599b217b528d8833742d0e0987052d85d6c3d8e1f2766b0733675042b8d948888261c1b0e744f0bad8236c3e4e0d7b6eb0825e371b30c01066e824343c1a16bd0bcc8298c1a82e7c1062d82e2414b6166d1a0c70367deb251b106c39d13c11b60d7b0f3c7bd6613aa17b506da835e41af62005793875d661802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17350fec82c350c09e81584ea8d23410f21fb90f638271c14b61e5b047d857ec3bf21e350f427ff9613aa9be52ce3950a5b5e20ce728c08259c15ceb5f106a285b9c459aa7e58ef38259413ce0b950b4c946fc3bf19be5868bb4f9419ce6a7b45f2c225c2e2e160363ec74f961172efd8c9f2c33741526a0e5065e82af419460aa30f518794c12a60d5304dbad79502caf9e4daf2c7db4ce8e173304759109d55e285e5850e824fbf3cb0c015b7287f3cb38e4427353d85afc127e08eb189887cfc2c064ec90b1685ccc3f66097327b685f441a4e1f2705288296c2eb60b4176f06db9611720be30424827541a5abf457c72bb394127e084327b68349c164e08a7052d8796c11b6173b050382cec3c529ce50f7b87d942bde1795206d67396eb462ba8f672c212555e254290f76946043e7e1ef70b579d68c7a461e3b70a4824ebf1cb63c90b0194605038216af0f7b8284412223d753ad187cfcfeb6de65062d6839610920a935212b82e592ca0915068a82c543bae1f9f05f1b8f643edae7654bb2c79958389e765fdb28233d8ecb44276aec9a9ebf6cb09d55cb2823b4a8521eed28c0879dd7e8a1e2f5af883514135eb5651eba8316c2cb60a5b0f2d8301c1a0e4aa305f78259416de087137c76d596459a0bef04b282dbc10e24f115f2491b1c180db965854f8210c1a5abf454b6c924eb92cbc1650fb699d1c2e6608eb2213aabc542cb1fed5f2c70597fcca81658f32b8093fccb0d2d4f32b8093bccbd1492605679961802084905f1ae1942c621e310498834c418520cb70bc087e042b92ca6505ab9109c19ca1765189895a6b94cb08b94232b519418ae81c10fb282d942c065429066b85b5c146e0cdd201d8c5749dc215e329b6829942dea4980ea32c30241b12098925f8950a4e8b584658f1d91b1c6505b8658424827541526b1a50b8e87c74113a09bf64d28773dfb4a0cf75522950a4a3020d3f045f822bd6be20c6f7dd288b342c3e09650b778798c10e20b950b4c85eb49a760d24fdd2c33747aea0911062d8596c3eb60a5b0f2d8236c1a8e08c705e3bf585d78216bd0f71879b3fb4b0cdd40e087d9416ca16032a1485bbc2c3e0a3f5b2c8798c54da0c5b0fad8296c11b60d47069382f1c1b5a17130b7a8dd0b934b442706728c4c51f81b1a5866e82a4dc94a0a430b218250dbd4a0bcf2ce39f223bd4bcea5057ba0704a8524d74e752fda94191a79f0fb52c300413aa163f2a14b0444195e0b3f065f835156be20a6f5652aee25854acaa58f77825943c3ec64905ec966bc2e1a2be5053c70a9613aa0b950f31821c42d320d252cdd8e403594b3d7505088244418b67f5b052d8254475a1e4a5ee12a12941172b388c252c27558ec282252ce3950a5822217b704a787b3c139eb5f106a7879159c7235216e44af895464a9b2505ca9b70c3cc6087106928301c140e1607052d8796c1ab60b7b0fd39b52c110e0afb0bd3b0603364b084905a7825942e9e15e30af89da0cd7361e2905d89faeb464b0c0104ea833743cfa1fc17c9282d3c2cb209650bdd87eec2e9e0a5b0f2d857c411aa0bfb048382c9c57c5f925860082754172a6dc30f31821c4d376c125052d8316c2e760d411556827c41311c12586938369d5f720b12df12c27558c4a0b9536e18798c10e269bb7512836247a461f9904f882ba4feb5c62585a7825942e9e34a30af1857c4d735ea2584ea82e54db861e6304389a6ec1a4a3d23060382ba414b66d4ac112c5b3c16eede85353d77096191a8c25045c9a9edc84abf68c612f53c545d2314f0bdba0705c84b16033de26909618020cdd0ff48206418320a1904ab82c3c2f1e084f6bac87db41a5a0a8f5012b809617c6c1c4d012c27543ccae5c5064787bb4b38e5429608882edc2bee0bf70f47835156be21ff7671cb8f14181e09650b078578c11aa0865048382c1c14b60d5b06d3877ed29120a2304c278f16109209d505ca821c49e22665b06038581c14b60d5b0b9d87aedfc91f5c5c9a882594181e1e63612479717338a15f70421ae314176e1f6505b298e33338b09d50672835942eca0bb73a8d8583c181e0ae91d3e787162fcaa1c5ea78ace23838b0d2d536287db43c3a5d1d0f3b835dc19ee0db70b7b87bdc12ce0c5705db82bdde8b1a6c5866e82a4df98a1f3d045e8290c16a6175304cb832dc3f1e1edf0bdfb2915858a5d1d0f769e7c3858b9ac16d228324bf98b0c0104ea833741926bf450f7487fa410320a190f878593daeb2ca450bae857dc2fcaa8c575226e316109208430b888ceb43cf1a8c584eaa07042c06ff45052a879541aaa160f0ffb8578c128a5dd4ffa2e22152809bf45f3a28243c3e3e0a5f71ec8324c2ebaea450649a07042da69404f3a2c300419bab345043a879d412ea0d750f0b820dc2e1e16df05ef85f7dae71b345842482a4d688a171d044e85a5c3e6e0d8f066f876fc177ee6452e8e87bb503820a3f0b01b29143b9e66ed5b2c8a9b418b6165b0fad8296c3cb608db053d8351c1a4e0d0705e3b7585448a0c9304e9a221560920a5506aa834fc2c3e0c6f047a8578c17b2b56106d6859e4104a4146f322c275419ee1fe50649b2915548ada45d57885d75d48b16d374c26a917c48a0a3ee522c324c884e08eb29a385ccc13a62d14f122d1fc56cb1a245840087e25630a2d15676882f442fa217330baa836a43ea24df917706d11619ba0a9368c28348c19460aa30b5187a8c3f2e09b705278777c10021f89054eb2e1503825f8f0b01824fd7ec28f8558c282f442fa20da90fd487d449bf2fd0506c063e16192609d3444293bb4a68e1e5506aa836b4884e0d1f6a02879bc168e1fcf160c8cdd3970b1f8904ea8324c3dee1fe57fec9d68c2ebae98504e982b4d110a88f9052a879543f521733068f93c142c964aa30af8835cc2e8a090704598ee4c14b615ef0f1d88fc3d30b1f8958c282f443f521f517e426c6164a2a0d72e8c2ec215dd0a17970f5b8d8342dee7d431e63b7a162c067e4f18967ba161926e899289d820043f1209d5046e82f442fa2) (ReplayFast.packedGroup 6 0x3543046b9b70c15adef75f5ba82acc1616168b069587cac15d60db904dc8ee042e320a1b1bc585ccc2eb20a7305687add63ce61e1b06cd82b44124617c33f8574dd613aa0d5705f2a871346eb09d50604af5d5c38a0d56debaf2ba4af89dd758fc482755362a9695413a8799544ead9754c18857dc884e0aeb055987f9418164ca705db765d613aae0b948ba87db4d84e17e50ff2879dd37aaee58c8bac27542fca09d50ff28779413ca8e750fc487bdc3f9e461d1bab9693b1ceb9675057ba0705e6c25f08cb3ac7e258eca0b570bdb99bb42e9e0b4f0467a07048c3af3617c028580c13921ecf04e7bdd051d52094ed13ae60c537aa0ce6c13ac30041092c1b50620829043d22099106c8828a42c5209970fcb834b5f0ea1f6d050ebbad41a2df875e3dab5ed419ce90750b01b740418f251810573ba0556be216e6c83ac33759f6a0d172a1485c5ca302089705738c5756be2ea890b7373ed63f12171104b391874f939d7b5ace39109cd4f69a15068b71ed7376a0ce72ce39a9ed17ca0d16cddac22e413aac5b50b01b74042f06348d28c087b1c138e15c7057385c5c112e0a5b0f2d8356d6be20da7043385a9c2dce948957dc8d4843cba0a23194b716d613aa0cdd50da8345ca852518105738c574769a0d456decad7c42d7a09790fec85b9b436b0c8d77ec706d72d6a1f6d6bacb82e5c7b2a165775ad671d55e1aeb585498254c136effd90f7bad9250bc996b5866e82a4da66a0cbd055e8328c154616a304a98354c136e0d2d739a87f3d596af8e531e48580d03821ef70b5f8f5d42de2095d0b2d8b5941ad9acb5f05a8580c108681c128c0824fc3dee16af0f9f85afd9e6abb890f1d824ed6be2db15052d8796c3cde09290f6d82b6d6f12e788f05ac5c4c3e4e08a70bad8236c130e0b3b679a824fdae6a1f3ee79aeabc43dda1ef73ad18f48bae6b08f56b2482533ce6b1f892ce39109cd4f6093f057587cfc2c064ec90b5f82acd5f620c0b265387bdba66b1f89042482a4dd7aa0915068a82c542e2a1dd705878227c3f3ed155060082754119e0d2d72ecbc8d43dda54290f3b87a7ca302099f0f17835156be209af6b1a8f5d59c6a17831a4687b1c138e0a5b0f2d8336c13b6b78906a0baf0413e2fb88e71acb8344daa0a7b756c89553ac6b0cdd062d8596c3eb60a5b0f2d8236c2f8e15fb05e38d235791216bd0fecae0c3e46b0a9f0421af0d454da0c5b052d85a1c3d3e774904cf6f0d63f12a8350f3b9187413921ff3060585ccc15660973065982f442fa208016a60946c410a2b07106c082344135da8358f4fb20d613aa099f28d8858b42d0e1e8704c38361c14b61e5b0bad8236c3d8e1fbb0f93835ed1db287d504bc836d4176ae3e10f898224c14c684f0c3eac275419ba744f0bda8cc7b37abd1550fc47af563f1208490549834b509aa171d0f8e82274193a1f370bc785b7c137e0bc94f6a9671c884e0a3f047582bac62620d3f045f85ccc156608af047a858b5934a0973060585f4413921791340a85b3419ee17870fc38211c14b61e5b06ad8316c3d8e1e870b6d8f8bb3dab1dcf069fbab54a8520a3f5522b04a411ea2a6d05888316c14b60c3b06a382eb41b5a1e630f387ab5613aa81c128c0833dc115e08bf5522835156be2fba50637bd3545c1a167b0f2d82b6c168eb7897eb0baf05a051f4d58bc18d2343d8e0a5b066dade25d782dbc8c26ac300419bac95504a087fa410320a1904ab8213daeb2d5550afb82a3d3eaa81c10f768580c191e6f6d3ba487a3b3eab1f8904ea82edddaaa0c8f2a14946043d1e0bf75af8b6c543fee0929671c8d48473d609730b998350c11522c2544caab044181e0da70438b8f14ccb60a5b0b788257413a216d53a9a7b55613aa08430b88ae3143cf20ce951c8755563f12442705758c4c4151e0ab305fb8302d338a09c9380ab79a4176dc9558fc4b82e417c6be5568aad109c11d60aeb0b9982acc12e60c0b151d6f95618020849512a858c43c6209310698832dc2f021f810ae485f2416ae8465552a8302413120d892728950a497e1aa55862ba07042c0654294458828dd400a7749069b68957d8aa0c0940e096874a852f80526baa3093d8ab979550e285edd68aa94550f676d157044a314f7a7465156a852518104e78253d6be20d4f671c8d485b62a0929582abc1542e665d18f82ac2cccb58db0558fc482754152609730b998350c584a08a90ee9ab045132a1f5306d382d3c18aa0863052d9b70d229197958fc48275419ba0a9305218590c12860bcf057b927bdf00a5429059f94604197e0caf06a2ad7c5854a0a6f0f779f274180209d5049483255132a0bd10be885d442f223aa51ebaa66541a82c3c11cd285f642e1a0cb51b70666576f121e990b6d8b6845e1189958fc4825cc1ae617730fb985ccc11661eb306d98592c16961fcb068d8248c1652099d2f85aff8412ca1745398f65a56100208dd043a831d414ea16170feb87c3c3e3e0cdf0f6f8777c1a0208810f6e877755972f459066787db54a2abf15664a8797c17c6e8956c4a825db992b0a831b8082cac3e5617330559829cc16e61e1b05e88248c85da0ad0ec4ac3234455acb68f44ac7e2418120ce50f768797d0372d8f904548d0042e661fb304b99dc742fa1bf1584ea87995f62a1fe50ef2825dc2ede1eed0f2fa06e5b1f20895054a832546b7a3400fd8ac27b451020976ed8adf2743f119b158fc4826a41892e915043a8585c3fae1f0f0f8f8337c3dbe1ddf565cbd164199e1f6d528aa059417c6bf450672835942eca09770bf79b70c2edda51584ea833b411da0aed0f2f825dc3fcaa018f48ac3004109293e50620829043d22099106c8828a42c5209970fcb82f8d3c2a97656b0a678563eda67470b99823ac884eaaf1050e8345bac2b0d2d5fa2bff95642a0d17790a8339c884e6a7b4d0ac225c626217170b01bdd0415cdf2158421a1f63642b09d5066e9671ca8520ce728c085c5c112e0ae75af8835142dcee81518aeb7224194e0a5b0be38349c1b4ebc893570abee42d7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84960e6a3d342c52089706069db6c2e2dd9ad86008237419bac1cd0ff4820642f1e1e4f3ec7879e43caa29d57e5682d8d4f6209a4df56c2754102e1dd705878227c2cbe08cf054f85f9410861f8904ea859148c3aa5f571ec83584141231590fb687ccc196608b305598782c181609c95e5682514135e0d557e56c33449ff1bcade0e6946c5a982b0716fb8826bc16de0d55044a9b23ba95bfc2d0f76b90b43e3eb0ace256f073410ea16170feb87c3c3e3e0cdf0eefb22b7e9729d2cc456f02b42c8ad758d856c5915c7b1d0ade0e685915f91af90cd056c359dd131c0ade3968224414ce0a17064b82e5c122e164560e6b5cb411ce8e2d609475cb61172c1cd05f1a38b58731c72d8fc4ad4b411720a45705ca74b5ba5a0d49042b83395ce2209f30ef985ccc1566166b047582dac3c363711370e774b617c6ebd8ce96f07342c2e0bd70feb8337c3bbef458da96f0735b25a08750b0b82f5c3fae0cdf0eefb2a64199dd92d8b22b82e5845ab12d0673a60c51c5aefd8d896c2755839aa22d7f1687f44166e16b77ffc7f8b613aa17e50421bd8b43e6e0bbf5b2ca38b61ac2f90cfb16c33741526c1cd6516a8a64194616a3575a93db4164e1e5b054e82d1c9dda0dace516c30041092c1cd0b18878c41a6209b75446688b61aaeee58e116c345c186ebe58fe16c3235785b3b417de6a10b5c85af3cd0bdb8333c13ee0d57047387d3d6c91e42d8f748343c3e1ebb98c216c2915105a1ee905b38595c1a1e1f0f7ad482edb105bc1cd5fe6821d4182e161705eb87f5c163e0cdf0eefa9e637f9b0801046eb0735c4b215e90ef482fa42fd20d670bb38295c3cae1e0f0b87a1f361b1ee5f4fde6c7bb43cce085704bb82edde79a17b70522b2063e79b08b97ae6a8f343dda09675ce668f3611bac1cd52e6821d4107a0c170b0b82f5c3fae0cdf0eefab2e3eb9b0be70aeb85c7c1b3e16456398697361002f9cd0640aee63f39be8995dcc6e73613aac1cd0f768799c3dee0d7706db825dc2cee0c57067b85f942c8ab388e0e6c337415261f3d045e8590c12860b530ba987a5c132e08b7065b87e3c2f3e1edf0f5f85efc145a16450474b8b34191aaaccf566f0d85b5e1aacddc86835843fc20811057b82f3c5102a2ccf166f99242c7da2cd8600827542c7edaf15578823b4f9baaef1057b87db416660cb31042aee242e660ab30657832fc3b960a1b06058366c1a8ab5f10491b0a9414decaa5116b6c337f09a8f4d0fe882cddfe9aca8d0ff0b4133fe9b09d5045c85f8410220857061b87f9545d18f4d84eab1134117217e104088f56416661f330659826cc2e6608b30559836cc12e61dcb050d859cc1b3616eb4ea6828dc18ae66310ff292e045f6a70a10f1b675371a9a1dbf0f1f8d8355ed18d4d842482a4c6e2209230ae18350d7c9a171d0f8e82274193a0a3f067b998c41a7e08bf0b16830343b9aea11052382bd414b6dbc90b438820535b1be4dd7268327c77ea1e6551746b93613aa663128a788e45389aa2e90f3285ad43e6a09e50ff287edc14ee0d2d1a6b8a9cc16861e551dab9a4bc2c3217910602823ec19f60a5b0f2d87b1c3d0e20817ed86713613aa0b770fef82cbc3fca0d2d10a785d941aca08ef4af08207b889bca8d0ff0afe33f09b0c01066e879d412ea0d750beb820dc2e3e16df05efb5ce3a09b1f895fc687f4411920b37055bb4dd410adbf8d842482754f9ba0b330659826cc2e660ab306d98772c14360c0b06cd85badc71a0c290aeb87adc16ae223d40e885f94a29e23910fb68b695271b74cf17da78e36109209d50549bea34447a81d1049187db411da918d0b8e87c74113a0d9f33768773c19ee514f11c8831bc115e22d7069f822fc459af4d50b0f82594a2e216ef0bda98f7b231b09d5534687d3c2f6e514f11c887f941a9e094f116b87b3c139ec625671cba89410b235210fccbe4934d1b09d5639885f95b811fa8d8edf9f50c2f9e16f71b068580d0c41ca8df146bf2343d6e0bdf0f1fb04a42f9de28d8fe885f5c186ec12906ab7f23618020cdd5a46879d412ea0d75041b85c7c2dbed738da46c3004109209d54786858c43c620d310614828dc16ae61ed0bf2aa23613aa0cdd050e8c5749dc2446d0b5e8b0fdbe1a1e0d069982db4d60a6ae0ef86c33742d7a2c3f0f06b892469598f0ddb868367d63e9b70d84eab1c342fcac129051fa87138e1b1f8904ea8237419261dcf0b67a8ba43cca1de56a0287f94169e17b7230e8c56416c216e140e082ccc3e660cb3170085ccc11660ab30f2a8772c3c16085b06cd858d553c20a95043491013f21b3b415c86c20043f12dc0d064082a0411220ac9053382d9c2fce0a17064b87a5c1b2e0b970b0082c051fc2097306b982dcc3ee61733045982acc1b661e2b04758342c1456168b0f958346de41a091704eaac8343fdac4b904737c836447a2440d906cfda46e223b8115bd8245c3cca0ce50bb2835953a51dc0d84ea82374192693f50bee87f741a460b230b918228c10a61797055b87adc2c9e0a5f05ef876fc2f7e16dd0aee87a4c1b267d430b01b9fd411720a830641878fddfea1fe5048e95b6d7ed1eff58b7b9187419ca571d0fb682bb48f3a09a9536279fd62f9e09d50bf2bafd42dee9bf55e4c878fb37eb1eed2e747afd61812d3f5064683074fc9e590935ee74fd751721e3ec9fac200411baa5f504c087ba42bd21de905f485fa42ece0a570f2b8783c121e170f06c787e3dcbeb0a4f4902697d75dea08150ff387b5c2bae0d0f058f85c7c1b3e179f062fb47d563ebdf890fa7747d6b38e4427064f823ac2e661dcb1dfa8799419ca0d650bb2bf4a35deb08010fc4b75d43d021fd10b338595c13ae17d7059b822dc2d6e1e010b80829241a92a375042bb4dd4117209d50ff2a0bd43eda091d712c830db05ebd895061b91f2521ea2b7b05e882375d6ea0ab3058585a2c2e960d2b0f9582bac1b7209b9647aac2a41a326dc3061e8236415adc8f5ffba8ee0415a20a1b0b99829cb21eb841106b28aab415ae768313177fdd7deea) (ReplayFast.packedGroup 6 0x8910f48836442c5216670bb387f9c2c2e0a970bcb87e5c2c8a08e90516be4341ac2f23d068baf0b451029fdcf91ec3235407a096704eab07343fcaefd9045c899547ab29e5d0599832cc136620850b8b8225c2eca17330559836cc15cee03d04f38286c1b3616eb104082e54a29e1ec706a185b9c14b61e45047d87fe3c07bc1cd63ec680f6181217e160568339c3eda09ed53d667f77e43adb1cf7eef9f74142e170f0b8f82b7c17be16450516b82e3cfbb08dd0649b073527ba17dd0fee8348c3f260d970b22823a4145af90d06b082f8d619993ddcb6e85914145a08e96f2eb1774100208dd60e6826042bd21de905f485fa41ace0a570f2b8783c131e87cce2eefe4341ac289dd05f18305c17ae0b1f046fbc9b412ed89dd85f1b3b7523ba3b416f6e64777839a0b970f338245df21ac1290bf08239bbdbbeedd062fa6073ddbbe99d0b5bb65739dbb1fd105338575c2e6ef26d062b65b7735ba0a670f2b87f5c2e6e09b70b22823a5dcb99add84ea8337415260be30ff2a2d7419460aa304a982e5c2d6e0a4f062f8777c2b7e0b3d0b228275411d20a2d7c86bff641ac21f6d3ad1a7d74117208111eac89955c83aca5d0599832cc13660d650bb285ccc15660db3068f8e84414360d9b0b759453c3cde08d5163a67d7618021fcf6d8e8210c9eda0d270f938229c14b6175b046d8316c2e76087b04bd82cec171242dd0bc4827c589e18b5d8b22b8d74131e08e90516ae073c6bb995d41ae8ed059ab9835dc8ae823a4145af90d0408835850e3a1e5ee6aec28b43f12d95d0564823a5f21a0d61438ebc874122e08e77f2eaabc3b2bb08e958ae665761a3a0c97066f8591411d20a2d58aee97d41ac2981cc8aef0734182e0bd7058f8237d7cb9fe5d8fb6ba0737cbbacb9066777976185afc2ccf2ee397594b9ee5d8516a97d41ac2f81cc72ec300410921e9104c8828b54bea26551eac82ccc2e660a1b04918570c1a860a9d329d7297613aa0cdd0549b073417c60a2d74ceb82e54bea091d06b0a3d344caa3d590bb0a496419460aa30b51826dc3c7a16bf0f9fb592559520b330f99832cc2d6609b3053f85abc2e6608b3055987acc1b6616cb0ee58286c12560c0b04558366c2d5616eb049183534a29e0d430f378791540221f890649824b43fea0c0d0b3f821fc16fe1e9d04e4b37243f521635153982cb42e5a1f1506ca8314c3cfe0cc505e9825fc3ffe17ff05ff877fc2bfe09ff0f7f85bfc15fe0cff047f87dfc2efe0c7f06bf87efc15ea174d376d7a677839a0a2d705ca97d5e4da0d610f7ba3d33233b0c01066e87ba43fd20819050c82d9c3ece165704ab8343c3e1e178f0f27b8a742beeaa9d4d4eb073543c216030f4782a3c143a6826cd4ec323c1506a1e0d54ec7994145a09d56bac87f94176e09ed413678a761172889d4c1882754145af90d6bac835843edae49d06dab5274176e09ed7836752761086a3910f3c7927614f20a7b04bd8296c2eb6173b069daa275e4dac89cd44ec27b5913bb51105db62276191e0c2d7566aabc5785a1f6d0476a60c5dde20bf77c86abbc4f9ba0d610599832cc2e660ab35af88772c14360c0b06cdbd714bc49871de0e6832358252a2e8ed8efb075543a8b1d068b824fd6b598b1d86008212413aac1cd0616bce257732fbcd0fb6823b5623a1e9106c887e5c19cef90d57789f37582220b33065982b9c2e660ab306a2ad7c43b960a1b06058366c2dce09231166a9f9445adb11df08e82efd0fda1dcef08ec33741526981d065182a8c3f9e75a357788f48d77121f3f6088878ec127616af0b5f8296c3cb6b5f10f6d82b6c2d761e6f5bc49302dcf11aa1d854fb5074185aeaccf90ec2915443a0917061682045f219a21de60e8599c13ae16b7061b830b5e712981cf60ec257c185ae0b8e60eed07586c20a9f720e6d077c83ad41d854f830b573d9e41d8516b20641a2e093f7c0ec2f8d3039b81d86b38783dd131981de0e6bbfb3d03b084960e6822e55fda1fd104148299c3cae15d70feb85cdc17c60a2d7936a97b43f0aefedd866a97d35fdb87ed040a85f9c13ae090f0f8f82e7c17c60a2d7936ae7b30fdbc1cd05f1b04a5fbda348d05168ed05839a16457c86bd735415af5ed60e68325c122eb0b97e167f7b7839a16450516be4347682f5cd5056ad7b5ebdbc4ad58666d7b7839a0c97048baaaa5f859a5ed8424b07341852938d05ab6e7b6109209d50549824541a2a1715040b8775c113e165f0f3b87f95615a1f6d4fb68580c2c8a886d060082755839a1e9f41768210c691a0a9f0f638271c178e08ed052d8796c11b60cdb0afd87d6d50420db56088878bc133eb7895af883504135e1ed1390e60bb6119e4a7b040882755839a0a9f10408f5643d8e09c70599832cc13662085052d8796c2e660ab306d9878bc11f615fb04b98286c1b3616eb04919453c1a8615c304d7879143ff20b850bc885d443ba19f6d8f4faadb4153e164571ec823b55de2886d60e6a97d5822208110f178267c119eb5f116d2b38d4135dab6dd9b68233c2e22c1cd641a6cdb63f1209d560e6822e4148a886d60b6831254bea099f1eac8995535b20b330f99832cc136620850f4385ccc11660ab306d9878bc3cb60973050d859cc1b3616eb067d9453c1a8609af3497879142f221ff8e0b6c2755839aa5f504cf8f5644caa9ad90599832cc410acdc90b4385ccc15661e2f0ba88296c3f660973050d8302c13f6092325df8570c6c5209aef936c3025e0da08b905228339504da1f1f5e36609b7f85a8c6d5e36e07046e2216eb06d9826cc45b2a5f4c636c200411bac1cd043a8585c3fae1f0f066f8777c1a0208810f6e8797d3a5a0aed40dca21b61ac2a5f4f836f0735a95a9fad043a8585c3fae1f0f0f8f8337c3bbec8ad066767eb77d5a88ad0fb6a9eb42bee1fcf0673b42b41ac2164552fa69eb63f1209d50bf2859148c3aa5f540e08358414120d0918ac82d842c061f330659822cc15661e0b0f858232c181609c96cd6b82e5ab5a0d17049f828dd6b5b0a3f685c756b7d582)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd13d0474828b5f21a0d61519e8233db27ad13d040a85f9c13ae090f058787c7c173e0a5f5cf668cf610920a9360e6b44f4102a0915068a82c542fce081704eb8775c121e0b0f0f8f8227c173e0a5f0b2fba0743edae5d8ec9ef44f4102a17e704eb8243c3e3e0b9f052faf1b3a27b813d05c78593c2c8a08e948ce604f61802084977ee821041482) (ReplayFast.packedGroup 0 0x1645739e823a413aad13d479e85f94119d8f3d84eab44f43fca1e770516b64f3ce7b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scStep1C 10 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 76, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h76, h78, h86, h93, h97, h106, h109, h113, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124

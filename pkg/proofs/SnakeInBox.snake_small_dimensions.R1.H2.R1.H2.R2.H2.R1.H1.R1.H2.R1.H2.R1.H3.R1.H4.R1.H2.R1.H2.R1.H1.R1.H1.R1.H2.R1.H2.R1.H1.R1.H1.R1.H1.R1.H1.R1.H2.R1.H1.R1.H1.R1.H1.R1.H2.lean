import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401)))) (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 21442960056323)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (leaf 64325524299813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424767508503)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681079912863791333380) (leaf 125907840311429))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566956385805480247430)) (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301325)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858316945)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637)))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 136903762043033) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915945) (leaf 136904835899561))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913457) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511223) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424169) (leaf 4456937))) (.fork (.fork (leaf 4506089) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (.fork (leaf 13825064979) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ce98f3e8360469d30b3b1274c2e2c1b1538e985838365c7b9130e9840082af41b021f0b06c58222c1716084b04d582cec2fc21e7d066c82be24ad30d0905848d80252d30801055e87bac13d60deb044582a2c3d1609ab071d82d2c16d625e10622829143e620e210fd1833e47f5317c30f3e4bea63f920dc905e482e241212166899d4cf3241b5523a98bc4859a27b530a3b0f3e4b6a6111617ba9ad4c7c74739125a98bb682fb273530dd106b84a6a63cc208e106c0486a645521f7904d582eac11161e8b051d821ec47c122a984008fca447c20a3b059d8222c171609ab06c588ca27e5308010bdd821ec11161e8b0f8582eac46530d810460833e25a53088b05ed4d4a61116098b051d831ec47c131299aa88386a4253178906e44f8a614720c391b14c7bf42cf20d409d14c2c6c2dc6098b063d488a6180e0d07050382c1c3e2e0d971414cf7241a65302999488372240533dc905994ff263ebe1e6d1f644df2612c20ce106c04ef267b92097495e4c31ec3d6a098b058d4f7263e66170b12e44d726519209da92e4c2c2c3ce539c9858982c945b1217d290e4c2a2c16f53ec98b4e8fa225d930dd906824db267a223a4916648222c3e4622c98bdd85b8a79930a8b0b354b326157a30c90f3e835ac51930a8b071d4c326157a3d1112f0879f410020a3b071d8222c1516169b06a5835ac47e13549860085af43fb2083918a4c350442931efd04438321c102d3649850382f9a4c931f5506c24e92610020abd0f85828ec1b023b890f3e87c8c2dc63e31043d8340c3d16099b062682c8412993b8985dc8f44257130a5d0b514ce263d16099a91c4c79f47b13088b051d4b62616f60a8b0575496263e16088b04254a6261a0a0b05055187d427d130abd1c0482b0c3d860bc30f3e828ec1c76088b0545829ac1a960d6b04f58bc241bf23f0997f08ebc25e1308b91984828845bc21f3112504cc2675e23df105fc85d641bde08010b5e85d144bc20c45052287cc416c617210582825bc107217d90f7e8227c14f22c7105cf4e0262d7a2f511d18825bc3e8a3b711d7882fe42df20b4319f8cf7c45a0123f19f68831127be30c010fe482f9c3fce0817050382c1c190e16870fc38351c110e3f709d78c30043f920dc70be387f1c140e0b070f838301c3c8e098705238fdc61a820dc905e487f0441a13b71860082af42d7a17591f1887c8c15460cdf1198886c4117228710f7e838e41a82394106b685b7c68e21e7d1e88837ba58e30ce50bd24d1c61c760a8b06b58d78250e30801055e85a0c3cfa0def051d838ec11160a8b0b25829ac1a960d6b0682831144bc21f51050087cc243630801055e85af441621efd0b41879f41476088b0b25829ac1a0a1f51050085d042e3a2ce09058c30042d7a0e390441835041bf20c071998c281c1b8d2331860082f9c102e0a07064387e1c110e0bc90610835027c630b050b71859ac4c630a8b0fdd4e8c6180216bd179089b4443a21fd9041c85f641a821efd044f8301c140e1f8706e482f243e1209f11fa8822e414f20b9f067285e9454421eeb0445833aa43a323810b5e4fb463e6208a10710879324da30c010fe482f9c3fce0817050382c1c190e16870fc38351c110e31209068c24244c413f518511837e25ea30a2117f08cd4477c22ba112a84cd46130e0b070623821241b913551844587baa4aa30abd04b8831c43f2229111a4885be42eb22f9104b7834142cd60a8b0fdd85b8c15c634410f918337c3cfa0d6d0bd185b7a5f23080106e885f6419be089f114885eec3f760c7b044582a2c13161f0b0575820ec1b02171d052e82824197a0ab515104ca46140e1f869148c2af42dc6266105714d24618020abd0b5e822e42f42167906e4837bc3f0e0a0705f387bf413fa1e7d1e88c7e8c5a230ae3052285eec1116096a9488c20041476093b059d8222c3d160b8b052d85eec10b60d8b0571836047fc216df05a6835b419be0bf514504ff8614c60dee97f0c371c6b020a070f234ef862e8a0dee95f0c372467c30d890b3448f864d420abc9ef0c5e8c3cf92de1845c8d7861bde25e18ba28298c148929e186fc830842f420d409f70c5a6c157617bb04a68c6841bea17f50b5187d8a79c316790f7e4b38610020a3b059d8222c17160a6b0b4d82aec2f760d8b04a685b8c1b020bc105fa820343d823561868285a8a4ac30801055e825343c9a22610fc183604101a1e7c9330c37bc2e461fa30f3e4c9861ada35009130c2af43e160d8b044582e2c2d3617bb059d8793415c616e30fc18300c3cf93ba198d082b8a574316b114d0837bc2dbe096b05318222c734317bb05714a6863fa222a098d0c2af4129a1e4d0bfa8da863f061e7c9350c2b8c2dc617a30b91879f2454316b106f785b7c14c61e449250c37bc2e8a0c449450c2974179930a1855e85b0c1b861e7c9790c30043f920dc70be387f1c140e0b070f838301c3c8e098705238d60462430dc905e48350412120ad11310c59a41c320c709510c5d642fb20925044f4f0862f92173304ce836743e7938218b8e87932504317c90b9982ecc2f6609a897e0c5f2410fe1f5f04d44ef0618021fc90b5e828f41b921f8706238291c2c8e0a07058387c1c190e0c0706738379c17ce09870fe385a5c1a820bf906fc820841c720d71063887bf43e8608c3068e834cc1a3217ad0585830f246831fc906b8825c413a20ab10b344e506180e0d07050382c1c2d0e1f8706a38372417921fc906b8825c415d20e190b344d1062cda0aa30b714e1063cda08230b264c106180216bd1e408281c180e1e4705f3835046b02238185fc8f6061c460a230f7e4d60618021fc90be387f1c160e1f0704c38291c1b920bc906d08362418e20ae90b344f20618021f8706e38372417f216f9051185e841a822f018b5e8301c110e0a0706438371c102e0bf91680c388c3df93501860087f2412e20d710b5887ac47c0316d104e88d8061a821669068382c1c1a8d32018f45838aa440317c904b782bbc13513401840085f243e160c2b06c085cfc1351) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0fbd831ec756a2d6506714ead614c60d1e955aced542f46086305b18e4d4686a0a5d1c5ac5ccc3e7a1edd0b9687f3414b6165b0f2d8222c1516098b061587dec11760bfb1b1287eca726b0abd0b9982f0c3cfa0a3b049d8222c3d160a5b067d87ecc12ba0cbd0fc689b52686b17c90b99897541476093b044587a2c14b61f3b0f7d833ec3f66095d0f9e832f44b4a1769196249756157a1e7d0bfe82ff455aa3ed584458296c14ba26d58f9e85cb41b992ad58be485ccc18561f7b0fd9825743e7a1edd0b96826a41b9a17690f2d833cc4eab098b05fd4ed562f920abd0b998d254494a2d250bb482d443ed216dd1c2a87ecc11460ce30bdd87eec11160a8b051d827ec19e60bfd0f3e87b0c472938558fbd823ec19f6088b054587a2c2f760d5b049d8338c2d9a222491cac2af411460ce30bdd87eec10f6088b054587a2c3f56096b051d827ec197617f91850833cc17fa37e506114d2562f920abd0b998ef94111617bb0671837f4154608a3190a87ecc2dba1f3d06ae83334135a0d5b05ad82a2c13160a2b071d8201c13521e7d05ea8a85613060c0a990ac2af411f60cfb057d82a2c3d16098b06b5824ec18d61e7d0bfc8df9617061645068f4ef962f921733061587cac1936095b051d87dec5aca0ce30fdd82a2c2e56165b127287ecc12ba1f3d065e820b43dba09a90f2a8e46249cb08010be482af42dba08bd0f9e836b42f1a0d5d06c1826a417aa2365850c82a8419192d65855e85ccc1bfa08a30f3e87ecc1b0616dd06d64b9962f36095b051d8353444492a65840082af43d860bc30f3e828ec1676088b05c585d2c1b1617b10fd885d044f4b166106c04ee9618561f7b04d487ecc3dba095d0f9e4d69615160d5a92d2c5f24157a17330f6e85cb413520e2b069587a2c1716093b0b7d879f43f6617fd04ae83732494b17c90b998b4942dba1edd04d4830ac1a56088b05c585eec2df6232586718f49611461fb29692c7cf4139a0acd0671826b4708a17ba9092c595416093e2585ea8302a5c4b165d0f9e4d8962f9209a9112287954658a0cbc9112ced1415793c2586c1879f2584b1e5d04d44d096100217c9055e85ccc3e160c2b0bcd8256c3ef60d8106a68c514164216ad0fdd87ab42dba1edd054585e8c448a1fb304d4827ec3cfa1e551d62c2c8c558b171306794cb16157a0b63067985b4c17fa0c229262c20042f920c3105188a9e2418b17330431832b43f660b5d0f9e4ed163d5a0ce306c1837f43cf93d458ba582b2c11160b8b0fbd829ec628b0abd0b9982b8c2dc617a304318a412748b17c9065e82da4159122458be485ccc18561f7b1d1c826a2708b088b04ad4a11647520dc89822caf841a81204592028fe163e16168b06c58222c3d160b8b0bdd833ec16762ad896c2c20043e161f7b06c08ab641c42210490c2c797445093e85844e8e2125d0b088b04c5820ec750b089d15dc8f214197922858b2e8c812790b165d1642cc81411793485844e8dfe2490b0bf106744e2162f92173315dc832f4117a165d0f6e85b74760b09a90fd9834ac171616fa9e82ca6a410012d059900824ea6a0b174106c0494163f460c631482c79f416461fb29082c5ec414f60b8b05654d8161a5616dd05c585bec3f6532058be485ccc18561f7b1a02cb6e4135124058400829842ec20d809802ccf841a812005840082d8418c20d809bfcc5f242e661f0b0b458222c3d160bdb0715833ec57720cbd045e8c7e67b7209a890fcc5a6413321668977cc7fcc3d6936f98b2e89be62fe61fb29d7cc7c7419792af984d48cbe617e20ac8917cc241c108d3cf984008227415920cc90bf8822241b0130f984938241c178d3f7985ed8222c14763c991e3c4ede62f8e0df895bcc2f6c1076237984458262c14761f7b063d8ab6272f30d0905e44a5e613e20bc898bcc33242fd208bc9f3cc300417f20df9061c831e41a812a7984d4821441b0122798f2e833a278f30abd0fed820ec3d16098b05d5831ec19f20af90b7182b8c10863bb98501879f25773089d19dcc7974197923b98628836027b73165d16dcc27743f6535b985658cae24b7308010be4828ec12760b3b044587a2c1716174b07158362c65731fb10438831442ca238989a5cc2004157a1f0b051d87dec55b2087b0f4582eac15f20cf9046c833641b020db90f3e4b4e617b6083b04458262c14761f7b063d8f26455b12e39844e832f26c731e6d053f498e62fba0b189d1cc2d743f652a398fe487a641b3216689e1cc26143f6a16849a1cc7f6417f124398b7182b8c3e460ca317ec480e61116174b04384bf66157a17330fd18318c57b31e7d19ecc7ecc12761e8b067d4b7662f921f19044c826a273b30c2b0715834ac11161e8b05c585eec127616fb156cc2af42e6616e3057187c8c194624d98f3e82e8c3f6528d98f3e85e8c1bb920d984008956411161f0b1f2c836043e460d610b7182be410f61e8b05d54956610022859055e4a566111609ab057c4856613c208709f2cc2004157a1f0b051d836043cfa0d6106dc85c3419f217ab05c582e6c7041285984d585eec15f21f790b7182b8c1ac208430f918f3a2673316a11c2048e663f2a1f590f5a8d6661c360d1b044587a2c14760bab1e4c87de25d332719043d4da662e8a0d1e934ccf26475333d89070d4aa663e7a32998f6e826a245330cd10bd84f266157a09c31fd44d2663cf209f8924cc2a2c2cb5389984d4820c41b0130999694828ea41331f53048e4fc6617b63529041d4dc6616aa1ee8938cc7a2c2ef53b199e64822125633098b041d4cc663d161fda918cc7de41a420af8968cc7d543d0935198f6282fe24a33083b045e4e46615da0ce8948cc34242cd13119865c8a5a42f493e198f858362c11160b8b0bdd82cec47c132198fe485af41a0e088705838321c1a8e08170b3487bf42dd20b030f81834b24fd30c011f0087f2257d31f0b06c04cfa62d723d1091f4c7ccc7b920b33069982a4c73d30d530f394a7a61b921f870b238281c190e1e970b4b8a0a275d30801055e826e43d72) (ReplayFast.packedGroup 6 0x17451f31c298c2c8a1ead0b2185a8419192a638f6e8968c7746088b055d85eec47063863855e8be8c2d460dfd1fd1c9e8c15c52fa393d18338a6f47083905fc49e8e2e8a081e9dd1c5ccc2f36095b0fbd835343f66086304d64968e43460a3b044582f6c5c4921a3840082af42cba1f3d05ed85f6c6a86088b054585e8c3e560c9b0bcd8256c13f61e7d06a682c8c2e2633430b5649c8e15420a189d91c329c154e0a0704838269c132e3bc89a91c8e0c6a852523911282b8a724717bb14818222c448921238b5a8b76418560a2b0715824ac1a56088b054587a2c13160b8b0bdd8356c12760c5b0b7d83534628a2383111249f0e2e660b1d1da1822d42d6a2dd90615828ac1c56092b06958222c15161e8b04c582e2c3e7617bb0f7d8356c12760c5b0b7d83534628a222518508f26410c617a3061187ecc2cba22829da1cd90c47063d4299a1c33cc1c6a23649ea1cd50c5a87165d065e4d50e17b6083b04458262c18f6081f0ba28b99415c536438b9988e0c50860bdb044585e6c12b61f7b06a6826b4708716dd0fd94a10e2e660cbd045e85b743dba1fb30b7d82e2c1a561e5d17e048e0e14c6081e9ec1c26a43dba08bc9ac1c318c1baa1e449cc1c5efc18fe08df10c1ca8e464c13e8386008791c1a8e0a0705838371c1a0e30ac9141c2af41646299d0b714d20e3e320899064c8d0041116084b0b4d82f84149937038b9985eec5206088b04ae88c0e3ef61fb29e81cb76411792d038bf9822f26a071723167e4940e151608fa9c81c3714124929038bdd831ec1116098b0615820ec5bb20cbc9d01cb00c117a0cbd06ae825745ff92c03855e82f6c1076088b04c5828ec18f629fd0f3e4bff62f920abd0b998c814111617bb14fe879f412761e8b0715833ec680929fd85e185c8c3ec521fd86ae8c8127dfb174505ed8b4b411160dd50fd5825ac2ff21e449e7ec9cb43c8d2cfd85e185b8a69fb0c010fe485af43e66307d0ff18204c18260c73053987df45c3a381d06a0837e4180e0e0706838281c120e0b070f8b8271c154e0d4705198a8e42f6a0c710f688e1f42cd12c7d8b5a8b7647f7a0ae29c3ec79e450fb164905b24c1f6437a169d18ce4fef65b520c2a97decb4a4117937bd969689ef6117a0cbd0f6e8e8b2677b0abd0b5a8b76419c60ae30715837f43d16093b0f3e486f618021fc90f9987a742f3a085d0b39832dc2f9e09df0f9f82ffc5a7a0dc705e38281c120e0c0704138249c1a820ad10fec831c410ea3d3d8402832125a7b0c010b5e82fe41bf235490fec822e414f2174304618247c1a820a5f0ba282b541c0e090706b3821b43efe0a6d05318f7741ba2097f16ae8338c2f76088b0fd5825ac5a393ddd85cc831c25bbb0c010b438261c140e0b07060385f1c61593edd860085af412fa0839178082fe41a8217c70fe38f17415a20b070f838320c130e0a9715964fd762d7a35490f7e82fe466620be695aec2f6c2f761f3d0b968338a5abb0abd069185c8c11463c5d05fc837e46a9208b9053c8247c2d060a5f0ba282b545e393c5d86008371c178e17c705038241c160e0c0704938261c1a820ad10fec8bcb2573b0abd0b998338c10c617a30fd98e8b43cfa299d85fe833ca633b0c010b5e87ccc5c3a0d4106038281c1b8e0b170f8b82fe41bf235490bec820e43e8622290499821cc1b252f1d8f3e8bf641c76093b054587a2c1ad6086b168ec5fe41489351d8b9987eac12d61f7b0bfc87ecc7c3b0c6305224b8763f921f33056887f6417f20bc71c0e8241c3d2a0b95049383212703b0c0106e385f1c140e0b0706038791c130e24ac9df6cc2841476088b05ed8ebe27bdb1767067387db4183925ed860083844162208df063f879fc126e36ed86a089bb6180e0d0704438281c160e0c870f8b8365c102e3f6c9c76cc284153a0a3b1694832f27edb16bd0f99888a47b920b5304a982ccc3dfa0a930f394b5b62f920abd16968ad343ef608fb067d82bec2df6088b054587a2c13160b8b0ba582cac14b617bb06a5835ac2d16093b0635834ac19c609a906fe82a8c3cfa17f905c188cb4709a0d31040f496b62d7a1f33067382f9c3d2e0e1d0f7e8f72412a608390f3982fe415261fc7059987c1c152d24ad86a08a8e415a20c709856cd0e41a8120ad86a0838e43df92f2d86c2821d418e1272d850387c5a765b2a3906384acb618e21e75059948cb610020c311f164b4b62e660bdb041d8222c13161f7b063d88c927c5b0d81126282f34198208709d16c5f242e66095d06ae8ec12785b17c9055e87cf41aba09a90615828ac1c56088b054587a2c3e7617bb06ad824ec19c630a106fe8333418460d8305564a736157a26cd06c18d334155a35a5051549b36157a1e7d0611838ec15a60a8b0ffd8302a699b0abd06c18260c771a0c0b05ad8262c100d2f4d855e8256c14763c2505564ad362f9217330f9e832f42dba1edd0f9687ecc11460ce30bdd87eec11160a8b06158596c13f609a906e687954589b0ced06794d1362e6a0e3505324e13610020d810b9883544148a0bcd071a8370419d13b8d8be483574199a09a9040c82ab25b1b0abd0f6182f0c3cfa0a3b071d824ec11160a8b0f4582f6c2f760d5b067d8d23410c60b631c9a4d2362e660ce3045187ecc2dba1f3d06668abd25e1b0c010be487f24157a173306bf8ead45eea0a7f0f6182f0c3cfa0a3b071d824ec162a088b054587a2c2f760d5b07158216c19f60ce306a687b1455ea16dd0f6e87ecc135217730651879a4197a1eef058e837443e220b991f84831c417f2168704c387f64140e0b0706038791c188e3044957ac22f42f1a0aac917ac2004186224c506c087d8410e138f58400821c419d20d490fa0820425eeb0abd05ed820ec1116098b051d831ec19c60dfd0f3e87b0c14fd39758b998a5d62cba1fb298bac2af45b6a0a7f0f6182f0c3cfa0a3b071d824ec11160a8b0f4582f6c2f760d5b042d833ec1a9a3ab517dac5ccc19c61ead04d685e342dba23b5865e8f6d62ee61fb296dacaad417b6083b04458262c12b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3207955a8b01c7b36171e9603c31fc180216bd0f9989bec3cb20d590bc785d3c44760bf904a98371c178e1fc705038241c3e0e1e97049382a5c3ce63dc9046a82ccc15e60a84937dc237c5276093f127d8f66c19ad3cfb8f8b82cca59f70bf9187c8321249f728fb1ecd87dda51f7234b1ba58af6c18020abd0f9987f4471763dbb05c087f6417f20dc70fe38281c3e0e1e97054b8f72416660a131c3d8222c2f760ce306fe879f42d063f5d0549891ee12a61e729c3dc5f242e660c2b0f958326c12b61f7b1df2826a43f66281b0bb48a3aa7b7717c90fe4886ec19c617bb0445830ac457521bb8be487f242e6608a30fd985bec17160d2b115dc26a43cd21669060082ac46dd938bb86008bf6c44520bf906fc87f6417420d40939dc5f2415460ce30bdd8222c18561f7b04d48ad3416a23be4949dcf86c7b361e6e909dc2f9c6d560a070b8587c5c1a653a3b85cb8321c2e8d323b93ed859a244770c010b5e8796412b2174f0417828bc165e1ef9058a8bf6e1b8e25730fe349f6e54721ed106384af6e100217c9055e85ccc6f7a0b1d106d8222c3e160c2b0fbd87ecc12ba1f3d15a687b7477ca09a90bb48354469d60d810f3e828842d063edd1fae4836e2f920abd0b9987cec2f760ce306fe8228c3cfa1fb30b418360c2df63deb05c582b743dba0d2b1ecd826a43cd21fc905f78247c2cd22a391a7e82924605217670fb6896b260b71f2d16b64816e120e0ac7058c4be6e3dfa3dc91d2549e6e2e661f7b156a87ecc12ba38b49ecdc5f24157a17331e1685b74745a389b0445830ac3f56096b0fbd826a42ff22b4d0fd9879542c8a34eb05c1879f271370abd0b998296c2f7632f306fe8228c3cfa1fb305c1823ec15f60a8b04c5835ac1ab60c6b11f585fe43e5a16449f0dc28ec1c76093b044582a2c3d1617bb045582a6c1ab60e2b067d8338c50370801055e85ccc11461fb30b6e893943e7a3b8d06c1885aa47d72d6d12914f7ae2f9217330f9e8f0b4117a2a8b066687fa4155a29cd06ad8940c3f653aeb84668b9aa55d70bdb1fb5832f245d734851e75cf4147ef12ceb85038339a69d70abd06fe82ff451d70ce306798f5cc3f753f6b855e85ccc157617bb0671837f46355336b84d488dae3cba1f3c9eb5c79cc7b921e530699495ae186224c51c7a4a5ae135a0aad10b5c228419193e6b917a8a9925cd71fc9055e87ccc7b5621ab0f4a82e5417de0a6318358237c70d70bc30f61879f260d70a3b044585eec19c60d2306e887a14124e09070f438f7727b5739ab04378208c18fd25ab84838799a7357374b06e88f772635717730b51486ae595637ca9f55cf26469d224049b55c7ccc17ce1fe7050382c1c3e2e0d9718654b2ae157a082305e187b0c3cfa0a3b071d824ec11160a8b0f4582f6c157617bb06ad838ac10b60cfb16ec835345e9617c90fe485ccc3e5e0a6317da8338c166216a304d485dcc5472364b0f34832f4130e1669058e82c1c188e21289be5c5ccc3e66081f05318bd2c1b5e3c9904e185f0c1476088b05ed82aec2f760ce319de85a8c12e61773065e82c746c96168704c38281c160e1e97064b8c32e7b921e7304a9834ca5e97364b1ba5c261c58962ddd0583859e476f1234b8b5e8791c1a8e3e83050382c1c1b8e1fe705fc837e410723ce09b25c37447659264b8faa8337274970b5306994a92e140e0b070b438351c63252c4b8b5e85a1c130e0a07058382f9c2f8e37a30f7e4be2e3fa2387305618f2641b5e0b1516b98a8e44b1621730bdf4962e74162b0b040f8298c7dfa1f3d16928257477ca2da91545c2af42e660ce31e16837f4199a1e7d11128260c1ab60b5b05458262c11f608071f1287eca56171f19045a8b76418560a2b06958222c15160b8b0bdd87bec1ab616fb15ce82d8c5ac93a0b8b6e87b74745a33f31bf9822645bb20d3d06158dc0c11160ce3052d85e8c4b4937f39c798222c14b617bb19794cfce157a173305b1837f411461e7d0fd982e0c11f60afb05458262c1ad60c6b0bfc85914103d32f3855e8ad7419c60dcd0bd185ff43cf938f38be487f24185609a90f34859a41c320ab1040f8298c6f7a0b1d1de04f5ce151609fa96b9c791c6662239292b9c281c3e0e1e97054b8a0a242e70c0106e88d1cc17420df906e385f1c140e0b070f238261c632534739f418b774632538738b8a89cca50e708010be482af415321fb10bd885d0469663cb318a285b8c15c61f7b067d85e8c11161e8b0f3e8592c19b61f5b04018300c19a21f6904b488ace2eda081c9e59c5eec111634249a59c5f242e6623e11f8c879442f7624a504458218c77492733855e85ccc57a608630bd1879f4606623e11f8c85c8c2f761fbb044582a2c18561f7b0b2d827ec5bb21fb304ae87cf44daa1edd07018bf043caa0cf29819cdf4c3ef6088b0bdd8884a6fa731450bdd8222c69252bd385718b1f42f761fbb063d8222c1516098b0f85830ac3f56096b064d85e6c12b61f7b0b95827ec107617f91dc982e6410021fc90b998207c6b061e450b228de4c3f660cd5071a8275415aa08b906a68257411462fc1062f8233419e61f531c2987e441aa2285306c08281c14420a870653836c41c321f649c29c5bb419d1285386b1828f42d0e0b6705b6835c26f2708011f3182af2772708bd0b6e87b7472452393860082b0c79320daf058a837e417423e8298c9ce60c54721fbf063889f0c42462a631a918bd8c6926088b0bdd8bc4a69270801055e87eac12d60c9b0bcd8256c72c52f13910988e0c2f922e131f0987cf416ba09a90515824ac1516098b06ad8316c1a9a09ac9f09c2b745fc52e138b9987ecc2dba3ba3044582aec70c52213847d82bec1516098b06ad8316c1a9a081f0ba28298c4a452fe38be487f24157a171517d182c8c3cfa16831971859a43cd209a90515824ac1516098b06ad8316c1a9a1ead06c18fe8a65c71fc90558838641b921f87050387e9c2ece0ce706c687db414392f63840082af41c76093b054587a2c1ad60a9b06ad821ac10b639638bfc83534103e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb50bb4837d41799216f9dd78386a7cdf080105e082f626cdf08010515838ac12560a8b0f458262c1b76168b062d8598c169a0ab906c082f042d822e0f06ae82f32775f088b15d7c7b6c1bb933af85458276c1bb93daf8ba585eec3f620cad05714e6be1a8e0b07068387f9c6dae2eaf99fb88d2a6d5f0801046082762755f080105ed820ec1116098b0f958332c143217b104908d412615f1fc905e487e1c108e0a0704838791c118e16690f6887ba27a5f0a5d0f9e89c3c1039252f85d587a2c525f1fdb11234c4be1ad23a2e9097c200419f208c10fbc4d8be18921f531ffb4e8be2cfe171d1b87832f2445f388f0b344f0be12360b1b1a17c2a2c131616bb063d85a8c2dc5202f85ed85f6c10760c3b044582a2c13160b8b061585aec18f6171b141085b8c3d6a0a550b514873e3fb6083b061d87a2c13160b8b05d5831ec2e360af90b71838143d6924cf85038209a719f169b05ed831343d9a0cbc9fa7c20143d092f4f845388be43d91274f918c82002769f3fbd16ec4ad3e11160c2a99a7c30041a220a111b764b53e17920dc905848e53e10920d4094a7c222c3df5314f856d85fb2429f097b04294f93e70d60abc9727c344414220d409327c2974749f0df505f64a93e1192324f865e8893e66321fca9e27c7d24159216e504c44913e16220e1106a04a13e3e661e97123d898da7f1f08e5048a8313c1be209249dc7c59a4571f3a3b0f394ce3e2dca318e91c7c5d4410593d8f8b998256c3ef61fb3043185b741359318f840085f24157a0c590b2c8253c179e09a90b6a832242f493c8f9f9b8f2647451348f8bed8ec3c1bd9388f8fa987f542c921f649047c227417e22bb91b87c5fb44e1f17db1d87c2a2c15b52b0f8f23859a2661f0a5d171c48c3e43f21fc89e87ce10c2e652d0f8f9985a5c172e3d6a9c87c294410e1290f950785cca621f095b0fbd8809c15592e0f846c82b6412a9260f86728e83e3f2a1eb49507c2f6c1076088b04c587dec18f628769207cdb5c110e26ed06438205c67ed3ff796cb87b225fef17f91a8e8c4642d720a5295fbc2e647f9133f79ec085af247ef1f1105374f7de2f9217bb063d8222c13160c2b041d8aa6243ef17d918204fbde4dda36d6977bc7ae4157217d4937bc30042d7a304105fc82e0467e13cf79abb87f3259ef3f191a9b4d3de1a2a0d56927bc7e1c2c8e0a07064387a5c2d2e202897bbc90143f6137778584824e43d4a0bc919bbc8be4114d23779a5b820027aef0e3706078971a6aef24990fdd495de17320dc89cbbc338c14c60b1e98bbc2af417b6083b04458262c14760c7b115b4a9de2e6617bb0fdd8222c15161f7b04fd833cc3f65287790138338a60ef17c9055e85ccc197a0bdb0bed820ec11160a8b04c5828ec3ef60adb04fd831ec79320ce3043185e8c7d0e17fd05fe88a0c1bda0b9d0fd948ade3cfa17a306714b2de2cca1fe49a5bc388416421eac9c5bc2004157a0b750fba837327e6f17c90b9982254192a1eb49d9bc7c4c18aa0b24999bc26e42d7217d49e9bc2d545a6f17c50b524d4de157a3e27156b8971c177a087d0f8e8f0dc6c6f08230667498de2ece0ce70fb683872646f0cf3067683732786f17c90b99829742e3a1f3d061185b743dba1f3b045d832ec11160a8b0f45830ac3ef6165b04fd821ec13521fb304518795419c60cf3067689b526daf0c010b88824441a812ad799738fa5c59ae3697184b4b35e100217c9055e85ccc126a17351bcb8f86469ce23e105f282b942f761fbb044582a2c2e761e7b0fbd85cac2cb609fb1c9387ecc1146095d0f9e833cc3dba0c5304d48949c1b02385706dc8b29a70af0abd0b89833b43cfa26d50f868790a6f2f0801055e8316414b2349704b5897843f1d2d978fc38591c140e0c870f4b85a5c7b920e329f4bc30ac79ce26969b4bc5c74199d26978b99830ac1a56088b05c585eec2df630269a4bc222c2f760ae3053187e3a612f08010be482af47c3234e711f085eec3f76087b044582a2c3d160c2b0f958256c2ff6172b0555827ec175631e70f3e85e8c57ce09a906ae87cf42dba362704518795419e6252706c0836e43ef238530f8982d4417b12be7855e87b743e7a095d1b1382f54524e0c0b0521886a263cf17c90b918db9c648e09a89b73c35743e7a16dd15e38d89a65cf0a3b11138f39e111608a311644d39e100217c91c938d89c1146095d0b7187cf42f761fbb043d831ec3dba088b054587a2c1316178b06158306c1476173b0f3d85cac2cb609fb052585fac163609a90f2a833cc4a4e0d8115538ea9c2f461f0d15d38334c3c860bb90bdc85f52574f2ea70bdc8790c174a3e850b8e833b470a60dcd0f2887cb418221ea09753c314c2faa0bb90f214ea9e594e0abc9553c2af43d6a1ed31a538b29e2e261e7c9a53c5e8c3e1a0ced0416837343ca21f2d1e938790c18a616e506d287a842e3a0c109e93c5ee47d0a1f130ff24949e1aa238529c93c5b74448d29278400824c44e460dac9f13c22f42dba27bc9b13c5ccc444e1fb311f08b6a43ef522278b99828ec1276088b0f4585eec19f6302785718809e10c61fb29fe3c200415f21f7906908ef1e15c20d8095e3c5f2412ba1f3d0f6e826a43caa2ac492e3c5f242e660ac316c68ad1c793209c3051d824ec11161e8b052d87bec19f63e1b043182d8c4f7a1fb304ae87cf456ba26d512d287f342ed22c4c95a3c2af4650e08630bd182d8c788e17331850824ec3d160cfb0fd98257477d93647860087f2415e216f104e44c91e3dba2247852e87cf2788f3e870bfe82ff47daa279a9c23c5af4180e088711148281c190e0dc7040b837e4570f1f430f7e4ce1e2d7a1e4706a385d1c140e0b07064387c5c3fce0b9717cd4fa1e157a1e7d0611828ec11161f3a9543c7f742cd13287852e87cf4197a16dd0f6e82c744e763e1b182d8c41c1b5d3f07855387d925e0f1fc905f385f9c3fce0a07048382c1c2d0e0ac706a389f6c2cd20a49058c4c41e3d8a3e069083c2b5412893e07858a8c81c141e093f05678aad44bd9) (ReplayFast.packedGroup 6 0x16d90be685da412a97fe18be482af4d6c24ee105de8fde4a3c217bb0fdd821ec18f6088b054587a2c1316175b1a5c8206c15b60bab058d82be43d6a0d030b6c8240c12aa08e906b488acaa3c31733057185fcc18c608bd3770c5c74103d4ee1840085f24157a173333509860410b20c590b2c8220411160af904a58372c18561f2b0f75836ac17560a8b0f4585aec11960d1b043d87ad42dc60ae30b51837cc2fe60c630482829543f4a087104d4822c43d120a18b5b0c2004157a0b750bba836f4bac27d61a0b0821eabac316e322b082be4eac317ab05c582e6cc1414561b0b087ad41c0a16a30b5d82a2c3d3660a0b0b0c346c82c31e8b04cd98282bcc30801055e85cccf9426ba1055995e843d1609cb05d58266c3eb616db049d82be419f21f992a3082dd42eea60a0aa30c2af42e661e7d059187b641a0616d9048185b8c18f6098b058d87ad411e61e55070488acaaf431733068d821ec3d6a1f730b715ae86157a17333d5097684129e0bcf05de94a82bb430abd1fbc8f084cd4249a10445826ac2f760af9050185b8a93430abd0b99828ec3ef61fb31f9b8f23c1a360a030f4582eac15f166a1855e88e24c3017aa1855e85ccc12be173f06de94a863f6661812150c222c3ef57ca1840082af42e664f213e9082dd42eea095f0b9f902843f661f7b044585a6cc1433841071f502861146095d0b718d5dc716d4f21840082af42e66085904a782f3c15f209ab05d58222c3d161f7b043d97082fa430abd0b998fde478427a210f3e85c8c2dc63c8f0bdd87eec10f6088b054587a2c2f361f7b0b2d82eac169a1fb3057c825741a060dccbd10c5ccc1476093b044587a2c1c3617bb067d8fcdcb8433d250b715b086157a1733063e829f43dc609e306f182f8c2fc60bb30bd985edc187e0dbf05ff87ffc137a17bd065987acc19fe72c12ce08a08418560a2b044582a2c13561feb070d8296c2f764ec1057c833e415c61eb51b3798602b38366c11f0f8b47c958171c1857c8341417561ff90f4585e1410f60ae2a760c36ec1b561fbb160f59b0663de61812e608222c3db64ac186ee88daae58309e90b3f85c74e98142c18fac9f3063f2a0d24ae60c5f6c107621cf1a175d3066bde0b7f32a08222c2d7a49810b2f831243ea664412ea087b243cea0bb511878791c128e0d4705038241c160e1f17055387f9c1c660d330fb285c0cfa830b430f7e57506180209f10be09c50414426940b2a0c5f2417b661812ca0c3064117969418f858326c84817141860085af41a826c0106038381c2e0e26ed05038241c3e0e1667055385c9c178a0d6d13f485d9416863218a120c2004151a0d810f2687fd4e8831e9b1d8787fb2c88316bd0fc39d0045b2e0a070b8185d9c19ce0be72cc087bf2ff0316bd1df782dfcb4020ac33a808cfdc2cfe0a6f0b8e97204cd020cff24c08597c18921f5306e48b65c3f0e1703050387bf42ece0ce72cc0c5a343eda091ca4c0c5b54577e088b30c0c26ac1c360abb0bdd82be43d6a16e3070285a8acd031edd045e85f6c10760a8b04c585aec18f627ef0b718873c2d455c81be809a20450420c2b044585a6c17b617bb152f822f2d10308010f2e8a40c197a0ae305ed85f6c3fb6202f05318222c15161e8b0f858306c15b60bab0bea85fb419f208090f5c83602fa03277f23009b4063cba2820a680c5b5410c97501860087f2417ce1fe7040b8281c160e0c870fc38351c110e0bc906e485e2410924e0193ff859a2ec030d8904d882c62cc030cb90fd251806197a35df158f56806757e3fff067f5280619d60aeb044582a2c185617db19dc8a082d8030c0112b487f22e80316bd0fc38591c140e0c8705f387a5c2d2e3dc9069988fa42ea61efc9fffc98fc2cbe3bff0b3f49ffe12120d409dffc5f242e3a357f13bf8a0843cba29031aef832f4453e0bdb0bed82b5411160a8b0fd5826ec1556166b056d85aec3ff216630bf682b8c19c60c090404825a410462ec90b5149dfe18560a2b044582a2c17b609db06ee822f26aff09e90b6a8aefc111609ab070d87ad41ada0b1f123f829bc3d8a3501143f8dd2c133e1f9504f7491fe19720823067c4a1fe3f92168704c38281c160e1e4706238e5e42cd12bbf840085f243e161eeb064d821942fd21689045e83604151a1fdb0ffa87a2c13360a4c9d5fc20042f922a3f0f6e859fc2e3a08bd05ed87f6c11161e8b0f8585aac3dd6179b04ad8266c1a9a27ef131f8597c10ca1fa506f485a24135a0d81053187fd43f72082304a6498fe18921f5314f44a8fe75be16bd0b3f85c74197a0bdb0bed8222c15160c2b056d8a0842fda09f1060482f24133e164713cf893da7bbf1e930f7e4b77e11aa1e729aefc5f24197a0bdb0bed8222c15160c2b056d8a0841ad217ec9d6fc797450420c2b05158222c15160ceb070d85a6c17b60abb0bdd827ac4dda2b9f04f7859fc2e3a08bd152f8208c14de1ec51f84837e411723a5f071a87e543f4a099f1f3c8597a74bf225f0f5a4a97e15c608ad0f264897e3d8a3f091a8c85d641a4a099f1f3c8ea7a60bf09f1194f4817e100208710fd8830c44771279f8f4985a4c7b3d2b9f860285a8c72ed239f85e282d927b3f36ab06438ec7a6b3f0dc90fc38311c140e0b070f4b8a13c174e3dc9046a825d2753f165f056a82c7a653f0b2504cf48a7e2f92389f1c0f8c4bc5041249f8b8e859fa713f1eb5070d85c6c11160b8b0f6d830ec6fdd271f8411859fa763f2d0f0f7e4ac7e18763e1f05c585c6c3d692d1f8f6d8376c1116098b04d585eec17762c1e9f0fc2f6c3fb6083b044587a2c131609bb05d5831ec583f0cf9057187e142cc5381f8615828ac11160a8b05ed8276c6fdf0ddd0f9e49fbe13aa0b1e9df7c29742cfe171d12f748fbe17b63def844587c2a5bdf0d0706a04d7be14ba25ef86fa8d23c197929ef86b08ef1a63df17c91bb7829743e7a0bdb0bed830ec11160a8b05c5830ac2f36165b0b8d8a084169a1eb50bb482f341bea167e9bb7c59fc675e17c9051587e6c2cb6282105a68357442de)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b051d8266c18f63ba0b894c32f4117a165d0f2e82b74640a088b050e85a6c121a1e4cb314c2a0c570d46298b99832f46df208bcb514c5eec18f6290304458262c2cba7c298f2e820ec59096c29850387c9a98530a39053c87bf2a85308010be4896e49f922ad90fbd833ec2df6088b0f4582e2c2e96168b06958cae29f9308010be485eec14f6088b05c587c2c185635b8a5e4c7d844f4973c9855e85ccc2dc60ae31a818228c8b920ba30fc187ecc854238cea2e4c2af42e661e7d3a18828ec2fe62fbca8e4ccddc194961c98b918228c49b17ec9840082af42f76087b044587a2c3e160a3b05d58266cebe20cf92624879f41b72164306c082fd470816cc993a78360299933cf70b715d32610460aceaa64c20042f923eab17bb821c4721e1e511c4c5c3261476088b0ba5583265a0a2dd8a064c2af41c7e2fc11682879f29e931f3306038341c140e0b0707138309c1b2e08050f398368c3d096349861a879ca869317330fd985a8c3ef6088b055d5d5262f920a3b049d82cec11161e8b05c58592c16560e2b2bd08362c1832240504d4823442d8a0dd135248a5e419d17a4986038a92c1a0d6a498fc38311c140e0b070f238261c18e21fd118c95b12684e20c2aa624c5eec10f6088b0f4587c2c1756099b29045a126157a09ab0bdd833e410860ae2a024c2af45bb22c7d06158210ce2e177898b9992c242f76087b044587a2c3e16179b24d082eac1a9a0db3057c9dc2419f16d898b99822cc2d6672890b7185eec3f76087b044582a2c3d161f0b06158306c2eb60a3b0fbd87b2c2e560adb05d58b76415f20cf92a30838d4c3a17289855e85ccc16461f730bb9879f414760e3b049d82cec11160a8b0f4582e2c165609ab070d8286c1c560d8b057c833e45bb24f09a0e887ad2ee130801055e87af43db20d810f908f63ccea14b09855e85ccc2dc60ae32a8487af4d4e20db30ff98218cffc155098b998f0bcf81216a31f9b82e8c15767109a15087ecaa2130801055e85eec10f6088b0f4587c2c18560bab04cd8bf047f8e0cf90b21836e49be23840a904cff1cc8120cf8a104c7d542cd17c09855e879f4c2220a3b0b718222cbae16409840082af43db20d0319cc83602901317db1a17820eaa0130cbd148185f6c2dc65ff1854585aec2d454ff18be485ccc2ee608f30b71831ec7246098b058d820ecb2821eb4b1f8c34b487e325ab0f435f7c6129a1e4d0b50937c617820d80baf8ca7bc100155f18be485ccc3f6632050bf98202c11d22bc90571547c63ef617c90b99832f4117a4af10fd991bc4448956f19fbc82b84f9e146f1860c82dccaf4227190be952bc62e6617f305f982b8c5d320bd2be78c200417b63f7904459f5c2e9e30d55070a824e4194944f1860085af42d0e1e8705038241c180e082705f38249c1a8208050f7e82f44167209a31e1c51dc616727b71851e82f4413460e0d06c2824b411aa264aa1b8ccee413517d7186b08afa2bae30abb0b515b5c61ada0dd10f385d5c62d36099b044587a2c448a1fdb065e5a5c63dca0ae50f8f5c5c6111609ab067c585c62d7a1f3306b187f8c10260d7d0491824caace3088b0f85890128ce30c0106e485f043d916a71855e8280c16460af924d0909c6111609aabe38c2004157a17330bb99a1c410b20e2f057c87ecc854209aab438c2af42e664eb1067c826ac1b560bab044582a2c3d161f0b0bc5830ac3f5609bb0fbd859ac2d761fdb0fd9826f42f7a08010be49a6c41b0245b1141083064c46145b186ae9bcc411b216a2b4d8c5f24584a17c904ea87fa417d216630f5082c342cfd4eb1840085f24157a1733042187e14ce620af904d5836ac11160a8b061585aac3f56179b04ad826ec3ef6166b0b5d8598c3f6609bd37988a0842daa0c190ff4821e42d424a30b798c5f241aba1f6938e085a8ace6317c9055e8280ce86241313a988b09410020c2b07158222c3d160abb0b45944c2ea6308010b6a821e42d561eab044582a2c15760c8b2898c360411b22b88a098c20042f9216a10f90908c418325231044585e6c12b609bb0b31928c62d5a0ccd06a6548c617b66231924f822f2846317c9177b8286c15160a2b16125d0c6157a2bd90b99590c61992224f045e5e0c610020abd0bdd87eec10f60c7b044582a2c3d16098b0f85830ac18360a3b0fbd85cac1756083b057c833e4784208593c6898b442f920abd0b999eb44493e61d1069487ecc666e64d130885a746140e09070f4b8369c779161d19cba90746100217c90f9e8306413522ef706c0827042d820ce8bd68c5f24117a0cbd060c8e5d4191e6d00b168c5f24157a173306db82ca43f6633370f3e99346140609032f285e3462e66080b05ea87cf4bea208bca868c37245f521f8906a05fd46c8822576afa8d3d442e3a0e36a7a8c5c74181e2c250be459d462f920abd0b9990144192a0e3525289b9442f76087b063d9844411161e8b04c582ef418560bab041d82be478420a0304819f94410160bd519b55f94693425e518b2e8a9dadca317c90b9985b8c15c61ff31f0f8b47c9d823c212c2852946100217c9055e85ccc16ea17750b9f9f5842dc60ae30ff98f87c5a3e4ec12c28c2a2c11f61fb30bb987cf418320ddca028c2004157a17332f30826cc1b6608b33ff09c64468820aa30bdd87eec10f60c7b044582a2c3d16098b0b2d82eac16360af90f5a82164140a34b905ba87dd42f997191840082af4d1220b750bba823d42cfa0b0106de9d58415f264910bdd87eec18f6088b05458262c15560b1b05ec87ad410aa0a2507128c8147a5d64918b9982b8c2fe6416114975a2462e667a11308882b8c2fe65f11129782be2be2308010be482af410b23f790f3e87cf414760e3b049d82cec1aba088b054587a2c171609ab0ff58386c11560e2b06c5833e43d6a09a91707836043e420ca1050c5844610020abd0bdd821ec11161e8b051d82eac3cfa0859057c5e8462f920abd0b9185b8c2f761fbb043d831ec11160a8b0f458262c2f36081b0b2d82eac16360b4d057c87ad41a06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e05bb028aee29c0b296b04005d81617b65405044587c2c40097a05864e87b84cff16a058b99832f4117a0b5d137c58816153a30a12cf49baa2b80b08e9177c88912980b17330bf983772a80b08010be482f6c3fb6083b044587a2c13161f0b0fe58332c10e255f90428825a41b0217210ba459fe62f920cbd1d2287da43f9608710f458232aa7f316e504f287c7a87f30dfd06715f7e683720823053f82b3c11be4eb8aafcc25b43f6165f9b52c970e28bf30bf1044e82b22b3f3177319025a7e62f921fb104389d9a43ed2324ea0fcc37a4106260a90fa45bbe610c60c6306585dbe6179e76b8ab7cc5f2417b61fdb041d8222c3d16098b06e587f2c1996087104b48f13ab9f308010be482af490f20859062c82964129e0d0104409e9e417b617db0fed820ec11160a8b0f458262c1b960c2b0f758326c3cf61f7b0bfd8792c2cd61fcb04cd8332c3f6208712abc820a417e23c4eaabcc5f242e6609a919c7820643fd20a3106f48294cc8620a8d0b9a829341bea0cd1340c82c143f660b6306055e9e62f921733045e8aee4750a3e85044585d2c3f62081904d4828ac4efe0a8b0bf98202c1a960d6b0522832c290f317c90b999eae42e520db31f278a99414760e3b059d8222c15160b8b0ba582f6c13b60d8b045e8cc3c1bba205f2edc5f6e63cba208eaedcc32b455d56db99f27828ec12765e19044587a2c17b60e2b067d832f42f92173315dc8c7e283731f110b57831bc1b1e4eb98b8a8cd3aed73173f043f8f08461323e4ebd5cc5f2454ca3e4f051d838ec12760b3b12dc8222c15161e8b05c585d2c17b60abb0bdd8276c1c560d8b04388f9acfe7208190b8e822f2fe7317c90b99826a43ed21e510f9e9a9a41bba0ce3045985a8ad6731f1104c752ce63e22733986d787abc7c9d63398be18270c1046167f071b8333c181e40c8aa9cc5af43e660afd0b7e87f8c10261e8f0b8a978e2a273244f0600584e62cba78e8a09cc35542fb20aa4af1cc24cc3e2e4e3985038301cb871563986648e9142fd209a8bd1cdb0e418fe1e7f049b829fc127e0acf046f8283c669d5c39972783002d8731fc93eec8255c2cee174f0417828bc165e0a4f3bec8281c3f0e1f17392c82e5c190e1747118794f62efb31fc90f2387a5c461e3dc9242c85a5c190e164729ecc372417921789148c5f7662d7a1f333b6c82bf43fc608130639829cc3f6e1e8f06cf824cc3e2e169705038321c180e1e470b2388c3ceb3176d9849f824dcff320a7f0b4f831fc11be4ad9a1ac85af2e5b32a870f3954b66180216bd226c949647b92170b0f4b8daac140e0dc7288c51366180216bd0f8b9ec64152d48d98b5e879d414ea230f0f238351c140e0b0706e387c5c3fce0bf906fc834cccc520b32b5acc5af42d5e0b570637822bc86b369590f3a88c3c3c8e0d470ba38281c160e0c870f8b87f9ce5316959abcc8f724ad327d990b5e87e1c3e2e759905998351c2e8e1e930b4982c1c190e1fe71d8f5a9661a0e38e92b4c5c9667b924858a92cc2cccfa526858a12cc8c3c670e1e470f498281c79f5745986e482f242f12084936005e1662e16169305995a166813216bca42cc7ccc1a660b3304a9901662d261e72bfccc7f2418d20a69230c53e663fa22f0cbbccd4a642d3d57998f4b8365c172e0a0705838321c3f0e0d070ba39d662c733569934cc9f666140e1e4705f390464eb330c010fe48372417920b0906848c012d3330c010fc38371c3e2e0dc905e482ccc161208a506a085e8413f156998b5e8301c110e0a07064387c5c102e7299a9d482ccaa53316bd378c859d4f132731906038221c140e0c870f8b8205c813178998b5e87e1c2c8e0a07064382f9c2d2e4099869982ccc16a63ddeb78cc30042d7a5319398c87e1c148e7b19850387c1c17ce1fc7288c5cc665a9e0c00a98cc5af4180e088705038321c3f0e0dc70f8b8205c17920bf9051c822943dfa0b5304995c4663e220daea88cc2fe47c520df8a08cc591c190e4ba8af0cc28ec1276088b0f4582f6c1c563d02a30cc223c19ee36470fc38591c140e0c8705f392ea284330abd0f418a852b8331fe50f5a5b06610020abd042c829641a022988a20cc328c19e57819852a859441a09681986518849290330abd0b999dfa419c60ca306fe87ecc3cfa0dd5150a5dfa6157a173305b187a0c18c61e7d0fd982ff42cba1655067958fa6cbd217c8a1f4c28ec1276088b0f4582f6c55d655e9867d918a2cbd30de905f48eabc3f6159e9855e85ccc2dc60ae30bb982c8c1ae60cbd0f3e87f6c2f061e8b2a7455ba62e6608b304518dc0c2dc55ae9855e85ccc14761f7b23148ab643f661fdb2404837cc3d1608032a74c5dec13a564e98bdd8ba1418f578e9855e85ccc9a5208bd1d428222c2d3617bb04a68793415c617f50fc185fcce8616769865e8a40c17b617db0fed85b8c15c6088b054587a2c2eb60a3b0fbd8226c15b6099b0bb6915a610020abd0b998c684c8d21e7d05d187ecc11460d7306f685fb41b820a0cbb34c20042f92085104b4836042e421f48b534c5f242e6617f3040c83772c4d3088b0b4d85eec3c9a094d057187e0c2fea45c8b234c2af41806080306f6561a63e660ca70f4b8e7a416c95069860087f2415e216f10f789f6a42d3a67a8bbd4c2534180616e2b3d4c2e643d921f8705038339c87514ba98b5e893dca75316930f498ec7a8753712905075f6a6157a0bdb041d8222c13160a3b0fbd831ec2dc60ae330d482c8c3cfa1fa30fbb586a62e661fb3063187ddabd531f7b2af85baa6157a51f1044585eec1af616e3057185f4c17a608030bc191722a5531f830f2658aa63f9640a8a154c2f2c3f96088b3654c7a2c3fb63a84ba54c5ccc3ef6351d06ea87ecaf15317d90652562a63dfa1e930519522a62e3a0a0eb854c5ccc11664ff0b054c2b041b0140a98be48f3e455f15f298be485ccc197a08bd0b2e87974640a088b0ba585eec7b5e1fb1057182064ba5143298f7e9f4a62d2636aaae94c5fcc4efe09a8a694c2f6c3fb6083b3294c222c3d16) (ReplayFast.packedGroup 6 0xadb052587f2c2eda6f54a0dac5ccc153a6ab505ed9b154111622451c91828ec3ef638ed3b4a5aad62e660a9d221a95a52a56b080106808220457721fdb0f458292c3f961fe122fc592d6199e4ae4a25aca8e4dae178b58f6c83602b16b6e353f1a984d4816a50b586f292b92c16b35c92602502d618fe7f35846f92d52be6b0abd0b99822743cba0bf115dc8d214c9d20bdb0bed87f6c11160a8b0f45830ac2eb60a3b0fbd82b6c14961fcb0bb68c5142fda6f5505fe8279462ee0d733f6a584d61a9e17cf22ea5f8d6187e0bff22ea5b8d6157a1733058e9e0d42fca5a65040082af4f86a1fc325728216418b244250fbc5f0d610021733202a822ccf4aa0d01044091952886b08b33d2a5e0d6157a173332ea825e42cfe0ccf0f2e82fc457723485327482f6c2fb61fdb044582a2c3d160c2b0bad828ec15b60a4b0fe585db4fb726f5505f6827941c066be53f6a597562cfe7414a2eac5ccce52a1eb304599e554199e4cd504f29fb5283ab17fb210c5fb56157a089d0f2e82fc457720bdb0bed8222c1516175b056d859ec2eda7db905f68380c19257cd585ed973562eda088b0bad5335657720bdb0bed87f6c11160a8b0f4587c2c1856175b056d8292c3f96176d1e759bd561002089d0f2e82fc481522a4f05f68330412421fe0a5aac317c1b5e0acf049f824dc141e0a7f0f3f897b43ea626ed109d8bf6c82297955840082af4153a17e53d2a8216418b20d010440919543f861f79257882eac663208bca32add65457717a558be485cccd8aa08bd065e9baa4101608e918508ea643d696c558b9982f6c3fb6083b044587a2c13160a3b0bbd831ec61420bd306f982b8a80ab1733054e85f9472466b952b4a82f6c11160a3b0fbd8c284ed296b9584008340411027595065e889141116084b05e5936563fc23a44bacac2f6c3fb6088b0f458372c14961fcb04c487f84199151958fe187de413560bab044587a2c3fb651f0bb4ad67a43f6556958b9982a742fca3923065e9881416ba33d8b94ac2af42e6655e52d3282af42e6664152a4a85e64b0295495860085af42e667415049f9945410821ed712f6822743cba0bf115dc87b143ea60bdb0bed8bf6c4276088b05458d4641bf2175b0fbd82b6c14f2176d0fd987bf42fda0a390f8982b5aca2b26ed062f87d4c5fb60a0f055e85ccc4bda66152c0a50456180216bd0f628d4649c2b0df9053c831e441596615840082af410b216593fc287b1417e22bb91f3c85f6c189e0a8b04f282bac1249741586d78333cebc96415855e85ccc185e5815844e8797417e22bb9327482f6c2fb6088b054585d6c14761f7b056d85db43f6617ed0b899af961ae671650f3e5cf963c8e0ca7111758f963ef60cfb044587a2c19d61f6b1c815d7961bca6ae4aaf2c7f242d7a1f330ff18204c18261fb70f47933943cbd61e58b9987ecc3ef60cfb044587a2c2f76093b1e4c9a1242dc66a713a185ab961b5e4ae591758aee2e5cb4e25049a85cd42fca0de53bb295d94d1c94ce5849987c5c140e1e470653859a43faa287cb472c2004157a6965062c82964177a087d3dc287e3adecb16bd0f4990ca2eecb45652bb2c32743dc24d64a3b2c266c12997b658fe48791c198e0b190b345cd961b8e1fc7050387c1c3d2e0a971ee4828ca9acb2bb9040090594110256f8a2b2c2af4ccca087d34b2caee4113a4164b8b2c2af419c61e830b715059617b6083b04458262c3e160ccb10029a7e2cccb0abd0b9992994b4cb09e305f19f6e294cb0abd0b9997494177a486505ed85f6c1076088b05458262c3ef6224504fd831ec45061fb2a432c2af4ff4a3923226290fe415c57fa58be482d24a34a67a50fb4880e4448967a58f9e9669415c617bb0fdd821ec14f6088b054587a2c17161f0b061587b6c2e560a4b0565837744ad655f8acd2c2af41bfa0bfd153b8338aa34b17c9055e85cccb14a0b6305fe94a941116174b0f9d87bec10e255f90fb487cf4658a6324a952c5ccc3db61f7b112287ecc3e7a0cf306ee827ec418a0a8b0fa5957e2b14b54293b928222c3db60a3b0fbd889143e7a0ddd1ea28831450e577258be485ccc2e9617bb0438957e42dc61f69059187cf4c64b1fb306568cebc11f55d25855e8333c3cfa3e873a18828ec1c760b3b05ae8222c15160b8b05ed8276c1b161f3d10028f6bc1bb94e25840082af4dc0a1799042c8316414b216590f2b829dc1a9e0c2f0717824bc11020bbd043e9a0942dc217792212c2eac3d161fdb15dc5a096131e5785044e8e48c870a17333ba29131417b617db0fed820ec187656f9044582a2c3d16098b05c5821841836175b04dd87dec448a166b04fd832ec1996171b0bb687eccf0321e5505c787ad4158a6ec50b71835cc411d6ec5856182d8c18460cf32e828284c12260a63062785f54142a17d904d282fe41b8e0bc705038241c1a4e08a70be2904e2898b17c9065e822f4d40a1f691122823ec11160a8b0ba58276c2f620cad06ee5dd162f920ae3067182b0cda8a0cbd0fb4823a416ba0d5d112290d2411160a6b06825b5162e660bdb0bed87f6c187656f9044582a2c3d160b8b0430879ec3ef6166b057587f2c1976177b0b8d87eccf0320c230f2a835cc171e1eb506928374c158a0c4f0b2982e94142a17d906aa8269411920bf904f88371c178e0a0704838349c114e17c53c545fe1610aa0a55062782e3c158a52d8abc2c5ccc1166089d31c25ee1618c60a4504b58222c3e7617bb2d8258e16bb0a43858f7095be4f4095d858be485cccb90a5685065e822f43ed2080b0bf985b743d6a0e1b058d8222c1316094b04b58332c148a0cb10bd855a162fb6083b061d82a2c13160b8b0b95859ac2d760c7b0b8d9e064d6095c858be4838d42ed208e906b4832f452062a4f05ed87f6c1076088b0f458262c12960dcb0f75832ec199609890bd887e94ddf217932d82c308c15c56b058b9987ad43fe60ce30b51879441aba2484ae82c2d8c2cc60cf3042282b54122617b10b278313c3f2208150bec8355417f22cfb06e38933c1009))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0f458262c14760bab04cd831ec15c6087f04a69ce743c99545db44e99fb43dca0ae527ce561762e6609ab05d58222c3d161fdb043d832f4117a59f90b7153e769b3a17bb063d8a40c1116098b041d8f212d73b1f53062496272e73b0801055e895843f0616a10f3e8340c11f14d9d8b9982b8c2dc6419d051d824ecbc32088b0f4585fcc17b60cfb11da506762f92173333b4829742ee653ed045e918a4640a16fb044582e2c2d360d2b18d0826a414fe09370b4f8317c13d21edd0fa98312417321fbf2c4ed72b48659689d8be485ccc192a17290b59836cc157a781d057282e7c3ea60c490faf934a4117a0add131b8281c3f0e691d0bdd821ec11161e8b0f6d828ec13360ddd04a6879341a1a17f50f3e5a476157a0ae30b71968742d36088b0f6d828ec1bba17a30f3e8200c943a0b9904f887b22b43b2a5f305a8c682943b0abd0bad87b6c1476176d06ee8c6842f461e9b0f3e82a2c1806441d856d87fb2f03b3f371fbc8386c16360cbd045e8222c13160a5d0f6d831ecd7420ddd2bf6c5e8c15c567ed9fbc832f4117a1733385498794c6da3204a9f6c2004157a173305ed85f6c3fb6083b1fbc8b4e411160a8b0f458262c3dca0ae5240485aac2eb61f7b0f6582b6c17560c7b0f5e85db43f660ae30b718318c10060a030601823e43fda0879050083822b9db17c90714824a489d974ed8f3a88c3c79fa0e32a276c7974ced178ed8fa98312416c968ed84d582eac11161e8b0fbd87f6c10f66a0505715bdb6157a1fdb041d87a2c1316099b063d9dea2b6db0abd22e4879f415c62da9051d58db6111617f31cd05f5b6157a1733063e829f43dc609e306f182f8c2fc60bb30bd985edc191e168f0697830fc1b7e0bff0fff826f42f7a0cb30f5998334bc5a48ad0b4e966b42e2a17c932d687b9415ca099f0b2f9feb413520c2b05158222c1516169b05ed85eec13b6249f045e99f341bb97fad8f3482e643f921f33062487d4c3cba249f065e85f6c15160adb0bf6827c46c5e1ec90b4987e1c140e4dad8f2387a5ce5b22636b2d6c927c2cfe35ef2e40566b613d2249f0b8a9c8b43dca0ae504cf8597c2d7a1f53062482e64b95a75013a2c87e1c5b2e0a070f4985d9c19ce1efd0fb68350c12395cadae1c82844180e6c01050387e1c3d9144ad871a9e0c415c67c710b71522b610c2249f2ae685a742e2a7e2d0f859f4b411161ee5057282f6c133e165f045e87b7419fe1f53062482e64865b64413a2c5f4b62f921f0b06458222c15160bdb04f5822f43dba17e9067f934042cbe1f5306249fd42825b644106e45f8b6ebe2167eaf16c927cf45a08e50f728267c2d3a65f92c665e8b69b9a782d0b8a85a74e45b167f3e1687a2c2d16742cbe16c7f6c117a1edd36109e332e85b0bab04cd990b615f26dcd067c5e0b62e2a169d23e68222c19d6169b05ed82aec2f760cbd045e85b8c919a6c2133e6ca97c2cfd47cd8be487c2c185609a9296687a2c1756099b057c833e42cfe6dcdbef8820029b9b086122e6957362cfe7d4d3af8517362d3a1715256c8267c9d9a088b0f7582e644c7e165f0b6a99804163d4ecd867582f6c157617bb2160832f4571216e2b566c5f2417960bdb18bc54b362f920d1b0fed821ec197a0ae30b71823a4f8e21eb4b266dcb943cd268f4bc66c2e64ff0158cd8f7292b64133d48cda56c8267c85822b88b066c29bc1a2a23f7124f9ed32de9b474d11879dd361a8e0b070ff38cfda8e9b750119fb5ed36e31a558d0b4e92b64133e1ec5332658d363f0e364922a65f5362f921f0b0b458222c3d160bdb071590dc28a9b16bd0fc38291c2c8e24f7050387c1c190e1e970fe385a5c7b920bf906fc998a41a65664d9f8482fe41bf21759045c9d1344c7e544d0b2f833ac19ca16d5044587bac3f49744da50095136ea02263f13768597cbf6a0ce53e60827bae09b1ec5193091434be1a16871ba582fe41bf20a0704f782c7c11720c07208a8597c15aa6d8d04cf87e5419ca1eb5189487e92db1b0c011f1485af2eb1b08ad0626556362d3a48d8b2c6c9fa464c20d6d31f8566361a420d80b4c6c200416420a8cb8c6ccfdc1c460a2305f387f9c102e0a0705838321c2d0e1f870b638371c1a8e0887118787b148519528da86883002c51b4bc9040050a3618021fc90b4e9d66417920dc91ef889bdc18420d8906d08c8ec3e71488d841a879cae11b16bd228697c346a324c2906fc57c361b8e17c7050382c1c3c8e098710c151c362eaa1e72bd86c2f6c3fb6088b0f4587c2c185662a8b186c5f2418320be93218574366f920800b686c351c160e0d070ff3944e45d5d450d85f387f9cb21b0a07058385a1c1a8e2182a886c7f241ac60a3d0567824fc18fe09370507829fc11be0ccf0f3f963d4cbea17bf06ae942d41b5e73f50f628cfdc14461f6f05f385f9c3fce081705038241c160e0c870b4382d9c1ace0d1706a38319c110e1669151c85d34a2726cf505b687ac42fba63f506385cfd656f25af5065e58fd618020d630568835045e0e1e8d061a8258c10d965f5a37a836bc3d8a33f705f387f9c102e0a0705838321c2d0e0d4704438a8e4a27232612f9a87efa8deb09793a0a5ebd6980a0ae2ad7acd10416a20aa30bdd9332411161f0b0bcd8d39c16996cf5860085b141ae20971056882ac41a8178f5b9f287f22b1eb17e520da5a3d6e0ea08e5040082af4b2ea0a9d2bba8216418b20e2f28ca9edd2aeeb0abd0b999699483697b75840082af410b21659068082204131e0a150627837c410aa0925057582a2c189617cb0bed93652b2eb687528ba82c54131e5db4a8bad2b9410020abd042c831642cb2087d048a83054189e164f042a8fe3c19d60aeb044582a2c3dd61e7b06d58246c2fb617790f5a87b54448a0853065e8252418c96875855e969942e657075855e85cccb16a16e52d3291ed2bf6b0c010b5e8d4641bf208390fec8d8a28f6b64b5295a976d2b76b0abd0b99822cc3daa16dd1487908641bfa3e86aedacaee4690a0bdb0bed87f6c11160a8b0f45830ac2eb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8bc71c5af417f20df91f3c828e414f22148b071d8a3457ed40e386e39cd94140e5f02b7b1c5cccb3d25ae90fd985c8c17465b6cbdb1c2f6c1076088b04c5831ec15c65ae90b7150d8e157a4d29045e989a464094d63ab1c85f22eac709792ab1dfcf4163a59630b8e87d7ab2c7369738b185c7410fd7163b2419058c2e3a0c7ea0b1d520ced8608e50f7282b94b6462cf72e315998e18021fc906038791c198e78f506a0859a4174217a10fea898e2b8c75ec32dd19a48a98c748630fc38211c140e0907069398ff4114e3d36a431c7b24179217890424970e41a225843060385c1c16aa0a070f8387c9c2e4e2d36add1d9f0c91526ec32a9193a8c3cea0bb511878791c128e0a0704838285c3e2e0aa70b5e8358c18921f530fb29d3b41a660b430f498248abd4716bd0fbe985c29d4756a30b8e879faad470c490fa993b0c2e3a0a7f322087b241b920d0939fe85a4c3e4a41fd3bfe5b28e3f920c490fa99ec8c19ce0ae70b738281c120e0c870fc387c5c128e09970b5387b247b920d090719859a43e4a1fd53c765ec8e18922098ad91c5f24b8462b791cec826a413d25ec333e1922a417326ec332919548e2e3a169eb291dd70cb246171d0bdf5648e924669238b8e8317a9247171d053f831243ea66b9d2e56837243f7e1f8704238b65c3dba0a07048385a4c3e7a70fd04638317413a20b55068487ba2b84717c937e1826a418560e2b06958222c3d160b8b0bdd824ec2df60ae30b719bb84ff870abd128285ccadf8709e92f61922a48f8667c38b8e824da8f876ec33ae19aa0c2e3a17bf062f85a7c1ba20b990b6283124b95a6a493a2c5d70e2d7a1f330ff18204c3efa1e5f06cf97d74e9da0c492e569d162838717a3068682ab2bd87171d046f5bb0e2e3a093ea761c5c743f7d76c3840085f24157a3f7938c192a0c13527b43044e93d0c98861f3d060c95e843d16168b04e582eac13361f5b0b6d824ec15f20cf92a308590c1b7216b906c082f047082081ea7a1d879417aa09dd25849de24f4857b43855e85ccc6a6e63433e90822ccb7056343840082af43d7a6849044587c2c2f360b4d28a1838f4988661e505ea9e90ce2870ba305715450e3e7a3205285e8228c3d164cc905d582be419f216c106dc83602f4870abd0bdd821ecc222088b0f4582e8c2ff60bab06058290c19f14c438b99822cc2ee608f322568af242dc5584386008d8043f9148438f239fe0c140e0ad10b43835c2ff070c010f238351c140e0b070b438341c12e216b106a056e0e17aa09dd3d08879f4be222959051d50e0e1212394ebec1c2be419f216d9056c8eba2eb071fc90b4387a1c140e09070f238249c4c921668b8c1c5ccc8bfa34b9057c8222c19b217bb342482b8c2dc6344106519d0c43fe666a0b541c5c743edd4a838615834ac11160b8b0bdd85bec15c66abd0b715320e2d8a1ed106425520e2e3a0aceb241c5f2410521e692b3e823943dca0ae50b8e831fc159e0a0f238157c0e2d7a1f3305f387a5c3dfa09930f3951c0e18021fc90b5e9e80c15ea1ef5051b85d7c2d7e0bbf054f8217c18921f53048e8339c15ce16e705038241c190e1f870f8b8251c132e16a70b3488c3c7b921fd50f64838cc3e4a0b64bd01c79fcd806169eb501c2ed4461e094706a38241c160e0aa7059388e7ad80708df35fe87a4c2d260a7f049b8317c83fa1f5306249c3f4140e1f87050b9eff43d920dc90f929dff616ca0aa704838381cb8717bfd8b5e8358cc3f96bfd849b829fce7fb0c5f0fa993bf2c7fb1f33060387a5c9afa5c39398c85d5448f62d96b2fec5e6c169945fd84d582eac11161e8b051d87dec10f62ad8b0fec79d4c9f941fd8fe487ccc3faa08351dc753bf6e9da2d97257e8281c3e2e0e33063a83124c1f94afd860087f24180e1e47065394a342cd21fd505c487d948ce26d7cb27ec8c3c84b2094704918241c16863f06b87ec7f249b5a1f32b07ec30045b2e74ed06e4919c486fa0a070f8b838cc2f6a16751ee48ec8c1b2e1f650583826845bdd437d86008301cf1ea6d7d84d0835029afb1fc90f238349c2cd2230f0be285e245e9e16a4a4bec389c124e0a0704838791c3d0e44b4af3ec2af42d461e7d1ec482aeaacfb3f790f2488dac2f920abd0b99838f4977a08b30bf98202c15c617bb0fdd821ec18f6088b054587a2c1316175b1a5c82aac15b6167b05d582c6c2eda0af90f5a821541ad21f1d2dde8340c1206081caddecf9bc1926081ca5dec2af4c3ca6d8934248222c3e160c2b060d87b6c3ef671bd05718210c19f20bab0f458346c897971bd8fdd821ec18f60a8b0f458262c2e560bab058d82be419f217330fd9879549e116abd855e85ccc13566849057c8280ca97a08b30ff985fccbe225508aa5ec5ccce5121fb2a25ec28ec628a48bd260287cf2917b17c92e0285ccaa17b17c9190283064af417f3d840082af4d67a0859062c8253c179e08f93d9eda3b4b0b95b3d8fea82c62d67b5ced0b8a91d742d3a713cb19ec30043f9217e70ff38205c120e0b07064382b1c1a8e08870b34835043faa7600b89edb8f43d3a1fcf06ef822fc1bfe765cb71ed98f41abe09df041f9a272cc7b1fc90b5e87ccccfda1ee5057292f742f3a1f9d0b5b820bc197e1eff0bff87a7c14be1f5306248387419ce0ae70b738281c120e0c870fc387c5c1c0e17e70b5390b743cea0bb507199a1643eca1e933ea052f76180216bd06b19477412b20b590ba7828bc165e177d067e8293c3c9e1f53062485d94194e615d0553547763f921f333e6e96d74132a0d950beb85d7c2f3e78ed06248329c154e0a07048387e1c1c0e0b99216ed70e41b917cdd8b5e87ccc1ac60afd0ff18204c14e61fb706be87df41b3e74ed2fae9d164aa720923271c8285abebb0a470b2387c1c190e09170b4b985c28ebb0df70b87941a2b6bb0c010b5e8358cecba0af50f7a8357c117e16bf05be823f4cfda1ee5057282a7c10be1f5306248247419ce0ae730aec281c120e0a170f8b8265c12467258bb2ec7924a8ba3c2105ed87f6c1076) (ReplayFast.packedGroup 6 0x84906a082424184216690f2382d1c670e0a070f8385a1c1c4e16670f738299c64c21f4d3db85ab2e15867df8a565c5c64116a0ab516ec830ac1c560d2b044587a2c17160cab04d5833ac2d3617bb0b45824ec2df64f4b056182b8c2dc67fc3362587cba9e97674b18a28f264e671674bb125859bc175e17af0637835b4ba964b3931a5c2b8c2dc67fc30f975752e2e2a6b592aa59cce473b1554b855e85cbc1ba216c5399c836bc1ae20ae30b7185c742d0e098718d08281c160e1e9706238325c7b920bc90599827c41426172505018dabac4973c99057185b8cff866c4bba259d7c4103d744b855e82be480923bb8a225c5e24b085784b8b2a91062b0970c7b158c8ee4a909763390be18270c13ba7430a025dfc2c3ede0c7f053f8283c127e1e7f05678237c126e1ec5058a9b434871651390b4e89bb28717374b30455f62ef8a633f6aec5c7dbc18fe0a7f0507824fc3cfe0acf046f824dc2d8a7f0b058a8cfdc14466d0d05f387f9c102e0a0705838321c2d0e0e2706138221c100a513936458e60c2f7e1fbf1b258889c5f156c8b8be487f241aba2cf704d487efc13d216690faa9320c4fb616b11aa45822e661e3e8534f15fc2e1b5e5f0b9e829558ade171733398598c2c158624390bdd8222c3ef61fb30631938cae6170c9d36dc951cac617089d3cf9978cc14ba08010be482af42e6664e91bfc8338c4872716506318298c5fb21fb306e185ff42f860bfd0ffe87dec11f60cfb0b7d8222c15161e8b05c58592c14d60cdb05ed87e2c13d60a9b04ed825ec3eb6093b0695822f410a6176d04d49a9a4111a1fed0bf485fc43fe21f5106c085c14110a0b851a2687a84ede60861063f829fc141e09370f3f8237ce67217bf0fdf8317c2d3e093f056790c4af3e717c90b9987c8c5fb240b33379827541baa1fb30b7d82e2c1a564cd2bb79c3054162a0caeb379c2af4b2e67cf3045e9786417b62b790f3e8222c83aa4f72be79dd3cc73b20ae32dd98e48ae9e70801055e93dccb76616dd0515838ac15161e8b06a5835ac12761e7d05c19e5cc12894f73840082af42e661fb33a18823ec15f616fb06c182e0c1516098b05c58352c1ad60d5b0ffd8316c1a5609453e699e5ce1c421f30acb9c5f24157a17330414929cc11160bdb0bdd822f44872081904ee87ecce86208fb05c182a2c1ad60944a539c2af42e660a3b0fbd85fec640a1e7d0fd9822f484322b78aa39d93a448716473844588b2288e7173305ed820ec1116098b0fbd831ec97661fb2a039c2f6c3fb6083b044587a2c13161f0b0fe58332c400a6bd2add9c5f2413ba4cd2a5d9c5d1418c60ae2a9d9c389c124e0a0704838301c17ce0bc7289c97ed2ab676d0d151c596ce3e8a6818a2d9c5ccc11660df3057187d8c3e8a16a2a8d9c37d4189961b38be482af42e661f0b064585a2c11160a8b0f4585a6c17b60abb0bdd82a6c1c560cfb065e822f43ec617730fd9827742dba09a906ae85a8c3d7a0c033459da634189948b3840082af416ea17750626502ce89a608e5065a824d42e6a0de50bf2827942dca4633399982b0c9c654b3384ae887f2e6677d3305af8237cec665532be99c2ec4aa660c7f2a9985a7496a95533b2748ea14661e2bb905718222c2c960a6b0b4d8abacda266c1936dc578ce2f9208293266538cec9d20ae2bb19d7ca43d860bc33e89518ce157a0bdb0fed820ec11161e8b04c5830ac12d6179b04ad828ec2ff6099b065d831ec15c60ce30561837f4c0661fbd36898308ac0670801055e9df4c18b20a59052287e3aefa70abd36dc879f42d060d833e699f74ad7a708010be49a7e4abf2087120fc826a2fba7093f0f3f829fc159e08df0507831fc126e73390b4f8317c3f7e1ec50fa985af495a6513906038341c110e0a0705838321c3e2e0d97040b8f724b1514ad3b8469e38c2f7e40e304f98b4b2f9a717c93a6987b7499a764cd04d45d34e155a42191bde8353289a778133ec9838fc199e6f9330695c34e2e8a1f8ea869c37543d6960d3849f879fc14fe0acf06678237c141e0c7f049b87efce8a60daf0f62820043e660b153d868ea146ff2330f045e8222c2f7e0bcb356682b2419924d630ff885fc44efe169f06c0827cc15120c5f0fa99f14c67ee4313289c8301c1a0e0a07058387c5c1b2e3dc90f3985a4c14657c53840b91434190e0887289c5d14ea7264f932f0c5914e2e660bdb0fed8222c3d161f7b0bbd87ecc17e60bd2a029c23346c961fd11da15be4ef61a3e84a7c9c2314a7263f79051d824ec11161e8b05e5838ac9ac57393985082f4aa727097904628f264aac57d93840098a4c18560a2b07158222c15161e8b05e585a6c17b60a9b0b4582b2419926d13065e91a4cdb72094d0f268370415420d80a349c2004157a0881043e8fa14151a09ed052658a4e10020abd2b099b44cba260c59052c9fc4cf1265892a249c231488257893a1548cbe2b12717c904d49ab342fd2088b06649b2a43f957f13845e990c417b61fdb044587a2c12d61fcb056482fc42f9209a93186837a41a8a1f8ea189c7b14e1197d138662973e2ba2765133b095b44e10020abd05ba85dd414996513855e85cccdb72094d057187d8c3e8a0c033d86832f49ac61ecd0bb997fc42f957613bd86822f2ac27099b06cd87a2c13161fdb041597f8a942775f132095c84e138a17a4a909db5c41ba21eb104029610c5a321f5526418268c2e7164138f369104e10467562bc09c5eec10f60c7b044587a2c13160c2b0fe5820ecbfc74d63045e5bf8e104675f13a165df8e1bf26d8d05fc59f8e180e590d06835ef8e3d1616eaadf1d8a34abf16be38b438dd2ce7c70a0705f38cfdac7c708010be482af42d020c910548879f4e19217b0b2f1c2af42e7e3c21184c879f2d3c739830fdf5278e2f92095d06ae9878ee86209dd04d45fb8e1356169b32165bb8e1b1675f0a771c2a647e6e55632b388386a8dc73f372ab18386cd5c73def3af852b8e1116169b2d0e54b8e100616e2b171c30042d7a1e4706a38281c160e0dc7068387f9c9c2a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55e905715ac1e2cba7cd5065e5cc1e2eb6176ca983c20041b0208b10fa082b0410e16d07840085ccc2cba0cbd148182f6c2fb61fdb0b7182b8c11160a8b0f4582c8c1ae60a3b044d82b6c1336456906f687d0414197a078b99913ec11161f7b3a0385974197a29030bed85b8c15160d7318a75d01ef00e0c7b14818262cf8517807855e85b8c15c646290bed9202415160c03040191072bff708010be49af6c2ee21f710478833c43e1e0a8f048087c0418520d290607835dc2e3a673b0b8c8326415320b35045a82ad42d8a1715237d82974ba363a4f0b9e8336c15b6088b054587b6c14761f7b0fdd926ea8df7173307078374489f6088b0fbd983ec2fb6083b05458262c15b60c7b0b719b9ece1f61fb2a27dc5ccc19b617bb3e1d85b8ce1f7165d06b985fb2c1f7173304a587eac12d60c9b0bcd8256c3db60a3b0f3d87dec2ff617f906a694aecc8f61fb3273d9b9ec10f61e8b05258266c17c2717b251d85b747b1e0c0b17fb85cc2e2f70abd043182e8c3cfa698d0bfa83132dcf74bb30bbb539ee157a627b0f4587aec10f616e3057185a8c634217f504019d102c4f70abd04cd825343c9a17f50f3e8590ce9521776b23dc2af42e6608b30b2e85cf4a37649bb0fdd821ec15161e8b055582bac15b60a4b05d58ecdc17da17ed047b85fd414260d550f3e82f646eee4dbb2f5d887dc3ced4dbb855e82f84171a33e90fbc85cc410861ead06ee526ee15c671bb98a293012a37708610f88879dcba765ebb8fdd821ec15161e8b055582bac15b60bab1d9b82fb415f217f51f3754aee6b5208f706aa992ec2cba0e130bf685f4c43920adab25dc5ccc3f6609f3245d93d24b87148bb8f999d164af321f870423879cc140e090706d18209c124e3f4eb39dde0eca4761e773a9d82f6c1076088b04c5828ec3ef60c7b2e9dc5b8c15c67fc30bbb5d4ee2e660cbd045e85974f876088b04a587eac12d61f7b0bfc8f43c8c521fb3057187eec14f60a8b05c58792c15960cd110ac928ee3e6235830bbb548ee158a0d150f88955aaf8770abd066d82aec2f7616e30b518200c18061fecbc1dc2974ba360cbcb41dd44e4110e0c87040b8cfdc4bd9403b8f4585a2cdfc55fdb8bdd824ec2df63144bbedc5c748db669ab11f798a32f7b737f92e8691b6ad7b74edb16ec8b1f418560e2b06958222c3d160b8b0bdd824ec2df616e318a29ff0c2e2a41db256587b143e22506b0f375076e157a61c90b9957b6e3f0e73e331a653b6ed5b608613ab19c4648db7171d3dd5934a4d3556adbac6d87dbc2e3a7bab34d582f6c1076088b04c5828ec3ef60c7b0b7182b8cff861e6eac6dd69ac14fe1e7f26b585c542d8a7f5aa06ddc0ac2dc57f5bbd8d85efc17320c010b5e87cccea026b9b222d85e2410926c01232d8791c1a8e0b470ba38281c160e1f07064382e1c1c4e0b170f8b8341c144e0b972435835047b920c211e9e823543ce609530699838cc2e060d92a32dc30043f92766b0b3487d542fa2090906a08301c1a0e0a07058385b1c1c4e0c2731158f4f288b71fc906e487e1c188e0a0705838791c3d2e098705d38f724f736097523cd859a42fa26a48a3cdd0a6c3f917b9b8fe491a6c3e656b9b8fe487ccc17921f8704238311c140e090705838301c3c8e0d27043387a5c118e092704538799c13ce171704c382e9c7b9239830fdf87d34a056649b254d91a6e136a08d50faa9cb646b3d4a9b8fe4825d4f9361669214dc24646c957c9b8be887ba418ba175d0f9e82b74509d649b860087f242d7a17890424831242cd20d410be287d542fa21ee923b89d3c42eba1efd06c982d4c5b2d7b1b84668297459ee1fbf05cc9746cc6371f3d056e9d404e2355d1b855e85ccc17b6083b04458262c14761f7b063d85b8cc3920ae2b88dc3004b9d6401b05e487e1c108e0c4705038241c160e0c07041385d9c19ce092704f38261c3eda541b0f5885e2418e20a1d056887a341a81541b8fe487ccc147a16690faa87b44615e08050fae85bcc5a31401ba7f585e2410926c0120f553fae180216bd051e837246b3e1f870423826d42f6a0a0704838301c2ece0ce7131b8a13c13ce17970fb682d4c143a1efd0f4682a4c3d460d410f798242411b941eb860087f242f1208493b35859a43eaa090906a08301c1a0e0a07058385b1c1c4e0c2731158201499055ceb860087ccc3c8e094706a382d1c2e8e484305038241c160e1f07064385a1c3f0e0e2705738341c3ece0a2705cb8372417921f6d0424835043f820c21063882eb4100a0c1d06428254c5bbd4d6b868a82b14aad7416b1cd788c3a8ad70cbd148182f6c2dc60ae30445828ec3ef66f62a0b5ce6bcfcd7474d31a6837241792766b860087f242f120849137693802b4d7171d39d59eeacd3560bdb041d940ac1116098b051d87dec18f616e305719ff0c9f560d150f62941aa90d717d105e885c22a0d70b99068f85c7cd7c60c1f19308287a9f5753ab0b3782e642d8a171535d55eeae14ba290339e45aeae175e0dd121d55ceae12f24c2aa9d5c29fc98560c6ea1d5df2ac1b5e171d34d582f6c1076088b04c5828ec3ef60c7b31a55a6ae157a08bd065e859743cba436319028222c2d360abb0bdd85b8c15c616a3231487af4180608fb062682a2c115a0a9b34c65f2ae180255633a159a9241b920bc93e15944ace8b20c490bc4821242d3e69712a95835b43f7e7b2b06a08301cf4920a070fe885a1c18e17b2b8fe482d04121216690f238281c2d0e0c7117c58889c2cba0c553aa487cf2aa570c010fe4835c47282168706a08281c12122b0ea895c20eca056098b0fdf831ec1ada326133f185b8c90861e8706919d664120e1ec7311585e24eb05622b86009df2c2d797c2b860087f244dda79caa615d558ce857171d250987c2c2d1661b3044587a2c17b655e8b815dff0c15c5502b85ed820ec1116098b051d87dec18f63144bbe5c220c18421738b3e5c2b0c9796733906d785c7487d14bcb860087f2410460a7f0f3f87dbc2e2a16c506e889bb4d4920dc905e49e72e2f12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165d04458ee8c1936179b04ad87dec2ff61fe906a687ecc10c60c0b05568310c9c0942b786b88261c160e0c4705e4837241092552ab25bc30043d8a5edb19fb82f241b9226ed21c1542de59ee0aa31a2082974f07617bb0fdd9955c3e7957378567994dace6f16e30f9185b8c15c60ca3043185e8ce8615337aa9b85f22c66f1fc90f2385d9c19ce16690fb69b8daea6f0b8904b2554def1ae3d82b29bc24dc141e7937863f904dab26f1f8905c49610a926f0b870fc385c2417916137931882b8a826f08df05cc824fcec6d6e37868c85e2414397637840085f243f9256970f3f829fcb6ae17bf0b8a9855cea02585706b687efca05633f706d79d58ccfae1f872d4b8281c73b23f850f2398f5c2cd27f9704f485e241b0209a904a882954b5ad67d786e49d164189248170b4f9a5c416826a17276d58f5e2f921fc90b5e8791c2ece0ce70f4b859a413d2178906e48211cb52e09071cec85e5c13521e5d0f9e82b744c6e09430f7e8cb8c16060c7106169135ab5af08010b99836bceac61f410f2e87cf419d20add0b6e82cac509e088b04b988c0a89af3dc93fab5e35e157a0cbd2c2582d742dc60ae3111387c8c7bc17f578f2e87db43e7a0add070e9ed94509e1fd304da87bcab6af17c92e8d8b3dc9db6783b052e82a8c688270170f9e85eec3f76082932abc222c151632050bcd8596c13f6165505a68c8dac2af17bf0b8a9615cd72e1fc905a085b441ae20a710f6285b141b5e1f6f3ab19ba5cff2e1fbf0f58859a43c8e0a070fc383724e8b20c490b4f9a5c4d42d58578fe485a1c130e0a0705838791c188e2844bfcbc5b143ede081f121c8298c2f76088b0bcd8256cb72f0d4d11bb5ae5e180217c90fe49205c1b921f87062396a5c140e0b0715bc8e764180e1e4704c3835042cd2234104f482ac41b6a09a93db282b7446d56e978400836044b1217e0ab4bc29fc3cfe17153a809ca5ab52f1f6f0b6283744d4917297a76d8ade473b217c90fe485af495b2263f0b4f8317c19ca1f95338b87bf4670e0b530b34827a42f1209a906e4879743f0e1f3d050382b744c6d67178b5e825f413fa5d1706d787b147e125edb137b90c5e1b920e39240b5745e10020abd3ab187d64b7ce6a1704dc82d043e821e7d240b828ec1b92088b127b833ac14261724b70bc2af42e661e7d3a1898db414754617870a82d54a3920bc8b50bc20047f0a598d2df35485eb7ce09b933f35085e18020d412c218381c3d6217dd102d5505e180216bd0f4685a346291581784309d58ce231481784249112ae02f17c91cec8d104154609a90bdd8357416a2088b32fe93322cfcf45fd0fac89d3c97cd5be7a2fe87d643ef14be784008d10415461f590fca8c3a43f7617411d8c5379e113a46e6baf3c7c2c2d160d8b044587a2c17167f86b4f3c7c2c2d160d8b044587a2c171617bb2f73c33ec167616e320ed82b8aadcf0e1b11bc82c6a8dcf7b3d3c1d9b59c56f239d9065e822f47f0a636725b3829fc86ce6b67050787b14126e093f0567831fc11be1e7f0bdf87efc162a7c5319fb93d9c2d3a683aa7b3d9f8cbe1a4115062f8207c2dca70a937855ad9e88ce7366a5b3c8014a85173678f9785974de156367ae86984e286cf17c90f6e9819c13516d67bded87dbc159e766735148dfe42dc60ae30fbb87e8c82ce0cbd0b2e9e19a82cf0abd05ed911cc11160b231ed45d99eccce1f4f39935999ec8ce1e5739935e99e2d7a16710b438261c140e0b0704b382f9c2f8e33f706fc8b12c2e8608c30fd65919e2d8a7da6a233cd214be157867865e918a42df60b8b06959762c809560678be4820a43cd2510d2f195be9e17b62b4f20395de9e17b617bb2dd3832f28f4f6be32ad98c982b74f17330b7182b8c2ee65ea6a9d3daf8cab6632610fdf5f69e10020abd39938216418b20a5906a785f3c185e092f0b6796c9cf54e0979359c82e64fd4f39af235357a9e86921733045985fcc901208bcb353c8c3c8d4f169d3f355ea9e131e7f3d0fbc82184126a1ee505728313c2c9e0d550f9982e641ba21f8f16888298c139e32610b4387a1c1b0e0a07048387c1c104e1e97049385e9c100a3dc90f42825d41b46488cad93c23941a2a1f7904c75cc9e2d3a5526a993c7f243e6609b50faa823542cd21e73041e8342aaa4f0c010fe49309c8f8e099106c882e442f0217a90fab85c549c4e0861236d824da9c4f6a290b718348c173216c5063887a1c130e0907058385e1c124e0c470f4282f241aaa1708a613c30043f920e4104a082bc42de20c6905348223c3d1e0b770b8a95f1c139277c704bb9ceac141d77c7856297b6aaf8f0861236d8283a8f8f41c73463820bc197e1eff0bff85bbc12fe17152ae3821848db60c7ea6e3da8a4898e0ae2aae3c2e642d8a0dd1063f9ceacd356086f28159af8cf18e1f7ea0e3c7f243e661e9505ca85d3c2ebe17df051f82b7c1ade1715351485b8c1a4616c506e887a1411be0e2739d58281c2d5e0be719fb94eca898f77db3bc35e31e1ada0d70ac63c7c442d5d68c7860085af4928e0cf50b7a834fc2ede5947056287c44127e0b9906e89f51a8e8f0d710f438241c3cce0e2d05168348c18ba29030b715f51ed45269ab0b71940ac1a460b3f06b6835c487e20e2caca3c26bce756093ea4a3c30042d7a6bdb0f2c825641ab21ecf0bc79411c2e2a1fc905cc85b141ba248470b7c8371c178e17c70fe38281c120e0b070f838791c124e098705238d92c190a0dc9070c90822908f0d8f39d582b3aa08f08613ab19011e3e220d8ebfc3c5eec19f60b3b18a253e1e138a2cb6bbc3df21c2f9217330b2e87974830e46290fd982f6c1076502b223985fcc3fe6088b04c59f3543e16094b061587cac19967a0704d498fa41432083129835061e100217c90fbd85bec11160b8b0b2585d2c17b60d2b045e97ca4fe0e09a93d03820643e822298be43db21cc10e7a06b643d821c197a290305ed85f6c2dc6088b054587dec15b66d07323494022c10f6b073e6a9fc1e197a08bd0f2e8c8142eda088b0fad85eec3d16) (ReplayFast.packedGroup 6 0x1ecf0b369ceacae6d4f9f86b68e6a2ef3f2dd90615838ac1a56088b0f4582e2c2f76093b0b7d9a67cae3e178f3ccf87b3cb63e0dd11e1c8348c8e3e16e2bccfc59b4f65e2c7cb4cfc7f241b52619f338f85e3ac33f1f330f6898c7c3eaa17b506428389c124e0a07048387a9c108e089706998282cb9de0dc90f32828d2f93f0a6d3af39a27c5bb20c2b0715834ac11161e8b05c597f6ad13f4a1305675227e2d8a771f0bc75427e3d6a16552a8f5027e3f921f33369782e24771d4f1f865c9efbaee3f7b1f2b8fcb764ce3f39d9238fc79b4159d7b1fb79782b3ab63f1fc90713925f4140e1eb1158758c7e3eaa4c8307139a744124d6d1f8b8a82e64c75e791eaa8fc33641c0a2fd904715e47e3c9262ef2e77987bcd0de1f19059a822d45bb20c2b0515838ac1256088b054587a2c131609ab0535833ac1a960d6b0b4587dac18d6441f2a578293cc95e178f0faa971ba883f77ef0fe2992bc926e17f905039aabc3c9e084f065c8978419f2527706225dfbe149e45af0f279a5bcf7df0c2b0515838ac11160a8b0f45826ac13d6168b0fb58271492dd4def840087dec19f663e5044587a2c141209ab0b459b322e3df176b0f759c84ac3df0a9904b69d58c480a1f0b0b458362c11161e8b05c585eec19f60b3b057185b8cff86084eb177c3354136a70ef2e77c2184ee5e0acf16ec879b42e3a0c2b07158222c3d16168b3f715c3be1762686f045a8b76418560a2b0715824ac1a56088b054587a2c13160b8b04d5829ac19d60d6b04f585a2c3ed60c6b0b7d971bcbcde1fc53157827143c9e496f34b7c32e4109d496f8400833e4425e17a53af882484dd2d5e6f8fe485ccc149e493732578281c2ff21e472dd7859a412e61fd50fd98793c109e0cb91f0e571be1ac654af0527992bc2f1e4c8304938241c1c2e0922b437d1ebc159d486f870d8246c1a36088b054587a2c3e161fab0bb5859ac15d60bab325751ebe3cda6f2f39d556ebe3f921f330f2387a5cc6921668b1d7c2ad43dca0ae505278793cee5e54af22d7996be136a62aea2d7c7f243e666aaf050387e1c3e4e0dc905c4859a4128e174704838321c154e0b9706b287f4c1aa6470d05525aabe3f921e4706539d4dc2cd162af8fe487f5483fa16690b498791cd8520aa4aa57c34248c2d64af840087d643ef2274f057c836043e8217413d07834141b8a0cb90ffc5bcbe3cda3f8525095dcbe10c26413056759cbe15aa0cb911cc5ecbe83b616e2ad97cf2641bca7453059d893a47a09632f8f368378489257d2f8b3f879b4fad96d2f85858354c1a65752f8bee9ed92aa5f310f0b99594be10461eaf058a978bce85e7e2f371782dbc158a234b33535f8be2e8a17eeaf17c5c74cf9d6e2fba1785a742e3a4ad9246c8327c4c7e1f9f0bf782b544c1e0e1b0b8d8222c17160c3b065e886141179742f8b4e9ab2aa85f0c010b5e91534fcd60bc906e48791c128e338704248281c120e097d06a08371c138e0c211a4c59f3e15323482a3e7c5f24d5ee75011f8493fdc989e0ac323279973c3e1e0a8f0614834a4c672624f0f3b5973ee39e092f0f3f82bfc7c9e60c924a75c73edd9e66cf0fdf823fc1046624f0bd75bb3e185e0ccf04119893c131d66cfb567829fc8eee60c939bb5ab3ee59e624f25655cb3e929e1733131f9a56418be169f0fca9fd3c919e1fb30651859743e262a7711c18338a919f1f7b04458386cc19f260f056a8207afe9f16dd043187b544c1e0e1b04458326c2f36095b0bfd8353484324e04b9a7c5cccb29e5d4f045e8d814f29d5d4f8b9982f6c5a72088b0fbd85fecb76a1fb2bca7d363c2f91594f86518597460ed494f8b9985c747c9e0a3b049d9786411161e8b0b6e82f6c19f62d430fd95193e2f921eb705db828a41652633906ab9893ec96e7e6b2f6d82fe4862e3386a627c20042f92484f054083244152216910f489f5da909f0801055e9963c10b20a59043b8273cef1e369723c75de3e116a2dd935bb8f8c28f1f17c90b999a8a42dc60ae32dbb8328c10c61fb30fbd8222c17b64d8f865e822f43cba3298b2c7c20042f9239d91fc28ade4c81e17710fb8823c419e21f0f05478243cce6e17bb0fdd8222c15161eeb051d87dec15d60adb060785c74981e0b35045a82ad418021fc92d078cfdc3cee7a0f047b95e64e8b23dc90fc38211c188e0a07048382c1c180e1e47065387e9c2ece08c704c382e9c3eda710f0b349e43c18e216d106a09943c15ee388f0fd09b28aca1f17a5065c85ddaf21f16bd055898cdc1a860d8cb887c7ccc13a20b55068487ba412ea0c5d0bae85fb43ce60a13041a9318af41f1f5904925683e157a6959131f823dc15ee0b25043285e9411260a430f3e5303e197a08bd0b2e8f43ac81f2dd934079803cdfee0afeb407c7f24826e0da90f349b1dac01f4a132ffb9bfdc11fd5ff7adfb9bfde2e3a5336a7fbc7f241ada32612c2b836a413a242b6adfbc20042f920abd0b5e85c74197a08bd3514859743cba16e30571826a4640a1f2322e4827a4111616830fc185a6c3dfa0c4d0ffa83604144227e9215b835b42f5e64b7137b838e4b0856af78fe48375c13ee0d4f0fd4993dc73b22dd93c9b85c74d452243905f7593de2f921733046f8f93c2e3a0a3b049d9786411161e8b05ed838ac19f62dd9065e859743cba3404a3bbc2afc7c9e0a7eadbbc5b8cd6ef0ca3134b52ddeeb1a08bcb9bbc2b0c10460c6f27cc8c5d2faef1737339b85eec3f76088b05458f63c2cd60ca30b2a87c12d2ef75e72761525de18fe727720bb85c74e64d41778b8e9a8a44872091eb73bc7d4c18920dc9070e8b3ac3f0d46778b458362cfd921e8b05c597b9ae4ef171d3dd5549def2e60800b13bc295444f142778be4942dc10527016b63bc5f2456f239d904d495b9c159e1715285b829fc127e1e7f3a80992dc1b5e59b70fdf8207c487209d50bdd8222c3ef663b70f5a87b9415ca169f35ce8317ac76f17330f9987e542caa169f0fd983424af326b9d04f99016498c559b78be482af42e6667371efb87b742f76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb063d8222c1516098b064d828ec3ef617fb056d820ec3f660bed38bda1d04981e0a8cc260c59742e260b230bf685b8c4c620adad460c5ccc116a08f3065e7c3061a1a0ddcd860c5e8c9809d0c18b9985a6c1336088b0f4587f6c10f616e35ba085dcc2e79ef4185ed8276c127616fb24dd85cf36e831edb051d87dec9375e741868182f841299c741ec40837730e830b35049e8302b7683099b345976d061be617833a187ad0611161e8b0f859bf8b16831ec559a07cd06ebe2642cd9a0c7c441a2a3fc8c9a0c2e649fede341851d82cec11160b8b06c59fb8b7a830e1b068d994a41635ed418bdd913ec15c667377aa0d18a411f6d54185458276c9809e5418546831334a830abd44c0b0504196a0ae30b719ed8c8ad65ae934d58222c3e46169b06bd917242f061f8365c070507e70208bd2f0c82f6c2fb61fdb044582a2c3d161f7b0b5d85ded6b01d641840082af42e66ab810f9aa9104117a5e1905ed85f6c3fb6088b054587a2c3e16179b04ad85d6c15b6099b06a685db483868f810f3e87eccaa5e17f5043182c34129a1f6306c08200c3e821fecd220c20042e6616dd0f6e87eccfa9a75710b2ea3e04197a17a3068682f6c3c9a0c4d044587fd42f36095b2dcb836037f031f7b0b7d8222c17160bdb06959e53b1f030abd0b2e832f417b617db044582a2c2eb60a3b056d827ec2eda1e7d32348ab1357036737399372e06189a1eed04e97ce07c7020cbd0feda9404c8a5e381855e85ccc2cba1e5d19028222c2d360d7b0be982f4c1a261eed05f9aa6036b03173339c985f4c1c260d1322d987ecb0b030d75041b87fdc3e9e96810ba287fbb5303743106218313313030801052e837d4197a0bdb0bed87f6c11160a8b0f4587c2c2eb60adb04cd85db417da0c4d04a687d0416420d80cb40c5a758d021e6d049f71a073902c281049f85f243d863e4f05e1828ec1276088b0f4582f6c1c56171d065ebe4041179c28196ec838ac3d16093b1f27824fb3903bb0174408b76458fa0c2b0715834ac11161e8b05c585eec127616fb0b719ff0c3fddd8818bd1834343d59e881c4408ade4dd865526c440ec2042cba8080d840c5ccdde021fb30fbd8222c2f76ff00c040dbb0c1979ff01849f85c74d35624390ff77bc062e669701044585eec15c617f33761822f32e030a3b0fbd824fd8e03171d34d59a8a455b1bb01d0809c9dc127d9b0185ee8254c1839ab018b8e9e0eb96031fc9060795cdc1b520ba90fd4821a43cd20999363b82b3c127e6bdaee80c228c12ba4cc8f680c2664d8edad018f6d828ec3ef671bafa80c5a8cbcfa43490b5d82e8cc26da5018f458384c2ef617d2fc80c79742cba61e2ec80c2af42d8a096f06f78cfa512031e7d0f91833647c61d101a93b833e322030cbd24f1822f34203fe0116ec704063f660bd504d47f80618560e2b06958222c3d160b8b0bdd824ec2df6799edb00c5af4168609430fb27980619b21f230fbc8238c170a0b04dd00c22dc1a1e3c2105ed87f6c1876088b0f4582e2c3e1617eb0b8d9284cb831c2018b4e9bbfc17921f530b249910338030abd0fd187e142f0a1e7d066c82c1467521f78ca00c3424161259370b4e837243f0e0a073331760062f921733056a832e49e3e4bff044587c2c12d6176b0f7587dece3de09c524b782eac3d160d1b0f5a829542caa09a90fd9837a418c60944a5ffc26ac1c3617bb284f87de287ff1ee5057285a7c18be41ff0f238281c2d0e1f8728ff827442da259370b4e83722a3ff0a710f589bbfa83ff1fc93b7f836a4ddff169d35ce53bfe163a6b9cbb7fc7f242cd21eb105c485a741b921f8705039d4bae5ff67e3228697c3464c2168704c38281c160e1e47062385a74180275992946837241792169f062f833949efe0daf19fb8a7846a314f7f84bc946faeeff166d2e8d909daceff0c050b6297afc1b5e467f0f7285a7c86fe76bf0bdf50dfecfc60dd122868c9841ada16870f438261c1b0e484305038241c160e1f0704138349c182e1e9704938229c188e17a71ee49defceb31467fb59f831b42cda48430bdf8e60ccfc60dd1228685a1c3d0e098706c38281c120e0b070f838209c1a4e0c170f4b8249c114e0c470bd38f724a37e77bf2b5f85a7aef7f0c010b5e87ccc1aaa09751e9e824e41a720d410f7e82634937e4f3f068485f142d4a16c90b49830cc106617a10f398382c198549bfadd78368c7e9d51bfa9469d66418be4a3f0b4f57afeda1a6be31cc19dafe2cda4d3eab5fc7f2412f2533f062f9acfc18da166d242185efc73060dd10b4387a1c1b0e0a07048387c1c104e0d270f4b8249c2f4e0bc51ee493cfc2cd21fd505c4825d411aa5868a79fc7ccc3eaa0975041a820143ce60da3168c5acfed7b60b1d3faf9cc9aa67f753f0b3697d7c9bce7563290b934fefebe6bdaba9fd1ebcd47e713f060287efc14da7327058e9af6ae27f17c90fb787efca3be0a6d339b85b549bce58171cec9612c13520b1d0f349e4dad47f17bf251fc79fca7be08613ec1826ac1b560bab044582a2c3d161fab0fbd859ac1a3667df0fb7970e414220d1106038341cffbf0a07058385a1c2d8e0e2706139484acfbf17330fac99cbc4c1e1ff90f6a996cc3f6553df993085a1c3d0e0d8705038241c3e0e1e4706638209c3d2e1f97049385e9c7b9241df37af5477e3f2a486f13075077e3f921f3306e894b7c136a08d50faa879cc2cd2083d3b00913c43cc61e53299354b7e2e661f3304ba8f4f419aa175904028207c3d0a0cb906d187de46b321e7304d587ad413e6088b062a88c0afebf0b1d3c1d57d7e8cee4a12b7afddd7c3edd4f5f8b6a8983aeebf672f040f55d7e180216bd0f2c825641ab20b59063b82d3c119e1fcf0517834bc165e1f810bbe833f4a2be0b1d0567879b48f5e0ab516ec900ec1c55515fb68f82e6484be08e5055a87b9415ca0a4f0f279dcbca95e65af35578281c3f0e1f1706e49e164813d425f8fe482ec43c921715244f9f27c1b9e779f3b979c17c1b52619f3d8f85e3ae0bf7b1f0bc79615c9f3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf91043d8ce252f21af918b9985b8c15c61f2306f99c424f8759791855e87eec10f60a8b0f458792c2cd60adb052587d442fea1fed0401b7a458241b391855e85ccde382b991057185eed3322088b0bcd828ec3ef60d4d0f3e87ecc18861f9305f987934aa5e0af704308243d0b23169d0624904b373230abd6da085ccb33230abd0bdd8222c14761e7d0621946cb632317330459ada442f76088b0f75828ec3cf684c1574877a46157a0885066cb9d035d230abd0f3e8290c2f4a0c52db48c2af42dc60ae3045182c8c2f061e7d051d8222dad41da91855e85ccd592216e305719cf241be61783414882c8c19461e7d1ec49de9b052317330fd99d0c43ef61f2304459f0eb592317330bdd831ec1116098b0fbd820ec197a08bd05f98a5d30923df11784885eec18f6290304458262ce1525ea9128c7c246157a16e305719cf242f06732715bc87c8c19466e17045e77c46157a17330f8c8b76458fa0e2b0695837cc2f061e8b05c58e48c127616fb148285b8b76230abd5690a7f843d7a17f54c88b2d852a22dd110b7182c8c3e46831176889cc9b0623502b134b8b764f29ddd118bddab584d451ed1196ec830ac1456088b054585a6c153668b2ca88d34a4129a169b0445830ac14761f7b16ecb1c03322308010be482af411220a910f488215c2cae0dd7041b832dc2e020b29530882184129a099b05cd87a2c1716087b0bd585b8c14060af968f0798462cba3ac4d308ea84417b61fdb28158222c3d160c9b04cdb95035423e8110b7182b8c6a060b230f91834dc2eae16c5760885cddb822f541045e770462e32171565907b0467b1e222718a28222c19f6169b0f45831343eb608ad0bb6822f489f6171904f885c550141e8118b9985eec10f6088b0f458326c13360c4d05468f63c1166165d546085c4c16462a76cff0c20042f920abd66b0bc7053ec2cbe1052e9746ca3660df565b085cf419221e91370b82f343f0661370b2d72f86100217c9657082244152216910f488595c1bae0837065b85c041a6efae10b9ba478410c21e4d055ebe78415c61f8318d082a341c760a8b054d7e786157a17bb043d8222c3d160c9b05d582a342c860cf968f0c7c441aad91e18b99b1b842d8a08d70bab890e42f76088b04b587dec6b061fb2e770c235c5fb20ae30bdd8222c12d61edb1ac1837738dc317154370c2e659641fae1855e8f63c444e088b0f3e85eecafd9cae1840085f24157abd6115bc8e7648bfa3f8516ec9e53de6820cbd2db69a8a418ba1e5d0b7182b8c487209a921b18348c3f0609e904308313413ea1ff506c082884109e0bef4b40a2387a1c20b99048fa4383a1c31ec50f976438618021fc9050f8307c1ada658d04c885e448e8d9f61860087f241c820941057885bc418d20a69042b8223c3d1ecb615eb0a2d8456f239d904308b76467724362e5b0e840556018b61deb0917f47f0af34104bb82c543d8a0b9941b0c5b242d3a5edadeb0fd404901216e31da79a6ab5ac32b4f16ec735862e6608b304b98597510c2a161148195ba42dc60ca378b07e5865bb20e2b069587a2c1716093b0b7d9ff0c3eedf161b9938b7641c561e8b0fad85db342c308010be48224419221e91042b8375c196e0e010b80b74041a6e96612e6a85eeb2cc316e305718348c1946175739838222c109609ab0b4d9de9c2e320c99054c85b141ba28261069d8262c11b6176cc130c7f24157a0a3d0f3e8c6842f461f8304218218417c21737062687de49f3e0d6d04fa85d643d0e75830483836a43cce09e7066e834b310c3e061042b8595c1bae083777d078186520656e90b718328d9f42088b06158b764e64defa18448832ddd741cfa185ed9de9c2e7a1f1916ec828ac1c560d2b054587a2c171609db049d85bec9375eba1c59085c643e320899064cb36843d6e2c7d16ec8a40c1c560d2b0b7187a2c1716093b0b7d9ff0c1a3dcda1840085f24157afaa153508b76419220a910f48b74042e2a0d376b508222c12b61edb051d87dec3cfad88140d0831ec1316083b60d0c37742e7981a18b9985b8c15c62ad906b985d5c2fda16c5056d82a2c3d36fb20eb50c5eec89f60ca30b7169a86185639d90445a0483f54309f171508b76452060c2b0515838ac1a56088b054587a2c1716ef40f150c20042f920c91054887a441c02dd010b8a834dc157ad0c16c5085eec18f6088b04c58256c3db60a3b041d879f58e82173cec50c5b8c15c60ca30bab85b15f642088b0b6582f6c1c12173d0fe2bfc850143169d5b907fc8610c21f11068882844b8722a5f06038341cffbe1736db90c2f24188e0b0704c393e7c2e6e0a63046b7ec8614761f7b18d08c51410c217376590c5a749fed8b21855e832f556020bdb041d8ade41116098b051d831ec3cfa0ae30fd18235ce64dad21840085f242e660b710bb887dc411e20cf104548315c18ee09f70ffb82c3c3e1e0a8f048087c0418520d294f60bb0841166165d5f10b04862d3a5ffac090c336c749e44fadf10c2af419462b7922fe859542dc60cbd0b9e85eec3f762a77054c8222c15161f130fd587b6c1476173b0f2582aac2cd60adb0f3e82fb4749eb0c10fa887c14110a1ff906ec85ae43c860b8d067c7b086157a173378e0b27042f761fbb043d831ec11160a8b0f458262c3dd60a3b0fbd85fec15560aeb056d859ec17560b1b041d879f43f66168304f982e8dd3820add1e878202c121e0865057b830543ea6cbc10b8c822d4127a17ed0b4e8312419265ffb322083724f41e1f110f3b72f06157a1eb50b4e831242f2a5ffb322087e5411eecdc106e4b570410c20dd90f268590c19f1cdc18f999d3b4461e169315c7757061b921ec92338821841a120af9319e983f43cee33f737b27a706117a0b3506057270615c62fd90bbb7c706157a17330b4d8266c11161e8b051d87dec10f61e7d38a187ecb3d830abd0f5e85fd5098286c10f4d8266c15161e8b056d821eca5c61fecc360c5ccc189a094d516085b8c15c635030f91913ec11160c9b051d87dece2f61fb2d160c5ccc2f76) (ReplayFast.packedGroup 6 0x65e305ed85f6c3fb6083b044582a2c3d16098b051d85aec13360c7b0b7182b8c3f0651b34f9885a8bd21317c90b99ba7c410c2b8090f8a82a542d2a0bd706fb82d3c1abe09df05ef820fc1c5217290b59bf024942609e10f858322d3412088b05458f86417b617bb04ed9ebd411799a09fc0482abc94260ae105bc87c2c1116164b053582aec2f761f511ab085b8bf8130aaf055ebe024c51a1f0b06458362c11160a8b05c582f6c2f7609db059d822f563e20ae2fc04c2e651681b809840082af42e664de752f89bcbc73b23f8515bc832f4117a5337062e82b74d45216e305719cf25e1222439069185dcc2fe645c90fc18210de3821fb3062687dec11f60cfb04fa8330411160a8b0f458360417d609eb0fb582884124209ed0476bb5054a8209e927c3833951be2084f42c082fbd11c18df1860087f243de2169d0b7b82e64dceda5f1b9939cf24ba3617bb1481822f41116efb0f4f8f47c48db617c9055eb07c42e65b1f1d860879f3a3e317c9055e85ccd45e2c1f18b94836cd8de217bb043d831ec11161e8b04c587b6c1476099b041d879f43c9af0c1045e71bc6157a0ae35978822f417b61fdb044587a2c1476099b2954879f365e34ae3055e87b6c147628d8d178c5ccc56f20cbd351485b8c2ee644ed21b17b3c62f920abd0b9987af572e26f6d3ab18f084197a08bd407887c8dd26216e30b4a85eec3f76087b27e48222c15161e8b25998792c2cd6099b72388253301e317c9055e85ccc8db61f15054a85a5417ae0df705a78357c13be0bdf041f838a42e5216b306d9825bc155e0ac576b885b8c15c60c0304a685a6c1336088b0f4587c2c3db608cb06ee832b4b7c60b9959a07b5c6100217bb043d8222c3d161f0b0f6d8266c3c9a094d06ee82c34101a0d80dcb8c5ccc10c2c1710f8a8377dc2e2732739e49746c74062d031b81785c63e466a290b71705c62f9217335c3887c8c2dc617bb0fdd821ec18f6088b054587a2c13161f0b06158326c3c96166b04cd820ec9426628d1e10832f4117af871663882a542d2a0bd706fb82d3c13be0bdf041f838a42e5216b3055787b14c1c5cc718be482af4a66e4b3334c683135c8e30d030406822143ed21f50fc38c357d2d01b871f4388357c117e9680f438eeec42f760c7b04458262c3e16083b25098f084197a08bd77d882f5c1bee0b4f04efabec3df634b3339936bec62f921733054a85a5417be083f071485ca42d66096f055782b14c1c5bbb1855e85b8c15c6350305918300d5362ddb1399387a742e1e1fcf44d882f94c65efdb1857287b957401ddb186fb82d3c13be0bdf041f8337c12de89b1250987b943e16089f05cc8222c2d8a437f0b4d82f6c96ee16ded4d8c2f5c156e7326c4d8c5f242e66c6b1399382a542d2a0bdf041f838a42e520aaf0f629838c3e160c8b044582a2c2d360bdb054d83134117a08ad34c671ac62f92173304ce82e74784217db054582b6cc8d1cab18be485ccc11a68f310f4e826741b3a08b7055b8343c2e1e1fcf06ef822fc2dfe0dff049487ca42e7a0bdb0fed820ec11161e8b04c5830ac1476099b063daa2c42e8a0e1ed458c2af4ade216e3057187ebc162ac0b10f269bdb46d41c0b1843082e643d8a9f313f53888033e630abd0f91879f43f460e1ec798c5f24157a173364e887c54112a0c95054a85a5413ae0bd70f7b837dc169e0d5f04ef82f7c107e0e290b9485acc1b6696310fa2a44c4155ed9310f5a8386c1636171b04458262c17160a3b063d830ec2dc60ae3045e87c8c3cfa17a315d7764c62e320a9945a07a4c6157a1f230b718f8c410f60d030f4591d9322630abd04bcbcf449dc68e31448082af51ba20ae30fc18210d27a21e4cc718c2b8441b20d791b64837bb2c630abd04b78ef842e2a169d57e882abc8dc656f142e8bcf455ba217196c80ad0c517a27ec90f3e85b8c15c623e10fc18210d27a20c4d0f2687b34ebe2173d6aa08322b686316bd0f998337dbba20dd104fe85fd54ba2089f06aabbf4410c27501245d92b64e8b21efd05858254c1a861f8706238281c160e3ded05d38242c12e9efd1d3e882af35fa30ac51cd788c3d66827ea7054c821857a821eb4d3e8d3124129a3ee10b7182e6c11160a0305c587c2c2f563fc6c5e8dfb246a05f3d1859db8d0417166ee2c9e8c5a6c1736088b05c587c2c2f5675f1067c777462d46b5d146e885b8b5ba30abb75a087aeb1ba317bb3571944236ba30abd0f3e979f4c8e60a3ad2e8c5b6411260d24c2e8c33ac15d6088b054587c2c1b561e9b79a0727471ea20b450ba287d14118a16b505f787cbc2e2a084f060087f243e220b997d68a16042eeeb6d10448ac3436da389814b6875b46169a0dcccb68c30043f921f1105ccb2b45f5a30941057885bc414d2088f0f47a0d8395a317775968a4b45c9a1b2d1c968b0b43a5a31f11586864b46b096bf816b2068b462d3a240ee168c5c54173285810427b7346123eccd10bbfb2c8415fdccd1ea68b2c841afe7ea704777534611fe7ea706777934618021fc906208290413220d910bc8826dc3f6e0b370fab87cdc162aa0d0d868c32dc3d6e0bb73f5385d5b41a30d6d3d33703462e6617bb063d8222c13161f7b041d87ecc17e608bcc7a8c20042f920abd0b99aec441726a251054887a4410ae165706eb820dc196e1eb705db85c041652ce516ca8bc7057322fae1057185cdc2f760c7b04458262c14761f7b041d879f43f660c4305f987e4c3c9a08bd0b6b821842e320c1542c876546157a17330459b454415c617830f3ebc9441c75d151855e85eec18f6088b04c58256c3db60a3b041d879f5b102165d60d073946157a1ebd6d2882c8c2dc61fbb063d82a2c131609fb041daa305cc21da518b99ac94415c60df30fd9823ede4a30a8b10a76c94618f6098b041d85fd5d021a251840085f242e66849105b885dc43ee208f106788315c18ee09f70ffb82c3c3e1e0a8f048087c041852da910b8c8326415320b35045a85c556322b3916fc89746c6a0617bb044587dec3f660bf3052e85cf3bf23)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ce99b1bae3a3e9d38a6963348f263a9d317c90b9987ad41a4a09250f89830258201b8e9bd9e87de3b1d3a8e90f5a89a64a3bda8e98f6aa83a4138617c31e4c9d0c41476294f77a4683a690def96963b485ccbfed31fa30b5cb440412899f6986ea85ccc3eb2f96926f787ecc1946165d0f898a9dd380208e2e3b4c7b5596d2088b0fd587dec3f6667df61e4bbd2396d3084b04d5833ad82d27d82e9b4c2cd4116a0b3d16ec830ac14560e2b044582a2c3d16084b04d5833ac3e360cdb04f585a2c3eb6093b3ec1bf9a5ecd185698ba282c7bf2d30a3b049d834ec1676088b0f458262c171609ab0535833ac10d608eb06c5992bb82d3fe690fbc605a7cc021e7cff34c2004157a0d790690826e42fc21e7d0fa0a9d23ecd3496f0fbc884bc184a0825493488acb8cd30a3b049d82cec11161e8b05c585d2c1c560d8b2a64629a6aac669e712026c9a6f16a1e7ce934d6cbc8dcd9269d1e482af3c4d316c5040fbf1a43edd82698b6293e7bf8d3672f6c006f1a61c5217290b59be023d8d3a2d165d482a6412dade290607bdea41586558d0b4eb43244dda263f3a80950bc18be0ac5040f87dbc15aa260f070d8246c1636088b05458262c14761f7b0bfd85cac13f60c7b57a4bbd24640a4818fbd4c5a74bff656e75dd49d40467ee263f68649833c18bdbba991879dd3491b19ba9ba808cfdc4dda542ee5d4f54a419329ca9058eac6a56a520c0f0f629379c1586f5a90fb79b435079217bf29d38ebac3fa227c2fad4fdd25079217bf42d487efc710aed297d64616a6cfc65f0d22868207c822a77e3062f94fe42d3e0ad51d076c6a614da166d0f3687efc2f7e0c0f0f6299f8cbe1a450d29d3a60a4103e0df905fc90454efc61f6f045c85d6418be53f90b4f82b543f2a260f070d8346c11161e8b0f858252c1856096b0fbd87f2c100217330ff8bcf248152d7290464672a6100217334394829b42cda1e6d0fdf85efc3d8a67e32f8691434a74e9829040f837e417f241153bf187dbc113a08b90bac8317ca7f2169f056a87fc43f2a260f79e48386df792088b0564823241296096b0fbdb5ca612420c890fd987cc418c62106c394ed4a4181e1ec526f382b0c113af74941e485efd5a527f352f1989bb4a5b2169f0fca93d7c4c1e734f17e087b544efded298b2a9653b5a531f6f35f19b43480a653a6da94c3275f451d5298f62a84a54a51e5298f36b78a34a5399290536859b43cda1f6f29d385efb3253169d2f6db78a43ede0c0f05cc8fc241b926bdb0561aab2342539c290b3685a74bdb69e296f14c5c75f4519e29860782e647e120bc906e4b58a54202c8c8eb14c300415860df905fc85e84184236ecfd14efe2415861ec305e18f93c14760e3b049d8222c15161e8b05358386c19b60bdb06a5835ac1c560cfb43a4670a7b0520a6d521482b0c73b23f8563a48303c5bb2169d7164690a70852e02963a4610a62f7e0b990b4e91f3bb05388295414660a62f7e7d8b0fdf6a0a78f921e6d63a4620a61586d028f814c5efc1ada1fbee814f1f243cdae0298f6182f0c7c9e0a3b071d824ec11160a8b0f45829ac1c360cdb05ed8352c1ad60e2b067d85c750e91c7c98bdfa1b843f7dfbc98b9982f2c3f96088b0f4587dec1a3650d30fd97cf263fe21f1377a485c94f7c60dfad1e4c340c1419c3c993aa879ab07936a29052e8cc3c690a0bdb0bed9be9c11160a8b061587cac2f36175b051d87dec2ff61e4b0b2d82b6c13f6c9c90bf8830344b51c9c9840085f24157a173306c0bdb243f665bb32f19826a417aa08894fa4828643cfa093106fe85ff5ada1f6c9855e8228ce2ca1e7d730885ff43caa165511c77eb262e660bdb48648222c2dba2302d564c300417f20df90fec820e42f42384706a078b26100217c91cecb2324ce6e54290bdd87eec14f6088b054582e2c3f560a3b0b3582b2dd1920c51046085ec41c620a310ffc9e0641351e8c996c2893147965c8c98fe49e4dc1b521e6976807432691b27798c864c2af417b6290f044582d8c1bfa179b06a68bd333e930bd5210c7bd262cba8f48d7a4c30242ca26276c7a4c7c4cf095f749870d85c6c11160b8b061d8ea134e9308930b9271d262e3abf88c3a4c20042f9281490b8c87c6411320c99054c822d5a892c14952a4826a416e2177106788315c18ee09f7058787c3c151e0b150f6287c444c9e0e0f3f5385a748f9e0d76d2a4c20042f920891064885a4410ae165706eb832dc69ee1f110f62b4b443e0a169d055191f3c1a6dc149e32485f23029317c90b99832f4117a1e5d052e859748c5243e93a188202c2dba09dd6a24be9258c9308370ffb826a3f49317c96924826a4112208570b2b8375c196e0bb731f1a9123a4930b71062b831dc13ee0b0f0f8782a3c162a169d1f7b85a7495b248d9047b898fc4c1e0af6ea24c5f241aae1e7704d469126100217c93a17ba124152216910f228235bd09308010be4826a43e020e0f048787cc4162a1ec52f8685ddc1bf208b904a26fe26100217c9655882394196a0ab5049a85cd5a3120a910b4887a442d521ea90b8082ca4157a95890f5e85ccc2feaed89045eba04415c64629568085fcc11f6088b054585a6c13b60c4d045683773db130bdb0fed940acdeda088b0f458326d76819589e4c482f6c1076088b04c5828ec3ef60c7b0b7182b8cff8608d6e4c4c32f4117a165d7d70b3b83a31308010be4b8c2416e217710678832a415520c57063b827dc3fee0b0f0f8782a3c3e020d290b5e85ccc3c928889057287b9415ee08f70b4e831243ea6ab012ffd8ade4197a08bd76a08597415ba088b131b828ec3ef60a07156c87ecc981e1f870f8bb034413e6090f4f60b3704dc2e1ec9233885a0c1a12633d0f7e87a4c1c660c75307e622263cee1f115580b7c2415c6169d2ffd8ade4117aed410445ab403be1317bb043d831ec11161e8b04c587dec2fd60b1b041d8234c2d3a5ffb26078243d5612260f047b9bd3495b1ab09857b87f9418921f53322087f14d4060dc8f184c2af42e66ecf1748482acc7842) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd859742c7eae745721715655cba1643cdaaab98f3fb52639573825904979b064131e6b3905c787b148f4da2b9840082af5b9720859062c87de3b973e8590f3685c555973f0b94c5c99f8c64c2168704c38281c160e1e4706239d664a51a169f69b48317b31730abd0b6287dbc103eff6940b47c2e610c20cf9057ca7ce4103de0b986af822fc1b7e8580c05cc5b14dae1ff398bee87ac42c925b3ccf9cc2004157a0ab90b5cac9a31e7317990b2b8255c2cee0b4f0467820bd31320979729482b3b76730b450ba287d14118a0cc5069a87cd4109e0c015a9c8250416e20857053b837dc101e1e8f04bb8283c3cdaa899068a87c44163af358da9cc5f242e668259609c82a542d2a09d705eb87bdc129e095f06af8277c107e0e290b9485acc155e096f058a956cd1681c139ff1cadba59ab1fe39cf1c87f5db0b2dd58cf1cc335c11aee6590b8a85c7c3fde1777631c836bc3cdae35963ac718e719b2081f058e879b58eb1da39c2c0b1365647209370f3f831fc11a6d498d91cc79b54eb1d23984bc823142d3abc38d11ce9564126e0e370607ae26378739c396e1ce0b641c6d9c39c2c0b30e505b20c0ee61cc792589b2e439063f879b410464976f21cc2ec54bb298390f369904d4ab2084d3797660e704b209370f3f82e6520721fbf0536a00e591919039c12c82cb51fb2777f401cc2b0c95b2169f0f7287e543eb2d8e9131f8317b1fb382590bdfbc0a507b20ac31e4c92b641476093b069d85a7c11161e8b04c587b943f2a1f596c74833ac1c360e2b067d823ac1b8ad4e8c1ece0964e5fe0db5040f90ffdc4d20c5f6aec87e5490de9f690f5a7576704b2169f4a00b08034bb30bb1416c824dc3cfe1f6f0b6282e6503b21fbf05369af6c79320a3b044582f6d83b23d770bdf70766119afad8c0ece0964cefe3c99051d8222c17b6d6d9412c85efc2cda0a5d318d75b66119a82d9063fbeb643ede16c549a07eb6795b21f6f0fdf829b4173267cb2c6d72b663cda641352ac82134d2ee75f0c96cc29dc101e09770507a0b663cda9198fe6cc295c129e9be8ee6cc7f2412f28cd9063487b15e6b18cd9fc6c87c541bae09f706a782d7c1bbec4d9e1aca13663cda08defc6cc234c1762fb590f36bc364179e173f3b5cb1d23e1b317c90b99a09655eb20895064a82a542d2a09d70f7b8253c12be09df5e346bd679ab2f7590febab563eeb3d75905a2b78a3aeb38759065b82c3d4eb3171d63acea265f4518759c12cafba3f6b38259063f8333c1c6e087f0faf838fc4f46ec68f9acc7f2504b20a695a2c825dbc6b3171d06d768d662e8a0beee1acc237d7ab2171d544c6f5662e3ae498eeacc35d4119e0b5f56ace61651ab1cd59852ba6fa31ab38259061b85fdc101e1f3f04dfa74634ab30801055ea096582b20d7505ba85dd42cfa1fd7061b85fdc101e095f0f9f826fc16020c81628c7056610020abd412cb746410b20c59052c8295c3cae0877053b8253c3e9e17cf5ef479966103e1e6d2c639011c3e22825904d787abc131e166f0f3b8355c3f5e0b570537825dc10de0aaf0b8ea146304b30c2f05ef82afc2dfe1fff1b1c8da6414fec7490411b78a368b35edb1b237516748b2171d3209be8a348b30daf058ab526308b398596c2cba1653a31d8598f36838fb30b3171d071f7a16610020abd0b8c87c6411320c99054cb1e6416ea1775061b85fdc101e0b5f0f9f82afc137e0b0106408d0041116169b4bcc75e663d8adee8cbccc38fd9fd2171d062671e67c332097941ccb966413ee2dd90615838ac1a56088b0f4582e2c2f76093b0b7d8f26481b60beec1ccc2c3c5bb20c2b0715834ac11161e8b05c585eec127616fb1e4c9036c123de599e8cc8b76418560e2b044587a2c2f76093b1e4ca840458fa16e37cb085a749595d1998607a46662e3add18f0ccf3a6416e20c5704fb82c3c3e1e0a8f0f3b834543e22d528e74ccb76418560e2b06958222c3d160b8b0bdd824ec2df6dc990beb82fdc2fbe0a3f0b57834543d8a1f11494c8f93c11bd9299d0808c51473b20adf0f6f835bcd7c68268ee4cfb265bc520c7ef64cf78a411a617150f3f8283c126ed499853fbb1a41b5de499c24c85abdba3208dec24cc25e5f45208dedc4cc283c127ed098cc4cc363ce992575ed44cc2d142e8a1f4504628213dc131d099853f879fdc631e099e98cafe243d860ac30bb185c5474060cd742c0adc64b18e1f110b37b9c636e33171f05f7a1c65ce330c6f04bb821bd0a318719860087f241732b319057885bc414d2088f0b4e98d342d91b319a4a7b7343a6330cd705f7a8c63c6330c7f4e8c68c6618fe171f42c08283c1a3e9d18ee8cc208d7f119d19840082af52832851905ba85dd416020c810f57823141c7ec519f80c85ccb0a338e195fc487b0c15863e4f0411828ec1276fa290b8a8222c3d160b450bb182f6c1c560b991d0182ebc2d3a26ed3ca7970e49fee17aec70ced864118a0daedb0cfd0641b5ed2690b8aa706415863c9904e185f0c1476093b2f0c8222c3d160bdb0f7d838ac197a169d488085efcf4720b9925e5bbd243cba484ace0cdfcf59832169d658073067e9d2204526e37d06610c20daf3a179558b2833097947f48234c162a0801055e85ccdd8d20b750bba82c0419020e3f780cf3fa49166169b04cd8222c3d161f7b0fed821ec117a0cbd0b7182b8c2fe63db4e7f4c2b0cca5d8fe985a285d143e8a0cb50f8885fbc103ecab10f6185d8c7406494f616866fa610020abd04c085e6410b20c59052c8795c10ee0a7706a787d3c2f9e0c2f5ef4c24bc6d2e8ee904c7a37a4162aa2d0c6f4c2c54e1a6fee9053a859d4158a0b8f0fc785a74ea0233f731cc898fc189e164f056a8983c1c36171b044582e2c12d61f7b061d918a41489fee98b4eafba77752dee9a35385a74ea029ba919fb98b8b1dd308c56b74adba63cda0cceeb74c5af43e668ce9047282b943dca164f06278333cc826086105cc831243ea6169d3a8083724d2b257990fc38b65c140e1e930b498329c4c6e1efd0f398242d6c01) (ReplayFast.packedGroup 5 0xfb5906d761416163adcd8fc82c7c45bdd1b9058466bdfe411ca0ab5049a85cd5fc0a08b705e785cfc13fe087f0f369dbe42e3ad188ff02fd81413ae094f04af87f7d5c0b0b997dbca381705b21f5efb02c2004157a8259790282dd42eea167d0feb85fdc3d7e09bf0580832041c7e1e6d0b8eb1463e40b0801710282a041b6ebdf8f102f08154ef2ac04e102c2af42e6682590f718378c2fc60b9975fc6b01611a6cc05fa02b94a55571f40584bc82b943dcad23905cc970e41c0e09070563ac01544721e6d062f85a7c3cfe82597f9c9bbfb600b0b1d2e1c8301c1c0e0a0704838285c3e2e0ac72f51a0b6504b20c5f0b4fbfce49dfdf7f9e0bc8234c157a1733412c82e642e2ad3f90f718378c2fc60db775fcdf4bc2cfe0ac30411829bc47ee704ce9fcc20042f929df9054085a042d521ea95efcc38dd05b299b8cefce95e42f92e77904bca9de5f3f21ef704af838a42e521f5f319c879b48dc5f9f9f4fcae7e61c7ed9f98f3685c754ab1e9f9c12cb48e41a220a112e1c8301c1c0e0d070b838281c120e0b070f8385a1c3f0e1f470b638389c142e1f1705738351c184e0d97047385a74bd463dc9416c8303da1f292f90f5a83355a5f2df790f349205c842dd2f984ea8207b25f31f33412cba3e5bef209e92c2189fa509f2569936008dc642eba1f6d0f3985af504b26eff2431a6c042e065416c27ce09642d3e1f950fb785b14a425e8f98fe4879a414aa16690fb787ac50171d0f9870d8346c11161e8b0f85828ec17563c99785c77de62f9209a9319c830ac1c56088b0f45826ac2d16093b785c79de78ef2a779db74bf3638ef3fb790b4eb0de3f6f317c90b99a0964112a0c95054a85a543dee095f041f838a42e5216b345a082abb86f3cd79043087c44e2321eaf0f3b859bc3cdad458e6bcf55e5b9b20a8f04dfb68e3aaf30daf0f57879dd6471a5798be485ccc133a0d9d068782f3c2e7e0dff043f879b43e7a76b92b78afe243f5e0b1d0f88b736382f382590b8c87c6411320c99059a822d5f4f20bcf0b9f827fc1bfe1715043f879b523321faf433cc7c45af31fa798be485ccdf8f20a950b4a8275c3dee094f04af87f7c107e16b3412cb64c43ebe82d905577f1e62d3ad4790469ab1e5337297b8d63cc200568f20a817a3cc5a05b871b479b19ca26e3a8f30abd0b99831f414fa1ee304f185f8c1b6e0c8f1410830ac1c56088b0f45826ac19d6169b0b4585c542cfe1e6d6fdc98ce42e3af340efdce096414de23f70f629f14cbdb633f705e49a56460bd97b9840085f24157a93b9042c8316410ee09a90b8a830ac1116164b04d5829ad957263390fbc64ee7d0b21e6d0be48303c1c7e171504d4aaae418560a2b071598ce411160a8b0f45826ac14d617bb06a5835ac2d16093b565c6e6e6131e6b396bcc666e610020a810b40b94a41c6d89b98400b86e43d02e8590f368303bc37317c9055e826a418560a2b07158222c15161e8b0b25826ac14d617bb06a5835ac2d16093b7d5c859f50d73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x168b4c2282185008a23f70b3f879b42e3a7ee2cc22c5c542cfe1e6d0b8ea0964dfc6d799053774117ff0a0cff678282dfc2cda3beec022c9c7c47edff8585369f5b42cfe0823053782c543d8a825911fb82e65bdd1d7858f24af61416e20857053b837dc101e170f0f47a5a15970a1e6d050772e17d0b2171551c28283dc70a0979496c78e17930a0976d1c2c21843e220a0f2249825db7b0b1f33046985c55130a0c7305db82a3c125e083f04df837fd2d0a0bb14cc2829b42cda0aff678285dfb330be8596d1cb3a143cfdc985c282be8a3130b0bb105ccb9a143d3a0cb7058785f3c13be1f3f4b42bda15dd0a1e6d063f7ba17d0b20c7f6742f48e410c24492fb42c31fc3cdae8596d1c65a162d6abb38f342e0965790ac5050f36aaa14168a16b55d9cbe4143f5daa85c12cae6e5c50a9285055787ebdbc519285c12ca19e3c50b82590feb85fdc12be173f422c6f216157a09790462a3c143e320899059a822d4156a63397c42859f43fae095f0b9fa1ae3f10b0801055ebbc15210a0859062c8295c10ee094f0fbc9b1245bb19085ee1ca7c1414da166d0f3687d7c2f7efc790fdf67c171c0ac798f782c2f3d05b2087ee782c2cb572098f05fd82822dc179e173f043fa95e43cda09350b9abf6c3f60ba7797182ae7e5b872ae05691c970e505b20c0f5a82829b5980a1fbef182c2005e8f2d9f90faf838fc181ed2392e1cad41414da166d0fdfb4fe42f7db505c12cad864b02e0b1d056189bb38a0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84d9742c72517a28a1fcf0697a5a151e71d1458600b691410820a4104488315c3cae0bd7061b82adc2f6e9685532282184126e1e6d742c9904c3e220b56d322ee915d0b21715691cb68e3748b1e6d049b76917c1720abd0b99b5e1418fa0a7d0f718278c17c60bb30bd9836dc191e168f05ffa15a41762d0450b8c82ad45bb20c2b07158222c3d16) (ReplayFast.packedGroup 1 0x64a2a8d65928a1f1506eb827dc1a9e0b5f06ef830fd89b2c9450f8a8375c1a9e174f0baf8377c187e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 106, 113, 128, 145, 153, 174, 193, 200, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h86, h97, h106, h113, h128, h145, h153, h174, h193, h200, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b64 b72 b76 b87 b96 b100 b106 b107 b124

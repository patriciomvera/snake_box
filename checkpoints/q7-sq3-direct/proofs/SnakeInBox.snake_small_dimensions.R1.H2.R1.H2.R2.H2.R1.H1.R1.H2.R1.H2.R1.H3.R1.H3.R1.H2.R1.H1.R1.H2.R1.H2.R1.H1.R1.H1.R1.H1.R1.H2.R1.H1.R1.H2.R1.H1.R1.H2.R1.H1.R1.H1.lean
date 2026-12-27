import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 1187857))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 100615985504407))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 18143619751945))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 130303739125925))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57730333810761)))))) (.fork (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59928551710733))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 130306155323533)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 119311307415701)))) (.fork (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)))))) (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 136904298930329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833403)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4243795)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4489613))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4473241) (.fork (leaf 4407707) (leaf 4440475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12214255635) (leaf 12215017526))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x800853547ff97afd102e04c4075301df00f32079a03ce03d1c0f4a8f4f07ab14b2c1e76d8bb44fd03b6d9efcd40804c3d3698200224790a6a8fff2f5122058119c049603a803bdc0f020784078d01e390f200f272c5da27dc09f809fa077da1db1ba100987078733df90b2c0b7a05bb5cbd848f214d5198e8fff2f0c214781d5c075803c103cd80f840f8607cb81f311f3607ce03e801f4409240cce296a01f151a3c5e8744fd03d6d803e1dc20a6ade44430a830bc279e8a3b036aa1b610d200d2e069d01a840d820d9b036901b880d2c5e6a44c3841610ee08700536810e90235a06f103e421f29bc571756bca6cbb642db02ddc16f607ca43e4246b4163e04006b2e159441ede847c0dc4211c40818856502b92a8f90aa406f118db8f8e8200214d50ee08b26084f9787412fc3d9a5e03a1185146c0c972290a2dec28341f2214765e1a03b822c987b1605356f14a41610e00a6d0037881f211cee05b9082210e900f9494124360a361d0d200695068f8351c7e66851a183a0f6f829ab78746fd48b7705bd850490d82897e03480347c69d8851a6aef05b62594a16e2285d2ed90b6cfdf20a6a8fff2e39a16d8bbf48752075383be81e6e0f3a03d201e990f500f5703d616b3d13f40a7a079721db9130e5dfb42cb014702762af774384a11300de2576696db48660802891f429aa3ffcbb9a8412021f012801d6e0765476781da01dac514c45bf03aedb8c00c2f030b04f3d0daa86d646d721b6116ee0b7b034801a481a4e0d2e03b121d811a5e06a1035601b041b36069806ab01ab81b3e06a6034b109e1236371e60802891f47ff976b1082a08d6046b811b0093c093e074f81e141e3c879103c901e500f2a0b7e029aa3c3d16ee0b7b03c623c59bb6255fc5fbe027e876d414d50c2a591249e7a29ea13c414d51ffe5d92476301f681f6c0fef43fc01fe40ff40ff62ca9227e814f40f6743bb2261c0a385d9303f2ac69d1a3c0b7b13d2110660a7c165ae7a414d51ffe5d7c454b03ad80fb887de07df01f840fc458bb44fd029e81dcc8b7e03ea2c69d279e8b7705bd81f6584f03ebe0a6a8bbf47ff9725cbadc8bd6032001f481ff4d8bb44fb813f0ba100b7e0fd10fff2e8e03fdc1ff6076407cd03edc1ffe09c72e8e81f990a38053547ff816f0187c05be02e001fd11fbedd2b0777227e812fc55fc696b175410a920a8702a35351a9340279c123e8535433223ffc547c86f1038001c301c6c07482e9c214680f7ca7a40298027680a948a4f02940128519d48cb67e7549bf433223ffc14ae0530053381ef919d4847c271595a04acc2bf57817143a607ff8a8f90de206f80380038d80e90290103da2e82461468a671f99054a856d5861829ab74511f0e07e02c5da27e81ebcdc9a0ee505356e82a3abc0ed458bb44fb813f013f4075443a72261cba0e8ada88250eba4900dcf5848fa14d50cc8dcec4290814881f3c0fa62c5da27e80f5c877144c3973c80f8c8596028e14b609cdc57e615b439bb430a834781476565c0a955cc3456d0347816ee0b7b029aa2efd198e89c7051d973650c400621062301ff80bc405e52494a27dec17573408a56853547f723f9984f013cf2afe227e9ccf414d50bc08664453d029ecb176d5fc432201914191c0fee47f32513dd2d57300b1768b7e0fd3053544fd02dfae4ec5a74782c322f0200a1781b956b09e0268013449f10aae6041722fb90de20ad6038f039180ac02bba080285e0584f13e210de2070903900391809d289bf04df02fb9105c8aba2d7307e903d823b9d130e051c1fc7322b82f0219911ffe0c3f0623818900c4c0ce7076703eec1ffc07fc6e3a81de1130e0f6b5292a1bc40de05c7d07e7a16582bf28def46ef8386caf7c2b6873788615051ddc6fa616846b414dc0a36ae6343ce05bf0fcfae10971b51f760ffeb7fd25254378ba0aae3521f680ff56ffab8ce8f3a07abdbfeae3221e140f296ffa1ffe5c5f07fd03ededff56ff429ac14d5b88e5c482e2c21f800ee489fab177053542f03713d17d4064003ff01de913f443ce9f2b05356c5da27e81dcc07712e1f13df8773c3b5ae08c1005123e88bb04c3970f5104e0442044303b5e893c2b6a612c271cb87087c403f081f8a87e55754b8648f8707df81f80b8003d7a123e866467d201470b8588640b82305356c5da27dc14fc0a7f053d1709187981fa2984a07b05fc7496d8200214d51ffe0409021f03a7c0ea40eaf075b03b180ec88ece03b5162ed13ee55d594d1053547ff96ff9152c0eb703c283ce81f0e07da07dba3eec0fc0583a44fd03d790ee48987028e0fe3a5acc1472dfdc13f00c3357f20a6a8fff2d81227dc09f809fa053d16fad1d4e0efa079b81e900f4c87a903d616cd83b7417810cc88fff2dc1a2f9c187e0c4703120189819cc0ce703b401e480ff8877847b5a9495130e06f1037801c24741486152ddf03f3d0b2c16d50afca37b91bde86ee06ef837f80e200e1b2de1a1510151c04f844e704f0add785c5509f485290812912c848fa2b6862b685b8068f03fadb75e5b956dd001bb82daa05de4b8aa37f8175c9e76123e854205330c2fcb71486ee06f7038689ce404f04250a27381bfe97a646ef8711848fb6e550ddc0dfe0388013e909f08462045b827384f3b12ae08028dee070d01c640a94db8d0278b39e44e7c100509a009de4a4d091f46ff01c40094297a642260273a255c3ffcb6fc8fef43bb2261e7e543ffcb6185b7407fd81d941e3c0f9a03ee13e4d15b50f320802891f6da22105411ac08d70236024ec093c079503bf23b69130e5918456d03478b692078c6dad8c56d0b720f165247a1bc4856f3b720c2a0c7709e7b49507bd206d546d721b611dfed8c103480349c1a5c0f16435081a980d2c05b9985b05b8190521854279ec278b22f0401448fb6ce9104e0442044303b5c1d3c8987068f24efad9aa1f100fc40ee6468f4b59848fa1991b6248ada068f16cad0a42052207d3137a83b8d6ca40ef530960bc0866444c392d650bdc0cdb07b725dd573340e8743a221d159f0a86ee06ef81bc41bb60740070d839f80df0396b273c31c1a7bf01fa40f8c0ee744c38347a4bcc3ffc1d9e079107cf01f780ffc0ff74777af01087983f3a177e8cc747ff96b3cb5e85af6461f818800c420c46076781e46d59d57f10c2b6bce0ff3654a0802891f47ff96b99082a08d6046b811b01276049e078f21e480f2b66be1ffe5ae243fe2347ad67419911ffe5ace468f0346c0d180ffb03b283e680fb80cea474721d210e9286ee0378837981c1e0e775feb07a8970b0401448fa3ffcb50e858e2d5ea105411ac08d70236024ec093c093e078f21e440f240795b3630bbf4663a3ffcb51e59522d56a18800c420c46076783e780fbc07fe02f101794b05c3fde0802891f47ff957f10c2a5aa34413824fc0eca8ed79bc50fff2d4883fec1f3407dc2cc324f3d0ae006d546d721b610d200d27069701a840d4c069608d8d999ac5da2c7eca0417810cc88be7067301da0163e0fcf42c85265829aa17810cc88fff2d0922f9817ce0c3f03120189819cc0ce703b401e480ff8d5432afe21854b4dc897e08d8a1a991a4e0dae09e7d3e2a7c303f3d279e8c2f030b018640daa86d646d7236bd0db0869003490349c0d2a0d2e069781a840d5806c106cd81b780d300d56035701b241b3e06e40353036680d2c11ad2d153692c882c1de20a6a898702ca81fb18e880feb6d1ca14681efe8cba033123a1d0e8a86ee0378837f80e200e3661d3485803f8a1940198c8e8743a221bb81bbe0e26038a968b49fbe3dfe142e09fe0d1c0f6ba8a701de1130e255f066321989b43848c607f5a32e81efecc2d42dc819403f8c14d514dc0a36028d03dfd0ca00cba03f8a5228ae343fae0bc0866447ff96548b37a8bea0322019140c8c0c8e033903b5c0f2a07fe02f703fed2eeacc1e2afe23a1d0e888746430a81bb81bbe0de606ed837f81c5c0e5f071d81cb80e1410582ce1165340ef4d5d50200a247d0fd293cf430b01b550dac8dae46d7a1b610d200692069381a541a5c06a1036081b780d920d9f037201a981b34069618012e66813ae91ad07edae6f88e880fee67d4921601fcc85a545a7a17300bb404210250af8382da446c50d4c8d2706d704f3eca041005123e8fff2cd72105411ac08d70236024ec093c0f1e43c8957f10c2a5912b2310fff2cc283fdc0eca0f9a03ee157f10c2a598649e7a1b551b5c86d843480349c1a5c06a1035301a58236211ad07ff9662c918c07f46cc781ef9985a85b907efb6635e2f432e80cc48e875cfd8746829aa3ffc0a3407be5fabb38c87ffd9198200a247db1768827022102218127e0ecf28a63447d08008ada09e7a18580daa86d646d7236bd0db0d92a26f121a400d240d27034a834b894fad11d035081b041b3606de03648367c0dc806a606e7836680d2c0c8f075f24d84235a474402cc819400ec085b902a9015c97c0e16821ffe0ec7078d83fbd1fed62ee1ffe594743ae01e180fb887e2b0c10fff2c9fa3b5c0f2a07fe07fdb1058a5941fa60802891f47ff9647515b459292afe24f580c2a06192c972235811ae046c049d81278b2243c7a1ffe592a03b283e6a1e652a0ec3042efd198e8fff031001884188c0ecf03c883e780bc405e52c150ff787ff96460a23e583a27bf07e6a7bf0f0f878b268c10ca0071555e38cc6829aa2b68185e0616030c84f3d0daa86d646d7236bd0db08d1e051d81a400d240d27034a834b81a5e06a1035601b041b3606de034c035580d5c06c906cf81b900d4c0dcf06cd01a5826c211ad08d8963950b6c0b7705bd930b483f4078c6b998f16ac7021638164c0eda44c3d8d8ac6003b69130e58d85ef48f6940f18c7440f1305356c67214681dfed87f1816a1bc41c6c074825204add820022479918c059903c62f730177c85c42c6083c590b722d2e1f142aaa93d34edc829aae744a4a80eff428d422f848fa1991b0da85c102e102e181d8c0f1a07a381f681f6c07f803fd157f1a8ca8c2f030b01864279e86d5436b236b90db08d1e051d81a400d240d270697034bc0d4206ac03608366c0d300d5603570367c0d4c0696058f846b4236258772c4121cd91cdc8e6f43770377c0de20e5f039d01cb8a8de4c2d183a0f7b85dd2261c882c1dda0bc087364737a1bb80de2073a03a28fa1195bc14d50b6c0b7705bd930b483f40fe747ef3149d14dd5c6a0800d869440b81e72af5c2efdb0c08bd603e901f84a5a807e844e3828ee295c1001123cd83a4204821fc08800441075783ad80ecc04052afe34a750a6a8ada030b04f3d0c3206d6468f01a48147606ae035a01b24872c074e44c392d6516ee493143b0b60f10c72169448e589ea8633815882c642efd198ed7be42f4818800c420c46078f83e780fbc05e202f282418b0540fce45bf4de5856d03478afc68987058f8271c14764bb66494a16d816ee0b7b18c023fa90fe086152c03846b4b022063e436f2ad7d0d200d5b06b3b161829aa14e40a7c054015e986cc50d4286900a4e21555cf0c14d51a3e8691469321a590d2006920693834b80d4206de035701ad00d4c06d80a26ac5842362053914e5213d1a6d084d604eb2285c08f80e0f4384212290ddc0ddf046d838980e2a09fe0d1840d8829aa3bbd164c097e021e028ec925293da5dcb81854289a853e2be7a4161874826d0229303fa90fe0aa2caf8d4341241a2c9f916ee0b7b034803fa90fe08d1f029aaee5c289a853e1f99b49681a8c91662111091f433235e750a42052203c083e1c0f8855fc430a95e79279e86d546d721b6114760d1e03480349c1a5c06a1035301a58236211ad2ad32261c73c085b602a5330ac7ed01ee2a5aa1f1aadd28ada2b7601001177ed75c454b02a5c0a980a9b05e39590d0c2a0d1e051d95e24af06843c03b92261d419c16d815be05b8279821f61936af7a60a6ad76d03b9273b412fc05724361236190d240d27036701a7808c2d7710a1ea2ddc936a3dc19e6128b907d722dec4da1273a976c8b7705bd81f611f5c891e458f815c90d8286c2434801a480d480d9e141da1b385a22a0fa0a6ad5fc430a84f3d0c320c2f030b01b550dac8dae436c21a400d240d270697034bc1a7406a1035601b041b36069806ab01ab81b3e06a6034b046c4235a572c468f15cc01dcccbb642db02ddc16f64c2b20fd01f651f5ec527453702c7eb8d54539164c39c523c407d6868f15c6c918c57266b77028eeb7b41001123c848c448ba28e8addc56fa65db22ddc16f629d80fdd05188a570400448f35c303710d70202388237c136e040c4497a15940ae4885a459d142482002121411ee13cb42062266c0aaa083e42b922d5945cc1001123c9b8842388237c0818892f4457135e8775a2ddc936a554c9b9b05b6056f816e40b704dcd65db12e687bd23bae164c39a17b350400440b01e124f955b9d0f0943c2adca8a96a1eb5645430a942dc1f4e4df842db028ec138e56da482c2c400380414d5ad9a868a029f0150026c2d2d605bb82dec0fc88fc7629b2c8b2266c14d5198e8664468f02ddc16f607e447e3b5950ac940f76423e1597514ae05422b52229dc236286a44352a1a991a9e869003490349c1a5c0d6f06bb01ad80dd04c481ed13312413f60a1f432a8335d19d60a6703d82c6b067541001177e8cc744ff8279c14ce0a662b3bb5a043662d66164e081a850d448d46432b019540d20069206938f6891ab606e60a51234d80dd4069e02fc817e019ae950a5d9d8117921ae0402089311a8421901a450d288692034a81ab81aec0d6e0a8514a0848fa331d0cc88ee7693e8a8f90de2070003a401d3009428cea467581738276e8cd74627130cd0b1c4de343190e8086eb46cc563b086a164da09fb8d7821c651c6c8e37437701bc41bcc073a0384a57d829aa1468ac943dda60e89802037881c000e18071204ed30e9848fa19914f4804de029842e9aafe342dc7d3c3e9d0a6a8d1e2b11216d816ee0b7b03ec23eb9ac5a8b2604bf010f07c22943d4361236190d240d27036701a78517211860ee489872b1401f550b225dba0a6a859516e0a14600a34518f0f73562025db0772845d82c980a6a897e021e02b990d8286c246c32605d0d200692069381a900dcc06ce034f036fc26c204604230a31fd123c8cc766f132ac1191e0632022a828ec51e4892f64e7233bc128e26d09cd3558f2ac8157c5119c0e9f03be03b690a6a897e1f1121642713c3ffcabd4879c07a381e951e9e52cba9eb05e047ff9576917cc0be7076701e400ff887786aef90f387e7c2b68a5a63a9203f622df9f3dc3ffcaba6076403c71575077742b6a7bf41641c00d57211d8c0f1a07db03fd80eecd5c942db1486515b55196879d382e0800891e6ad7a233c08d0049503c081e101e4e076c468f156e50b6c0b7e28b98f0eaadb93df878742b68164c4f315a0ea16e4951c878a4547baa7aacd8f89cab388ada068f156a1879c1deaa432d5a561e707719e1303b980b7005b90775b37890b1c0a3b25cd3dc1a965524482db1565d0ed40b7ea43305356a72a2b68a568d22742a002c9a713c22eeac541005123e8412025003a9a91cc1005123e853547ff953750d140d16068b814e40a78053e02a004d8573e206e646e72373d0dd0869003490349c1a5c069a0350835780d8206de06ab01b241b3e06d40372034981b5c0d4f2aa5a1054119c049e049f03a7c0ef80f1e43c901e54130e555842db02df864154912aaac4f661e1f0ada1905228ec0b7005b903c623c59491e86f1276e21639ef4d546d15b440d51905216d8aa4c89872a9f2199119cc0ce7076701e4260f554f15b32e6720cc8d5362a99a19c40ce40f27983d078403e203eda5fed54c10f020f1a93e5091f4332354a897fa85c102e15478848fa19910a42052273c10fff03fe03fec0ec8078e07cd01f701fde0a3b2295a2c7e59d43ffca9f407fc07fd81d900f1c07a507cd01f701fde07e6448313df90b6c05be02de0271c1fbe87f4451d949f4187c07be69ae941ed7ed03074437881be00e00314d02a52fa654e6c261ca9e8879c07a383d3ca5a83ceea9d88eaf075b03b181d9c076a075d22df9c37c1781a9ce8be703c8142987e7d5388a9c88b7ea48950a143f1524583c083c681e4e0f0e45bf324b820023ffca99a840a046701e040f080f1a03c721e401e4e54ce07872165816fd378a15b527ca0802891f47ff952a9082a08d6046b82368093c093e03be03c790f24079504c3942e115b43f7c42db034780b7005b903c623c59a964858e051dbde982f033b710de20e5e0398839dc0e8a0a3b787905e0433223ffca9128be605f3818900c4c0ce6067383b381e9e0bdb05ef81ff1130e53e2456d0fdf10b6c0d1e051d816e40fe2d48b42c7016540fd8a18b221b88692813d501197c34086123e866447ff951910b8205c2076303d1c1f6c0fef47fb0261ca8ca8ada1fbe216d81a3c0bba439b239bd0ddc06f1039d01c240e8a0a3b34e705e042dc016e41fce8fde4f372f0c817dc8c9e030005a5a92e07e5829aa3ffca8485404428c029eca8ae879a03d2a3d58a5960f3b44c3d450aa222261ca89c8eaf03b50a7441d748d1e05bf4ac1aa2294911a56885b628810247d0cc8cfa41fbec9ef856d52ca87ff83fec0ec80f9a03ee126e915b4053547ff93df90b6c05c002df016f01fbe87f4451b814680f7c8c3e1de0b4b34a6ba4e6b29b381bc40df0542607eb2fa664dfc2c78434941261ffe058e1cce14f850a3054082a0b83fec1f3407dc24dd21650a5a03f5a130e059602ca9502da56885b62881150391f4d443e1a3c4fcb07edcb5987e3310dc434943ee1ffe07a569658165879dd4ffca7f68ef603cd03d3e9e6c1001101e0eaf076753cda9fba1e100f880fbea79b53b529fa21e429da419911ffe53e169632339c0ff88987068f14f89147605b903f8b2f840fd8859110c5910dc434940cea4ca3f3ea75453b429ee213100ea54b46123e866447ff94f350a42052203cd03e1c0f880f9a47d314b19130e0d1e02db2afc87ff94f241ff60764a71f098729e222a580f3807e2a75b53bf47ab01f80a58c85b67efb0bbf69dc217b01a3c4bb642db02df96d854b50896451e5a1f905b6a58d040047ff81028102c078103c723c9ca58c8d1e02db4bb6820023ffc0b1c399c29d0210281dee078103c72165a9b6d4e7909894b461ffe539343cd03e1c0f880f9a47d314b190b2c05b6288787c6a9c8a261e9c4c3ffc1ff607a507db81f709374d2c6456d52cc820022efd0b2c0595225914dd0a58c8a96054b81530153407e005e382f381f4e8571468f01b051476069008f8a8de82db14dc50fc143f2a2044de947eda28ee7e4c1001102c07840793c9f285bb4c459f078400838ca38d91c6e86ee0378837981bb60709037c859f0233419911ffe097702a482a1c0a8c528d29a8a3b181e340f9703ed525c87ff93df90b6c5349428f03abc0f0252d51f350fff29a334b383c743ffca686d2ce0f990fff296701d901f6e52e9298383ffc9cd63e1b187003bb97eee86151fab934f10de2070c038903a6ca658873a43770383dd00c17810cc8ce6c4707a1c210ddc0ddf06ed838980e2a09fe298514c61133e09a604ed02fb909f0863403082be1848fa17810cc88a0f4284212a49c6a064e064f8128519d48bee425b018d0344c1781137e257f7ec13bc1437881c480e90091f42f023ffc0b780c3e02df0fd5c09bc09d64707a1c210ddc0ddf06fb838b80e740df6038a839eca47007b445f72267ca4608c9f02548a16829aa3ffc0a7c136169262373d0b784536469381fd11a4c11a8293e83bb90f7cb0e04aedbbc186f7334bcba6431da713c3e1e86f42b6a85bc2bdc0b25480e1e752e16886e21a4a13f4e6b20b13e1d520305b69efd0ada81ab05e045bf1491917d53dfa1ffe52a4456d14aa8a57a88ce078f2fdf0784c3b6a0800891e47ff94ad1119e046803c72f8497ef90b421ffe4b85295601ff01ff60f9a03ee03fbe4dd54865784ce67a08008fff040783a7c0ec8876aa4030fff294e21d481d6c0ec603b223b38a16e3aea138e0fff294aa3bdc0f080f1a2878878e82f0219911ffe4b85292234a2d17d406700338942dc7fdc10051ffe3f77291114a0d082a0f1e43c950b787ff949fd0fb88fbea1e95265293dd24c83732c8b0d99c3ffc14764f7e45bf016f01f340eee43fa349b512ee11b1435221a400dbd48f61ffe43a6269e21bc47e4f499e7c36a4061fac8b1ea073066447ff8339c0ff88778468f02df81476098797e70fff286f0fef835221a990d200d27035083499f99c93a91c5c8e2f43770377c1d0e0e760747b1e687ff949180fb80fef07efa16fa7bf42df89bc3382e1ffe07e643ea03f3c0fca0f0f03f4d209a69e83ffc7e4e2b601fad0768a29906644a45a19707d2c86604ae4a19380c6833aa0cc88c9f026a01981142c8cb60477233a918ac52521db4077a07731486515b5437a1ffe0f1b07db03fbd0ff20ff603bb348656415437a0a6ad20103ea03f3c0f8c07e503cf03ae8a41289fa03d823b9d130e37ea68f2a2eda8d2d37e1a3ca858e1ec6216541f8cc43710d250ef9fbe147b0a35c39bb03b701d3873780776068f147a10b1c4c25051d8a7400ee8983516298eec05c328aea42aa8eea829aa27e8164c399c733b51e51bf522a3e6e6c1001123c853542db146e11d5c078007cd812480f8abf7c03b8227e8164c0b7705bd8d1a90f9487c8457b856282b2c097e021e04f510d8286c246c32361d0d200692069381a541a3e06ce06d3036ec0d3c0d471ecd317550a7c08a70206211c68c2c14d5a34889f7027e027e8a35c51b003e351ad990501dc68d6cf84c3ea43478a3520ee743b7441284c38c82855ee21ca0f61051c6457517f078701f500f8c079e07e703ae8a3160ee744c394621166e519605bb87e4829aa16a41a3c2d0f428c014681eecb0744298013784f4940de0a6a897e28c382dec7e3cf8896edb14da08008bbf463fa11850838184b7e45517943b3145e911760b266f21320a1ddf0400448f2fdf0a2e6516f443fc397820022479119e04688a514b8528b102deca29c0eea5cdd82c7ca2ca51614547c52b829aa21e8146ef0e2a29c3b9a1a3c0b7705bd945381dd48eeb451d94540282086c146c321a401a4e06d50373036fc21490f32235a90b38721053544bf4ad48200a247d0a6a8fff04130209c087c04420443024fc0ea0075803b2a3b3c1dac0ed72896216d8a25a8ada1fbe03a7916ee0b7b04fd02c980ec487604ace810f026c2cf1e16fc3aee0a6ad12644fd03a79130e0d1e9423512242c702c7c9eb43aeea2360ebe688f13df875dd37890b2a4a831d3d0af7221b88690a1de8ada130eb10501a3c05b903b0337890ca129f6123e86646884214840a440771468f4dea868f016e497340a3b2560b2eda54341d700f0c07c407db01f881dcc8d1e976d50f343ae01e100f0c0fbe03f101f5116fd3786a1de8f1a03c8142dc7874247da19450ba033223478a1ca8ce603b403f3d16fd3e5e123ed0e14250142dc75dd43751fec07e545bf4e0ba7caa16d816fc0b7705bd81fa40f8c3ec41f5381f9123620fc76866028eca0728535428d44cd829aa28de81b414d50a78053e02a004d850dcc8dce434801a480d420d5603648367c0dc8091f685b224f80f240f0f45bf4f7e820022479a14c0ebb2850a16d816ee0b7b187881f91745e0fc754e52c8b0595a2cd50819091f45bf14285094007689efd4f8c27c74c1e829aa3ffc0ff80ffb03b281e381e3c07a607cd01f701fde50564345034580a7c054009b0a1b991b9c8dcf434801a481a4e06a1036081b781aac06c906cf81b500dc80dae1d1783bb9a0b88ada020022479123e8fff27c9a16d80b7805be187881fd11fbea9ca5916028ec187c07be5fb40c1d10de2070018700c5340a9485310250a1288125e847a024521064595a10321ffe07e658d3a46b40b7205b897bf49ba456d03ffc7d4e11b1077723ffc9f4285b602de016f80fe88fdf6823a2a3df89c14d51ffe503a428c014680f7cb074461f01bc47ed0074814808fd843da540d856c0b2f856bf06f17ee31b2618b306c862a8417810cc8cfa167e5a2f980c48062606730339c17b60bdf27cba2b684c3ac41403bc23478a012853542dc816e00a3407f147f5a3dfd9f348650065d13f690e8887455cca2173008ec0a4f06ef81bc41c0c0e3b039703958273a6a8e123c91b108d6816e40b7007f147f5aad813e663d6d036f21a401ad44fdf07bfb27f413f6065027f581985194c4fec0497a128839b08f6b437882938133e72d2938014d61d0e874443a2a1bb81bbe06f1071301c5439b089fe023b0293c284c32e80a6004de027c3122038841005123eb9830330a12851d0e88ff05d701bb80e0a0e3e072f8f81116d6881a15af4fc9468f255182f0219910c6c4f95456d0987588284fa6068f11cf50c880c8e02f80336c2eea877a4743a1d110e8a86ee06ef81bc40b720e1703a001c540e5c0fe6431a868e013b4398039b10535428d0bfa83e0c247d0cc88521029103e99cf043ffc0ff80ffb07cd03fbc93748ada9f270535428d0f0d47bfd3e559f0c3f3e9c16cf7e0fd30fff03fe03fec1fde4f660fcd07f907fb4e0b87ff83e691f3e0fa69d0d06f8038015c3851dbf528200a3a1d0e8c86ee06f30376c0e145cee0a6a866447ff93d990c80067203b503b5c1e4e079507ab01f440fc007fe07fdb3da513f40535451d825f80b20ea1a0ef4859604c3b98287ff939f09ebe851e03c101f310fa1378a1ffe4f5a476b01e509b8a3fea177e8cc747ff93cbd0bd205ea0310018840c440766076781e441f3c0ff75f4983f5d1a3c3e94058f028e836ee954b148f01bc41fd48e6f087bb26e00bbc85c403f82174416de37ea430a815e10af2856102a882bf920402c5a14772ca60f0b2ca60a6a8fff2750a27e89e3e0765078f03e681ddc87b46743a1bc40df0070018700c278d31c1005123ecec1277e21108110c0887049f81d551d3c88c75c0e0261c1bdc8def437c21be50ddc0ddf0378837980e20073a03a00386c1c8c1aec439c0c8bc0af085794543015149db0ce8c0bbd4ed1277c2261c1db5330e123eced2424c824dc0efc8eda5c0e0147035d886f1037c01c381c6c0e670735839bc21ee846542ef33b899db81ae02bab06644d6d817410a948cfb027b15ee8332239bc0e90322e21ef05e0427c21398137e04f043010bee828e3a03848fa19911e0c0936024e0336819be077143d733a1d130e06f1264aa1be0645ea9922bf34ebe43ac83c19f49d3add130e074e03b903b6c1d3c0eda998d4eb31f49a1df97c5c3b6a0802891f422102218110e0755474f268291bdc8def437c21bb81bbe06f1038801ce81c3607095e550401448fa3ffc9d348412049f937883b2c3ffc9d064e8e078f03e689d0e86f103a40147052020c3e0d49ce38a73d13a1a73fc17810cc8863606878184431ac1bc273ec1e040f340f879c170fff074f83abc0ec8cdcb1496ca36873bce0182c7139a11476fd22137c7aa60cc886360294939c93ae68cf618b504014294811304b14949a1bcebea374133e2a0bc107005f0c870182d08fae8200a247d9cc484420443828ede12c247d0a6a866447ff939450a3c0521029103abc0f02079a07c383e690fa44df242cb027e83b8d39311a3c0a3b26d721f4269cc14d51ffe0ff707fd01d900f1c07a503e603edc14764e170777227e89c528549061f06a4c350286f103a407418198c86624332315510c9c073a467521bb80cb20e0f04ebae7f84eb411f016df31ce700286159c290535429c814f00a7c13615cf881b991b9e86e843480349c1a5c069a0350834981a9f2e3a187c49be1870130e45202066458a68abf17eae0cc6433121938d5ed37e10fcace00265ba1cd91cde86ee03788376c0e74322f9845058e02cb02c9c0eec87ea6313024188bf936e2123e866466f4a14840a4407c644e38347814764dea03b8b373034fe89869b71098755f94de7068f4a3682a482a3e6c7c271c13cf36e20caae7f614773736080285e047ff81538153c07c407db01f710fa8890604e3936e19ba007d6459383478781aa5aa1a3c4bb626e30ee6868f4b29a6e44dc985478a0c6659c347a69d43e787e8085928bf907d203fd014709b7e1058068f49b3838021c050de20de6073b8c8bc7b1c57f60a6acd79428c029e80a344d8e26d6a1f480ff40d1e26c7c9b382f0336711ef68c3e068f013781ece899f02742383d0e1486ee06f301ce80e8c0cc65441ab68848fa19919b22852102910291c126c07b8468f0e1ad130f32aa1a3c48344e4590588200a1f101f6c07e1020881ee90a6004de068f030f8939cc83465b7a37f90e0084c0037701bc427148e8702828cc68200a17819ab2854e054f015400f880fb603ef01f84082205f1029ab3581130e10584773237f913f406ee03908c99d15de858e030acbb4829ab1331742089fa02c903478147720869aac87d203fd4cce829aa2efd198eccb2269ba18800c4207f8269c03bbd13f4097e269d8f88453340fd742c9018f90dbc86e14348034b81a3e06a4069fba23837881bc1c02c1a2814761c8b939d098770df091f4332333390b8205c2049d033789a5334ba3358c8be1a3c0c3e051d82ee921f6c3fe0802853542f0218d812ee0549054382a3c130e29aa43bb21638164e09fa03f52e90c898c3a2f1c00a185461feba9e4d4981bc4194c1d06037b01c480e840cc64647933e41ef684de032e027590c6a0e0f470b227d90ddc06f4045d21ce80e48085e05f72301c577c247999c6279f1d45326dc1a748d3b469f21a400d24069506ad835a80d7406ea035f0db4d98ec88f6023c8542898f224be0a6a91a84437010c81a3e8691469321a512a56069003490349c0d2a0d7a0374927b81aec0dcf06b70db4d13f6c82e7c420a3b24d9a1a28200cbbc243a421855880414d513f40a7f997f0a8f04c3841617c483b7a99720ede5c0e132e1151e3e2420b1098798530a3b92f3091f4332217040b84f8ca0a92a726123e8664429082918148e0936066d13258994e0f8f4593cc7a857b830f81a3c0a3b0d4986a053a0c06f10663237ac0e1c0e7f258481eb909e484f04268089f82cb4c7ea643a376d1bbcba0943770377c0a900732039b039a80bbc8bbe42ec332142e8457e5221f308a0bc08ddb46f3a1bb80de80721073d28e1a63d22bdc0a38257c50613e931f1f0535429b01490ab0414d50a6c29cb6fed0400448f214d5198e8472024521a850d448d46434801a481a4e06a403550356c0d7406d5037301aa40d700d7f036701ba81af614591bba931310a6c0a5b052d1312419ae892f592182e380c94377d42d121070557c24790a6acc40198f047273e90bbf430401958288c5a74782c1006191781472619c15052038169e42920335d7676377b125f074843a4a1bc41bcc0e770d8515fd8b6a85b4c61fe86f1037c01c021e9446c4235a0535428d442f82cb0f011984085187d0b053544fb813f220941005980017820802cc030bc105354345034581a2e0539029e014f80a8013615cf881b991b9c8dcf437421a400d240d27069701a680d4206c1036f01b240da80d2606d70353e5fec40b10de206f00384839181ceec8fe0bc0cbd845f3828ec9774077844c392fcc1f9e93cf97d70401461f01658205486f1037801c241c8ce5fe15b411ad25ca8e6f10fe285b825ee92f840fd8859197bf0b9617078bbe8200328405dfc1001177e858e02ca928403f641001177ecbb965dda22ec130e0a3b0bbaaad981d0e874543f4a1bb80de213cf08d692e541bfc0e6f190523f990b7039825ccd0e0640b1c0fdb65042f7fe50741de90b212e3a97284ba425daa28ee5acd2ece50ece004773410050bc08a8f082c237f90ddc07210e45a1538153c07d447732a5a92350058e6f9f0ada08d692e54784c4b9a051d92d641dcc4b2942c74a8685478261c20b08ee613680eea82dcaa1c863b028ec96b249ce65c703b98e45c1001123cba2f08d40118508c0baab44a38412547cc10050bc08fff020b02638131e04c9075383be81e6e07a403d321ea40f58040e020812d490c2a4b66068f028ec96da04e85d5249ce82db02df816f60b7703cf21e8593e63d1a0a300535468f12d6116fe0b77028d01e6109d08e0f4377038b81d1cbe3a130f26a6120c0f2e4527126a5098404c02a7b4b4b068f028ec966e858e24bca261e377414d50b6c4b4105bf01e797ef8076e44bf010f0164d0e8e0a6a853e05bf01e797ef8076e421e33c78ab101391648114a60a6acb3244fd126a5130e1dba9658076e659581e79187c3aa6906909876fbd483444bbcad48200a247d95a0cade421f01108110c0887022201d401d4c0758075b83b3c103c049a257ba2a1c0a8c059025899105875dd2ac536ee86f1038701c480e500e7f03a412c10956485e04332218d819ee060118b50664657f1271056d08cea434284fa8743a1d190ddc0de6039d01c281c8efa7e879c0ebb4aa5830f8957e85e0433226d290af28578437881c481cce0e6f03a4043dd0bbc867c02d2033a90ba08d0f02eb0a5f50c2813e695b926a6296443de20b0a9c9438121bc40de80e7703a281d2a568c2c988828043c761f4ac320ab4acd474f2261e560d2b059438905854e4a1c090de206f4073b81d140e94104422aa0662a4d4abfa474f41005123ecab4423603c3d14760c3e066321d111bbe0715939f4aa565588ebb82790755851dc9cda25912a0895568eb703c2caa5a55403c3c1d772a969548843e074f828ee54ed2a71151e4a9f446701d4254ed2a0c95301055939d0a3b254b92a0c8c468791882d0400448f22338119e046803a803c7c85a0bde18a4d4a8a446701d4014772a1a95080a3b254323b3dc00cdfa97bd3149a0f22f14e1d9f105a1dac0794051d8415420b126ce0a6a8bbf6528227dc09f80a7e053f829e894384a532259129b517ac0ed603ca113403f45285094d48785943b4a67474f9134075d41005123e8a3b1ef4925b511ac046c03c883c3d1db4878c43bf216540f1285b81638a1854198c9a30484c874483ac01e080fa12876948e875803c101e640f8407d003b82261c147714860800c4b2251da1024087c0e9f24f78eba981d01d1160928ddf038aabc9a51aa3b580f28077944c3828ee4d9c1001177eca21454b8153015340eb7078381e141f740404040702f1c179c077244c3816540faa8a3b24bf8535a50e128541e1e0ebb051dc9a9848fa2a3c09840987026003a781db471e69426ca111d3d49ef476d228ed277d28210c600c6f05ed22a9815cc8ac71efd840c848f22efd1ffe0c7b431402f69158c3dff45732175515f4a0fe0a6ac3dc15b0310450dc08c6702960e6050d2a05242c714278279f08ce03a803c39147714b6123c85354663a34e80d500d7a03748ea2923508d2646938373c93b08536052d0296c6da6892f466ba33b8111c08de0951091e429aa331d20380541466ba14900c641e1d125f1a380efd105893530c3e066323a1d0e8c86ee06f301ce80e1439f70eab0664433e033dc587c164a2eb411e4d4d4c5342a541c09391686f403a5290187ff8fc943f34a724dafc1a850d211572151ef0060d2035aa177ec9a945eb02f5c8a5a07e864d503f69164eca0215ef254a0800853545dfb25f492f28a96054b8153015340a9b03ad03c1c1e7407c207dd01010101c0bc705e71265113f4a13a930a077264c4b13380a6a8fa74e76825f8087828dd430aa8b4829aa1f550b24097e509f053553b20ffe41f4e87d542c88a13d0a80f0ce0988079903ce1186e259414d5906889f7027e027e814fc0a7f053d1227492da8f3612f80770a4ab9256915b4492924989241189a0840142f022638131e04c8020703cfd1e5c8595044d8a7fd149c456e92a2076e22678ee7857b9253092a2076e0773a30fa30c525390f3c859655ef276412f687b0856d01644925249312482210050bc0c52b44c70263c1dee041002f9024189250c93603d0a16e46fd48615192a322ca46842cdc92603417437881c8056bc1d4a257d24118a56c8c5430a8dfa90b7049261e8d07a889a1490464774925a47093b18200a17810cc8b417437881c240e2c0718038f01cb01cee07450d39a263c099004c902070104017bc05f2079722af89206859a459b318a85fd44905067525abc0bac1a318d710c9b3471076e896948ee1a0ba1bc40e120e5e0398839dc0e8a040142f02199134e6898e04c7813a10c2a37ea42dc016e41e8cc4240f43040142f0322c891a037ea42dc016e48a56898e04c781e851e8c89cf4707a1c210e12870a43770377c0de20de606ff038f81cbe0e8e071d81cb81d2e0e6f03a33cec830a84f3d0daa86d84348034b80d4206c1034b12162462c16e2293c10050bc086646295a2638131e04c802f901e8509d0870943852e6dd0de20de602e6073610e8c44ac39c511ad468fa34990d2c86900693834b80dbc0dcf036c04f3c6fd485b802dc914ad1e8c93b1479721e850e1286f14833040142f021538153c0550075b01e101f0c07de020883d7d1dccb246641c22bdc0b2209062428b22106fd485b802dc81f651f5ec4a09011091e433221854279e86d546d721b610d200d27069701a840d8206a6034b046b490b00faf6430a16e00fb2c433224231100094405cc029487368125e85a646752236c61f084884298011e43dd5149c885e091743eca1ee911de0a4e026f032e9966410010b7205521e23a245d0ae484713d4534174378839780e62074523fd0df990c2a13cf4331233190daa8dae436c2323c0ca006900693834b81f5e86a103608366c0d4c06968f8707d6489f81654221a58f2080285e0629091cf50a9c0a9e02a803ad80f0807de0208817c49042858e1a0ba1bc41c8c0b1f14b507d4a3fa0dfa9120c481503eb3205c682ec7fa03788a5ac3ea416548f103b9a15ee443710d2046c48fec85b802dc91050235a07d947d7a3b998ff4c7fe03dd232e88ff686f10380038381c6c0e6f03a43e0d829aa285c0a3512320e8af0d2682e86f1072f01cc6214ce0043c4e78220c2a47b21a0ba1bc41c8c0e5e039881d1415d60662466321f51194c13cf436aa1b591b5c86d8434801a481a4e0d2e035081b041b3e06a6034b11069080086646214846b48f7c07ba465d032d80c9c07d94675215881d1c85724377015540e6c040c42ef223dc0ba216ba0aa447bb03eca32e80f74c42908d6846c611ec100116dc11ad02b9215940818847109e5a17182d151e001dccc78803eb310500fa8c78923cc82bbd0e428e464723a1c910ddc06f106f301bd01d0c0746070b0198913ac8f5f465da2898b214199115de8e464723a1c910de20de6037a038d80e8c0e1603312331913ae8d0e0283054aa219c7868593910583ea510500fa886644577a1c858dd0391e080088bb02ca8789d0fac8616061784f3d0daa86d646d7236bd0db0869003490349c0d2a0d2e035081b041b3606de037101b241b3e06e403530373c1b34069609b091d3c1f5e855223a881664235a11b102dc907e80ae48ac70206211c45a4885a042e28c9785b70158a37cc1991235a474403ecb10cc88801cda067523a390ddc0e87738d056202dc05cdd0ae4863202e90624c31f410050bc0c62344c70263c099004c903a903bdc0f50040e020802f780be437de42c711be01e8cc72063922185409d0870a46f301d19ce34dfa98ddc859602dc079e83d0b1bc90c2a04e84707a1c210e12870a43770377c0de20de6074303a381ccc0e36073781d180cc4c70703b7310580f3c8b27122c0f2e82ca816581e7e879e42a904f3d16dc0562036aa1b610d200d2e036081a58235a15ca8dc607a16379a19688c8b1bca8dda37ea42dc81e790b2c38010edd0664430a813a11c1e870a4377037981d1c07460e5b8cea859b814d5120c46cd456d016586ab6876e44bf0e8bc7d4e8615027421c250e14b9b74378837980bb4283643a30196833141e798d5285d6032d11914733a076e635a11ae58c4a8e2e4717a1c610ddc0ddf037881c640e6c0e8f07073e0d8d1a837dc0e200e3e072fc63086ff237fd0ddc0ddf039b03a1c1c7e073005dd21985168cf2ce0a6a8664632381e610a3446612333a3298346c0cea467582e5c19360cc6430a8e6740edc8595079fa8690306a2c9d08d691a1d1bfc86ee071d0396c157c05a545af8a0d90de207162d914682233a21cb91bbe07082763040042a882af915cc871e45630f7e5158e06f103140103139c4bdfb02511a54848fa169549708b5f02d8016c411b628366223a1bc409440731125b04a183322198519360cea474721bb8b26419910c6c0e8743a221d150ddc0ddf0378837f80e20074007470386c1cfc0e97141b233a952148635033f110580edc8595027ca18b908c4277e19744641430a819890e8c9cb109d1399d03b7216540ca01c930330a3a1d0e88874543770377c0de20e8e0703038ec0e5c0e977b13091f456b82dad0902896e04b789ef87472f0b50ddc05cc2d130592897f0cb602990515a296918750b1c05901a0c0adc8773d15488ba8b418461f02c9c0802891f433226a4c35029d0603788ada1198c8748226a114f572a89e7f432d012600e748cea4e2921bb834da05b20707838e80e420aef44eba21182b0414d5177e8cc744bf0e8bc74863ea762f2115e923508d1f4348a34990d200692069381b780d6806b206e78543409d8108b22bdbda285dfa34e91a7e8690069701ac40dc204ec0a868422c7b44863e4304018a4b18c2dbe2ab42dbde06414d51d740f0e07e703b9d12fc45c7451b821dc5284294014a704d85d4ac14d50cc8c5b8428d03dd90a6004de1c00a185460e8c0a24378814a085e6874826e30bbf4d40a722c34fc1a93037881bd80e180712072b039bc0e90341762a60f4e50fc886151cf103f198b22c57446338115823508d1f4348a34990d200692069381b780d9206c606e7815e826c2058c431f22b3a2b1474180cc48cc646530da88689a0f7647e3a11f08ac291a84437010c80d2286944a9581a480d2a0d7606b70670513fe27ee0c1114aa08c28460482601118111c08a621450bbf59352319c08ac0460469d234fd0d200d2e03588359c0dcc06e102760de4526c20608031f217e1ed14a3f864fcaa2c03480fccd1a8c8d27034f0118108aa08a76f772a2c19393f3382f02c9b033249d901d75152e18fc8c7f4314018a4f50cf7a55014adc97ff23de903f2314fc6fd48b6f07e3a8f844da01a814d3f321c830a908e835029a7e0d4981bc41cd60e6f03a44534829aa14f950e4247d72a89d06024c01989359a44ae0a950ada04e38279e1e6456f0f1451488272d0b403b64a74d555416e01dd68fea078bc4169ca43d7a875701e001e6c0f8607cd913ac0f8aa5f8445d82c987b161a8143788d05d89fac50b429aa25f80b7037ea628521856280cf7a43e54dfa9279e86d5436c21a401a5c0d3a035081a59a36414d50a340f6f5fafb9c6829aa1f2112fc05b91bf521854279e86d5436c21a401a5c0d3a035081a5868d8851a07b7afd7d9c64ddc0123e8664461f0a8f934fc1a930e830ada10de20cc64735839bc0e9044d41caa21260359a054a4687033a93466bbf71eb7066450c6a326c4f38ef8a138f104a0ee88b2768313f691eed040142f021538153c0ee64f1392e8835221a990d200d27069d034982350ea2a7d489459436aa36b90db086900693834b81a7406a6034b37f7829aa13f216c41001102e40d51e7709c787410a670d701c52834286628d2f227990de20e1b43848377c139e8def038d0231913dc152a0a6a91ad44870347d0d228d26434a286910d200692069381a5414fe0a6f036f035d81b9e0d6e07afa91dd246d12190cb4241b472fa1bb81d0ef0d288e40f5f448fa199188ee86ee06ff03a3809428cea6239a326c172e071a485b05a5838c8396c88e63f9255d90a662bab091f429aa1260094405cc22242396d0e5c8e5e622021bb81bbe06f106fb837f81cbe0e8e038d039b81c0e0e7f03a60a0d909020b6a4d668a4290a94bf6c452b81130095c88db2223a29fc4b1c8690035081b7887c2a41948de8d4f823b05a6848f310dc125e8479024421a853dcaf89a1cb6872e472f21bb81bbe06f1074701d10521ca0da1a9eb814469701ba09b0c1968483686624e258e5f820022479788e8917423c823d91ee419910b7005b903eca3ebd4836441e05df216950e6c8c9b26b9066445cb81730785a33aa0ca03ebe0b6c0b7b05bbc15d829aa27e9cf7c14d513f4e7460a390f3256c09b231f130a1340dbc8dbe437021a400d240695035501b000d8a06d506eb01aa41ab406b8036c81ba80d7c43e821fc214d587aa331e123c85354663a15056da68a5a052d824bd7b2c8cd7446f02e3c0a18064902542ed88281414d5177e86300d24a2f690a4a06496da7091e42510173008983d99125f06e646e7a1a401a4e06de06d704f3db72c14d80a4a1ccb19af091f4233257650958fdee0a6a89fa8461053547ff90e8112ee0549203183fdc1ff4076403c710e981ddc89fa05930e7441ffe043c21d3a16d80b7007f461d410ecc0f7cc22f842d04de065d0e6751ffe0615033121d191bcc070a02742267c3da5085c29ad086029aca8f92bb6c38216eef0026b0a327e4a0db3c782002247984244222468f10e4110fe076603b481d39164c399c49e7a1b550d200d3a7b35053545dfa331d867a85e80310018840c440f1f02f1017940ccc06680777a27e8164c43411bc8218540a6a843c04bf10dac64fc8690068f90db516f60b7703f823fa97818b2721dc52285decf50d550b530d9e0a6a851a07bf29e907b54c9f90d200d1f21ab83df909bc0530205130bcd196c065c21ac01fc17818b272771543000cc90a17211d3d9e87f52f73078003dc102ef22ef95404bbac42e881710785abbc8058b22c69776804a2056d8115421448446270705b602dc0f63586543faa0a6a8bbf4663b0b610c82064206430321c1e4c05e603bca27e8164c432842db016e40b7007f243fb2923d7b830b260a6a843c04bf10ba8638a327e5bf521a400c2a06a406ad81ae81b3c430b03e02ec9d14b4104e425110c3c0fecbdcc1e000f704785aa80a08f80b5b4ce0a159426e4199109bc0530205130bcd19740cb6032e01fd95ac807f253680a498198c8e8743a2a1bb80de20e17038801d001d1c0e6f205a8cea833123a1d0e8c86ee06f3038b80e142c45428204e89ad48535a0512c1d1149e0528037881c000e18071203a40128513b40cea5837a13e1196c045c04b73ac5820022479859088cf023401db1164c42ce0c8425071fbb416d80b7205b803c5308cc78bc1bc5a0bc14d584d289fa053f029bc14ec0a7a076f30ad90b6c05b902dc03ba91dd6a48f43788d05d0b1cf706855c0eeb45bb8dfa918ee3de91a0ba1bc5e234100184d4847c213b0a7406fd4877445bd83ba984f0428115160245d57a606a14351250410d200692031d0356c1ad406ba06cf10a2108e4428f42aa0325815cebf7e34b10bbf45ed215903258ad1a42ce01555bc9c2efd294489fb0e18217840aa8127c09b911ad551f2347d0de20690070381d200d42228e09153c47446f9d78861784f3d0dac8daf5e23a75e10d240695046f035d81adc09fb386127a41dbf4230058f908e084a08b7b05bb83ba91dd6c25548d6a347d1a4c869643480349c1a5c06de06e781b60279eb11a53ac853549e7aaf350a3508fe6fd4861509e7a1b551b5c86d843480349c1a5c06a1035301a58236211ad211d03ba9847a0edf53d20ede829aa14687f28aaaa0ca03f57198d05b602dc816e01dd48eeb5247af7a40de2e65e164ce7be0daa8dae436c21a401a4e0d2e034d034e80d4206a6034b0f669843211860a6a8fff07fb83fe80ec8078e0777227e8164ce84e2a50eaae842a853e752713cf733b3585193f2506df92c3ffc11762a3e437881be00e000e07070701c300e240e36072b039ac1cde0e7f03a101d200e98290120e203fdc1ff4076403c741f9a0fb8535a0f72293e0fb428d9286c247d1ffe04a14aeca22dc118c87b4431b3f26848fa14d50cc88fff02a5214c014ce0a6603df233a90942851a0251107490b6c05b90d4983f7d2b869d730e900326c173e0cc6467fafdb1160e3ee8118d320a49e7a1b551b5c86d843480349c1a5c06a1035301a5820b891b108d69ceea09921508829241ba426f106f463e104f20b6c320a430ac141820022479834684680234812541e3e0f26020303bf9835285b6190524f3d81fe86d548e818859ffc8d05d7bc2419a478ba1855f5c5065c7ff2341742c7106690c2a320a42dc0f7051f1502d9359a409f0cc505b605bd82ddc64148616207102efd198ec14f60c1a19040c840c8603fb2c71508f80ade08d6a2d6d23761a46123e8bbf4663a199182ba86210311019a01fd4c15e0463222dc09428a5606752c6dc2e4c8fd742c70158882bc08c64228816310d9086c9436521a400d240d27035081b040d2206a506cb81b400dca5cde424c3daa0a6a93cf607ca1b550db0bc4744bd81a401a5c08df035081a580fdc91ad3de10f7e03e001ef1279ec0f9446fbc47829aa14688266413b19052185482820a4e1eb504de04eb2383d0ddc0ddb1024bf7182db016e0682e858e1ee083de909bc31d67ee340ba1dfd091f43322152914ae053005338299819d484a142e701288824086151905216d8682e8bba42c740dc829ab03750b6c0b7719053043d0a34075607bf01f001dfc0f7a49e7a4f2d11b604ae42260f5a82002247981c684680234812541e3e0f26020303bf981fe31a742db016e03cb2bde11e2f13cf436b21a480d5c0d760a8518d582db02dec16ee320a49e7a1b551b5c86d85e23a75e00d200d27069703de90fdc86a1035301a5808e211b108d6852c448bd038542621d5241c631b607b51036c352702c67bd26b820b6c25814f01320a85dfa3da80f6c2f6a08008bbf47ff81310098a04c603a883a981dec077c03cd01e701e8e07a547a703d3c0f540f56040381790179e0d1e2030a1854147640b0135c8edb826f09e91fb8c1938194c19826a30e552123e8664452b033f9cdc47481ea6c14d51176097e2031902a8087902960a6a95b7028d03cbd0a61028a814085300adb8152975c638da81383cbe1d0e86ee06ed9d0683cb301b0149c091f4332218d8810c86f10380038d81cac074803a60d05d0a948a670533033a9094285ce03270458c597c2479123e8e7703a28a3f00cc487a04653016e47f348e8e43a521bb80de8071903810152914ae0a6618ec228790942847906bb212880d24899a0b6c0b7703d1211f0122e86a1434801ae84f56143a20b0aa3f0e0105356011900751a2c0539029e014f80a8013615cf881b991b9c86e8434801a481a5c06a106bf01b041aec06e406a7828ec163e40446023010f1ffd4261c08783b6e123cc03944c3841611db6a6d0023021e810b7209176017848ca016a22ec08c0891e60170b53015d489174246215610962464e0b6cffbe1db6c025079f2b5310b6c05b902dc09ae03d04ffe50b2afe760a6a89fa03cb23b6d1476098742633f9c051d82c7c7ff685b605bd82ddc0f4087a24bb7afff80a6a8cc742b1015d124b086c146c32361d302e8690069381a540c6406a40373035ec1a8e0cd7433c0ffc8b81410f01db6859558d73ff813580edb82ca9e59829aa22ec12fc043c1ff78ff850a340f2f53d20796831b016e40b7007a043d129b40491ebdcc0378839580e90074c1a0baff04597c14d5198ead4c079f2d6987f963fc903d124cd00ac40574492c21b051b0c981743480349c0c6406bc06bd8a3c914becace7f3e07a25ee60ff000f40a6e0536801bc40e90074c1144079682f022cdc7f6e8e8e43a421bb80de20e87073bbc4183322eef87f4086f103a603a6c7f448e76439e2377c1bcc0e3f0398039680b343d9c067522e680a50064e08b18796882207419001c39ddee34158808f84cca0b6cb7e2151e267a20b1066246632800c194c1b1b136a87a2848ba11c4a58c247d0cc88b9702e6122982a202a380d1c1006474723a3d0e90b94b03770377c0de20e0f070d01cf80e2206f06117099a284739820ef508bb6133091f4bad257d42ec012867c4614d60800891e4467811a0683a1db20e00070c0389038d82504a7320bc0863605ff062e8c0107b0838ca38d90ddc06f106ed81ce80e12e02a149c4d76290214220bc08e8743a321bb81bcc073a03850f0604ebc3a1d0e8c86ee06f301ce9ee1417810cc88c47031303dad187c099f05270275d2ada13c20802891f446b011b00efc8c3e04cf8c128d1843c181e6e07c407c7a2c9c16fcfa4e123ebc24426f025b813ac8a2f49398e0f88d43c0c8200a247d0a523a090250a22dc118c9cb90277020b9137c690e0b285a1211362cba1ffe3f201e130eee831522fd8a0c43ffc1176320a42db0fb881fac8a3b07ff816e00b7207f447efafc4161c08dfe5f6e07009f6f8ef00123ea48f4d3f0722c0de20e07038601c480e90074c0b422fbc413b43efc157e2fba014cc11bc49df040142a10fbd908c408970ac589ef8200a93bd116c082e455db113848fa226c7ddaa9d949df091f43322152914cc0a677d550401448fa22d8116e082e5f5084a1857b828ec7daea901474721d210ddc06f10707839dc1ffec4f61ffe3ed402dc07f49f682fadd61c0a4900e010fff031b016e41fbea48f437881be00e000e5603a402cb8777c570e7d7c89871f5383b9d1dd685b858e30fff03f321fd10b2239ee0777216e190543ffc7d5e07e647efa164473dc0eee42dcb20a84c38fa9c1dce8eea42dcac718250a33a9173c79be0a6a859204bf3a4582c9386d837a039e9917c2e7811d66af20bc0b22f02bca15e113ac855a6461091f4298846f0d604247d12d6120a151ef00e1a3c0c3e051d8e5e07d0687214723a1c910ddc0de6037a01ce80e8c0e1634e70615778528830cc504015f18215e50af086ee055b0383c530220ba0bc0866447ff8311c0c48062503130339819ce0bdf033701ff17cd6854905478a6d94e4c14701a3c0c3e1f330f959f2c410051bb68dde437821bb81bbe06f10390838fc5244057842b6221780862f8ce0802be4b105d0401455b015e50e44872446ef81bd01c9e0e160587220fc4ebc247d7c70872147232391d0ddc06f106f301cd01d0c0e6f149101d180bbc866242ec232ed097204e07c67040142bc2217808622b13038904f982ee215245dbc376c0e74a3aa341486f8437881470d7646ad82520275e53ae245e7c2c1d3a0d4297ab1a8d27d80e01097e02c838138547841611bfcb7fc0e0107484378bbc183a421d250de20de6073bbe1582c8399c8afeac8bcd854c8287734c8283b6410012e522efe109c26ea11fc20ba123e853002a525780094288b77c0d047125fd0bae047fbe00848fa12855a9c0bae23e939d517750ac6031806ae54be22b9a0a6a8fff7beb0bbf45ed298b52a4436ba1a2e1361437321a401b1c06d2036f031ed0b12102e42c02223c2e4c1001123cbdc1440b02338092a078107872f7307b9c873a473b239dd0ddc0ddf037881c641c740e5b074383a581c7e0730038001d2079d83cef0f1510440efcbdc5839b239bd0ddc06f1039d03a380e8a800e4006874646f301c292bec1005123ebc46437881bd80df007000703838380e180712071b039581cd60e6f073f81d080e90074c1eb623a1d0e8886ee06ef8376c0e7407151e223a94829aa165479023b6a177e8bda430d29ea836ac1fc17b1aed6e796686343f633cfd0a6b047902572236c244424790dbc8dbf43480349c0d480d461ebd892f9d4587b69e1b0fce9e9c8ee783e2a10f03b84247d0cc88cea541b22e5c0a500bae0250a11d80802a4b8425726aec08402afa11bc12220dcc8dce46e7a1a400d240d2706af01ab81b5c04e54272251b8777426ee72aae59a0cc8bc791e9a81f181d740fa703f403f380f8a3bbe1001a1ce91cec873c43770377c1bcc0e0f071d0396c1c7e0730072d0f3b00b343d3806752f5310b2a3d4d461dbcac9e3d8cc6848fa14d50cc88ee744fd0f4e50c2a0cc6433e033e817748bae0250a100513ac89d744df020b908424e366d94f0be0cb40662461bbcb3820022efd0cc8bcff454b8153015340a9b03ad01f081f0e0fba07df82f1c179c2003439d239d90ddc0ddf071d0396c1c7e07301e7603eb90b723d0f0675219680bac06624330a2ee90c2a0c8f02e2098c02b8c33ac7a16077252f70f5e829aa27e80878097e02b92a3790d828b9a034802ee90d9006e64f893cfc5e76b99c84fd116c9e6d214784006873a473b21bb81bbe0e3a072d838fc0e603cec03e4216e46fd486157909040143322f37019d4a836464d82e5c521ca90a4330a30ec16be05a545a722c1808442afa0cb41a1e793906645e422185420888c3b061b81ce91cec873c473d21bb81bbe0de6037a0396c1c7e0730072d0379c794e3cb912aa8f20179380cea54930a0d973b28b970330a2d7c52148b060b4b066442ca895547950059a1e56a10050cb405d605b3216d108602b5e19d4864e031b0812441d4e5520c6cf2820c6c07d21bf5216e40fe4bc9342ca8f270506ca90a5851862e832d017580cc28bba5cee22d1834768b66447f0ad7831b0f2390cb40b2f5a268661848fa199119d4b9d954930a0d91734066145d70d180250c1989198c865a78f709fa73d705355bf5216e40fe03c481dd5066452aa9ac88200a247d11ac08d7046d012781d3e078203c281e440f28081b040f83c3d4006873a473b21bb81bbe0e3a072d838fc0e603c52078b2e76078b406624663232dc0cb4a49a0c2a0c371e2983b690b2a0abe056ba41d9e240535829aa16e4789c86157897066443312dcb86634c1a10b2a0eda44fd399d9e1f06d8873b81d15e214235808d897020bc0904403312a208663434b83aeaaaaa3cdcb9d805f7232ddcf8416e4543886e60b721fc2197406500cc3053850f905e0465b830785b343c380f8adf3e123e8e8e43a521bb80de807360381122f8593399d9e0d8755826f0c1bd0e20871143770377c1c1e0e76191789d684cf8293853a457f6134c177313ad073a473ba39e90ddc06f1037a037b80e000de72b8712e6753f0400429aa25f836249e680919053544fd025f9a364261d90646ddd0de2a72620b08dfe438021c090ddc06f1037a03a1c1cee074a3d07091f4332230f8147620b81d048741835d8905815b421bc472a8865a03a40126038a48cea4f41a16c834da1e160e750401439d239d91cee86ee06ef81bc40e420736074381c181c7e074815b423319521c39dc541b22ee90a68065902d202bbd0ad88430042f0976836421b250d200692069d01a45a4f4e4fdbf541bc1c04c1bc126f60ddb46f3a1bb80de88d4208008bbf42160136815cc8bfb17b50ac70453845b124062c5e756e8b7b136804161ae6c2efd198ebb0f42f4030fc0f500f9e03ef01fe00bc405e5033403f5d138e0d1e051d8eadc0fe085b91bc821855dc841b790dc2869006970347c0d480d3f211109e71dadac1d11ed486f1090727a48200214d564fcb77215af8a8b00d20144d4352035a80d900d9606e381b980a7817024b3c032bc0d448d4643490349c1a6c0d5a035c01b381b4c0dc6034f0118108c2bb605db10ed90305a91ef056d867e42064325d24c0140a08008837099d2d644a112325d11be1049216b053547bf2146864fc8690068f81a901ab60d6a035d0371c6910144d429c814f0766489fb42390943522e286a246a32351d0d240d27034a81a781b0e3b391d9d8144508f2e526080084292a150cae5d99a16a80ae4859c08f7b7938ef33b2482002ec9d195ca9ca423e0351931aa9c424693810a40d3c45b263b08a1e447b150a8200211c84a1a91714351235190d240d27034f0ec41191e0cc6433022ddc194c0fea4a1125a79209204292a032d5b6f270bbf4663aeac50c82064206430321c1eae07d203f081fe81ffc0ccf07ed234780a383ab703f9216e475f43ae60f810400429aa3ffc0a3431e2193f2b5905ab614a818ec21a4008188a5a036281b201b4e05d51cf28229c158e2c5e75c49058438021bc583a4247d0cc8babd03fb2b5910ac431fd430a8eb050de20700038601c481c6c07480298013784f48054a44ed014a0149e306f427c233a90942845c04b701a140c680a2f58a60eaa471741c2409bc04e844cf87b685bb8a48919741b48037884111ca542dec4da03a9f482c01bc43690aa067526936146e7a349c1b5c13cf6f9f04005d51891e83770383c27449b4082c413a121bea7262066383e125e84494258820d9bfb4a7254ca4e9150c2a06624743a1d190ddc0de606ed81c29d484e86029ac4110e834e845c09c3f3d164e1fb2080289d644eba74192e723dae6fd0178208c284604447011194bfc17810cc8864403228323874e8ba1507edae8bc74c80d1e0bbaa3a1d0e8c86ee06f30376c0e14e88a080085355d32a14e40a78053e09b0ae7c41b9e86e84693834b81a4c0d4f08d437ac9d23216d81a3c0b7e05bd82ddc0fd28fe647f7210f0678e8535430a84f3d0cc086d5436c252611d0e87444348034b80a3406ee06ef81a840d2c07c146ed838b80e2ac0427474e852434811a86aa706d546d721b610d200d270697034e80d4c069674470401468f01985187c0e8743a321bb81bcc0ddb03850391dcbfc14d50a72053c029f04d8573e20dcf43742349c1a5c0d2606a7846a13ba4e8541fb68f6e5d0d24d851b9ea79f4693b9679c07a1855d0b421dc146ea5a62e761006164e07e95ccea10f073be4f3e080285e042a702a781f6c0fbe733f173d08030ddb46f3a1bb80de80e0f073d39f79496341888f9863e84eb2275d356c09be6299063202e906848377037980e74070a5feb05e04d5b05a004ebc2efd0bf405f9140f15080a6b0c1e16d539ba733b0fff07fb83fe9ce8c1b551b5c86900693834e80d4ce6e6177e8cc74311057a831b1bab82b10572868f2afc836aa36b973881b62123e87000737b998831b23d182f023278357c2d3e172e05da0d21215084bb4e5a5279e86d546d721b610d200d270697034e80d4c0696738b0650198d109f662906900693834b81a7406a6034b39b98200a211855f4c2643bc4c2643b8ce6b49e7c49edcd14918c5dd4383d0e12870a437701bc41bcc0e8e073781d18521c2eea0daa8dae436c21a401a4e0d2e069d01a980d2c127b084f81181359c08a7526f37dc0fa930990ef537dd6f9f076603b4a01d83bd21655cc14496c5dd41c001cde0748540539904330a2eb833661d16123e86614743a1d150ddc06f106ff03a381cde04a1550122ef90b981fc64b2037fa1a3cb8de163c797e08ece5e60af2857844eb2275d08620846105d05cc2f0305e046eda379d342686ee037a01c841cf41b2702bca15e10ab40c2617dd05e0431b37e09bd42869084fc34988d442efd56c086de46dfa1a401a4e0d5b036a8357c648004e44272ae52013768bda456382a985734c89c8dd4247d0e00070c0389038d81cce0e6f03a106b7c250c1654b63c1d14331423d9bddc1001177e860a030601368304c181705732107820642efd198e8ada1c4ba19040c840c860643819a81e4c0bc602f3034786ee00fda458f0e26c71b4b91d03bca1658724686f10380039bc0e901b5f15011b158378039181cee1b270db48a6f4d8ac24790a6ab8e1063f2319c12fc08771c87a347d1a4c86900693834e80d4c9bb608008fff1a4f2c9c86ef00d3a469da1a79340c84e5434801a481a4e06a406ad835680d9c06d11c77016e971e4040c44dda10781074048842d0a11e40b8c413a08008402042b0a43c4cf4100171ca09bb420102b3c10ac099e424422378d4fc10012ab4847c041d0488836f21b850d200d2e068f81a901a7edfd614760c3e1c3781de5080085354d40a6a4c0de2097e074d8e2d11a3e8691469321a400d240d27069d01b780d5c0d760353031f918bc07b65b82874180f808cc65c4e81fd93f621642452b852d9143e88566dfd040048d40d2790f6c8d3a469fa1a401a5c0d5b035d01b8418fc8c5e06338dc143a0c07c046632e2740fec9fb10b212295d8d7c16a40ca06c560a6a89fa03db297b83bcc14d5177e8cc75c3da18800c420cd6078f834786ee00fd7458f018f10dbc86e14348034b81a3e06a4069f8e1fd13f40f6a52f70eef9c3783bbd24f636de693d386a43c0034786ee00f8e492e0e1cc70dee0420a6a89fa07ada97b83b8416581476a0ca4348155f6f51112452e9380014cd0e199163ce16e0a6a8a3b1c2fad0614ec809fa02c7380e851d830f84ec829150ee90af71c21828ec123e8c3e0d40a69f839161a930e8301bc464288cc6438601c481cce0e6f03a10126014cc246202a522ee90ca06b6e0a6a89fa10d207ccc56c086de46df21a400d2406ea1c06a1001123c85354332211a008d20a3b061f06a0535261d061b8281bc4198cab68477f239bc0e900c8f06530dfb5143e8ceb0314814d819d4867a4343284682a40401926f66bb2198e8cd75422a37390d241b526f34331e3e1e350608d437cc83b82dfcdc06c3f5dc02414d512fc11a86fb51de313af0709073b857f5645e778e0e12dfe20ee8878807c70db29be7c1520200c8e8e43a421bb80de20e0f0378039ddbf4c557d98a4715829ac557c24f6d27a1a3e86964348034b80dbc06d86dcb06ba03730715482043479befcc8bd8504134009a26b66080285e042a702a781dccb20a648d0c1b0c6b32536eed16b8682f3506213f07d64593a9889be9a1a401a7406de02302db95114e537a1a3e06d51a4f24809b72cdee03e1e3507020022efd08c088a7022a8a4dc6f768690036f031f92ef28630037422f691a5c21ce06a7b7a982002347c0d48dea608008535468b8150026c29a78037321ba10d200d2e069d0353c08c088a7022a8cb20206414d54348379d42a004d850dcc86e84348034b81a740d4f4ee90cc75aa9a49ed0d488d4f4e4b81a401a5c06de0374176a86ad01ae0ac84319c4f542efd198e8620031083c7c1dde8c7b436f236fd0dc295a843480349c1a5c04380352036181a7e184f15d5053542931194829aa2978174e25aa1abcb2701abf051c6ed70cc74d010195466bc35e95358d1d6522a8b270da41b2788d424e809b0c1001123cb44342c70d8616eb288cf0234011a408d40496077b81e101e3e0f260403010180922712a123c85354663a19916dbc372d451f814801e6c0f8603e801dc113f411a8421e0347d0d22869643e2a1a400d240d2e059381b781aec06d807c72db950a7c0c3e0d40a6a4c3a0c06f11b828ada1198c874807b7a3298143e847c03e521968d64414d56e5089fa053f01de5b64c14d5177e8cc75b7221908190e0f5703f0817980ef2887708d4210f008640d1f4348a34990fd0869003490349c164e0d3a036f01ab81aec06a607ed2dbdd0a72053e061f0dbf80f80b1f00d40a69f83a0c06f115b421c300e90da8a296c8a1f426e211e408ac104e44471f1a829aa31f918ce04dc03db230f835d8a7630d3f01bc43a0c070c03a40ada16d4407c0428d09eaca5b45a845dfcdb286dacac530773a2c9c593a1dd20a6a8bbf4663a18800c420eef44fd0b6748d4414d56d9289fa6d95091e429aa331d0a828a5a052d824bd19ae8b8f35c3350623510400448f214d51dcc076e1b4da14e40a7c0a7f09b0ac3c458a606e646e721ba11dce86900349034b8187c06a106bb0353c35029a7e0d4981bc43a0c070c03a40ada1194c36a2076fada8c297684191b38848a8d770400826f014c02d500cb6032e027683bfc738a0a6ab692453d0146858a60edf4773a30f863e0d5b26d062c530773a2c9c35029c8b0d3f01bc40e1807120733839bc0e8407481b370ede829aa27dc14ec0ede5b2a846b41dce8b270d7621bc40e00070c0389038d81cce0e6f03a101d21b37411e4125e84a230911a93190a230f814cc24620e83059091774a45e55b4233190cb4065902d2086350e748e7643770377c1c1e0721071f8275915de89be0ad9091e448fa347d0d228d26434801a481a4e06a1037481a700d8c0dcf1b1aa2b6853a0043503ba215e846f4845944af012c409149a814e458236c0de204a1470382e6c0a528a26198e8ee7459386bb10ee886f1038001c300e240e360733839bc0e84074803a6030f84ec632144e830299848c40cc64b2122ee948bc8c8f03400171046f0488e0a6ab5dc44fb827e814fc0a7f053b029e80ee0076c077301db80ef20eef076f2d7d11a3e8d26434b21a401a4e0d2e035001a840d8206d2036f01ba41b9e06d81af022efd15b42d4c02ba289f8c1041001123cb5e0456d0d1485a9831b54348034dc0d8a057a11ac2d7851b0e869506a38245d085004b108b32e20177f091f505c0c851093061220800891e5ae6a233c08d00496078f83c9837581b8c078726e21164e0d464f8c8788829aa331d6b48358c433503d5c0fc2077944bf014d56b7e8d1f43480d6a593f414d56b5607e8459383f6964e4349e43db234e90d2006a41ad8a14684f481f02122ea7a403e0258a908f204a2209d05355a76214680f80a7a40f6d11ba422b119a829aa2efd198e86200310833580f5007de0777a31ed12fc06de4370a1a401a5c0d1f0352034fc6910a774029f014686ab2984f23fd05355abfa3e181dcc897e1ac1a14f826c291c264fd355303eb22c9c678e1f520a6ab546453d814f80a6a851a1abaa3cd81edea7a41eb7355e03b703b7d306a31f01ab328dec1dce8c3e02980741855f8ab684663214a143ec1dd1164e0ee742ba22b1830b8858a02c4a2ee99e38d54c6ab2879e45938f3f9aaaa2c9c1eeea7a40f630f7653d207b08663a86906a908690069d01b784ee88c7f46a7a725c0c5246fa0d4806e6650705355aa0a3cd80edc897e69050bbf5a7f01dc06a2818351a9c21a59304ca1ce5c8135150773a2c9c0ee8b51d434801a900dcc13610d7b236fd0dc08d27034a835180d7c048c5a92a293876f424790a6a9c8b190a2abf112bc0a57090d092f836f0ad8154380c3e077528f840ca01d06198d21c361e1053542a0046c53b4086a443532353d0d200d27069701b781b5c06e82ef329a624f70d1f469321a59304c86900693834b80dbc60e20800891e429aa25f869b68af705938d209092407c55a762347d0d20069a069d01a8408c291ea091904005a7221a791a4e0d8605752a8bc23de10320800846142302898d114e0d87420621a54106cc71a69a8346a1a34242bc22f410b313b71277848f2331d69048a3f0290012500cd20f8e44f38d2911a3e8691434801a481a7406a1036f01ab81aec06c9036a0118508c08917445383d6d4ec60bbf47ff8271c187c1aec4e8301bc434fc2b6843a4032982d500f6f423e028790baa04dc430601828162c8afb18f7349e434f2349c1a8c0f5b53b1b49d9307840082002245d09188c3e0d762741834fc06f115b4233190e9016a807b7a11f011ec07ca420621968196e0471149307c886dfa1b851a4e0d2e06a3034fda364247964fc8690035201b9826c234764370a48641a5c092f469f93ab94ce8c7e86bd235ed0d7c8690069381a541a3e0d46069f0245d687a12320f8aa7481f1d327e43480347c0d4806e609b08ca0c65263f1a0bc086644d6681a18345885d8467fa32dc16be0b0605f7216950e7486ee1cb706d5436c21a401a5c0696636b066445cb0326c348e0bba4d162a2d919d48d0f02a11e2d992f0d0cd1f0c0f9b03e80d0e43b84100108c28460441b12249a0c01f1508782d4c07c72a8fd4ca41001123c85355a0e2233c08d00469023501e101e3e0f260403010180922076c4dd6027e8683a0f0e4dbba70610de2cb0e164c97160a6ab37b453d014f9a074a0c41c6c0e6f087ba1779123e866453cc244f50d10578a0a6a8bbf4663a1468677033f0464301f840f80b2ba03f92ca000fd0b3fe4378839dd9eec1c001cde0748087baa6500bbcaa0202e203f690ba207f658f1a154823d2b4b2080285e059f321538153c07de07732cf1c0fa8b26252d533c359f02ca0065740fce45931a8699e38ca0067b83dda0e8ace3667aa104419dd01c001c6c0e6b0737b3cb839d239d91cee86ee06ef81bc40e320736073501c000e9005de55010c8343d842c983e0c140a4824ae19877783b7d65000ee754e801dd136902994482201bc40e8ace32090c33a7077301de41dde3300468fa34990d2c86900693834b80dbc0dcf036c0ca00588c3b9e2350843c068fa1a451a4c8696434801a481a4e0d2e036f0367c1b9e06d809320ce18672887d4593132678bbd2cb0d0de23388073b81d141eec9044066321989193e064e27311b774378b30585dfa331d0c840c8603f081fa1187c154b148f015e135c61fda0a6a8bbf4663accc10c840c8603f081de513f4097e19afa46a10878069143f421a481b3e1b77461f0552c523c06f102bc21fd91cde056105aba17442ef4cd5d65868592059301bc41fb487e843782995993f21a401a3e06a406cf0cd180fd08c3e0aa58a6600af0a91e07ed215840fecb27218ec8b5b82002cce40818b33f07ed2957865741fca36902994437881d145206308a0fe5091e48f784649234a8aea425883619125e8d272f59053545dfa331d66268620031081f781dde89fa04bf0cc74664632801f9d0b26063da36fd2b508d2708f795a988d4210f01a3e8fce43480a6600dbc0fd742c90c7b893da774829aacbdd660289fa021e046a1660cb267472321bc4532832c310d207d68d410a650658621a419400fc6877332fe88d68ca00773cca0035028ee743788a74053281dd2593cb33e080285355962a27e814fc3212076f23b9865000ee756a601dd136902994482201bc40e58073103a28a40c1dd4b2dd4417820b9137c099f64a90400596a21a851a8e8690034a8347c1b0e2a2f0819048c448ba237c11de14b10a2e03b7d63c23bae0a600a2f42a5243f071742479125e8590209332b5077332c294ca1382995d03ba9543832bc19400b864773cca00552c3b9e36be86500378839dc0e8a413e0a6a897e656506780a83040142f02ca790a9c0a9e02c80c9f90d200d1f035201b9826c2328303eb2a6510de20e4614b501f51231aca4e64d4328002c80c9f90d200d1f035201b9826c232831948a5ff1370a91e20bc08fc64da40a651208806f103a281989198c8c9f05f72309c64a8899f0f610cc753ba27c209dec247d3e26a0c20800891e469d01a8408c2846042462245d128e08360214012c485141a851a8c8690069381a900d3c9dd2193e064e3cef0590022b045e8230410050bc0854e054f015d83ea430f80e428e464a8a0e4783d403d5c0edcb259421e152089d8a54810e128ada14cdae088a8b84e8845d8c8286496879e4d05a1bc40e12051c2763040142f02c9110a9c0a9e0f1384ba03ea41471910c14d50c52052534791c9c177f057942bc2c8e9108c060551c50401591b013a5086220ba0bc0b22f02bca15e109d28aba030a0bee8d2405e082ef22e5c96d411f1643c58a9149c099f02262a06836f236fd0d200d27036a8357ca37c9d9034fc1a814d498722c0de206f8070701c300e24074203a4081243d84247d3cce12860de086f113cc244f514ce57a648c244f60b2ca0ca0a6c287a1ffe0ada18d3a19001dac079407ab81f480fc207fa07ff03fe9130ec792080085744360a1b090d200692068f836780d9c0b5b4242823dc27b616821bb686f046f3a1bb80de206f4074381d201cf41044066326c6c331434798dc416451bccb56ca58c178119741c574330a1989183c0b6a4328059a91ef848c848ba9b4450fc1005123e86644b2125aa00a5231c14250a343c0c6808b70d0e8231912ec8896023f082e86a3848c85bd82ddc0fecad640fe5091f437c01c001c6c1cd84250a22dc14cc1af1118d0a3b636d05952d0921310f6d0400435081b0409188aea551791b98a5b2287d10ac13721d1c8748437701bc41c1ea80e0a6a8bbf4663a3ffc62b68c3f03100188419ac0766076783c7c0f2207a807cf01f780ff007fe07fba261c63008a7e053f829e8163e31840200218f10dbc8dbf43480349c1a3e0d4606c31ea788d6a347d0d2006de545b317a48d6a347d0d2006de058f8c7b829aac5c90a30051a07bf234780a6016721ed50400458f831ed0dbc8dbf43480349c1a3e06a406a30361823627a9e0dbc8dbf43480349c1a3ead920a6a8a6e051b8146809e8926e13750fff184c81ff01ff6076403b281e381e3c07a603e603e680fb80fef1872b14887ff9a348200a1781134c04d253273129051d83ffc6274b0e046ff21c010ddc06f10707839dc2ed29a2d589687b49897214d51ffe2a3e4378838d80e90168454808c3ed0a94851a34d70fff624b05e0506b2134409c42fba1ffe054502a30c4881facaa7c42c8a5bc987e2247d6236889b0294882e025f47276547c86f1038001c300e240e3603a4027698774247d0c6c06f8039301ca01cfe08c6457b022dc0942895b052b025580b108c5b4d6c2269c0e10920d108f06f1037801c241ceec28258a6b85e177e858e1722b0e8874721d290ddc06f4038c81c0861c0152a56e214d6163e18356111053547ff814680f7ca9010941306f82c7060d4439ec2220a6a8fff053f81ed10a38c376123e84c104bf84a1848fa98d0614e889b1869a7275116c20d6437881d21480c1005123eb0bb18610c319116e08b604172134041ac86f1038009e74d2f423190df28de6071b95d582a10299c540ac28e080288b604f7057684174247d0cc88ddb437821bb80de20dee070d01c640e0007480463222dc0942852902a52299c09ec0cea431604f287ff83f5954f885914b6b06f8038001d20fe4c27594afe275e123e86f04ab5a1bc409305766130e308142c701654403a261d183401f581fb60f3f07c781fb00fd40ebe60eb25704d69247848cfaa2f820022efd0ae88aea570ca2b181076aaae60cc306817050b1c40fac0fdb079f83e3c0fd807ea075f01471837497b83d8c1bc00e120e770d16a6c3cbb4c14c098041ec560d6972a540b06f80aeca44b823343a7c58e21e260802891f457b8bdd50a303028420a0105411ac08d7023601278127c079203ca814d51a3c051a077fac0b50de20e3603a40c0e860928c3b04d30af254be4275e0bc08bee439d239d90ddc0ddf038a038bc607a051642a5214a09cc419910a840532351b0664427081970186e0a2e471721bb81c1e0e870274219810c9c0506251105e0438b01c601cee2bc95797302043ac83cdc0f880d1e12aaa1c6555d438de0bc08664580d218900a6a851a3089053542f02199160028bea05f5819c41dae0d1e028d1843820021005600e082e42120138008188a2e42389df58200220bc5892040c447b9b8892af9775868f0247d0cc8aff442e0817081d8e07a407db02eed0e6caaea0e711b0a13af0906029aa14685fc42fe914ca21bc40e122fbc09d89e59865d2c478200a247d104c08270221022185ed011920802891f57e7a2098104e044204430221c08c88dee46f7a1be10ddc0ddf037881ce81c36070912c5875585bd8bef05f948f2e444daf7797e327cd8576c2e065f6b2fc0048fa7cd8576c2e0617d004a1848fa12603e6c2bb65f77136c0f75091f57da8be805f5a84a144b72ba68200a15085f5e153d55d3210b96334247d0970ae9a123eafa00250abe990ddc071917d1854a838283a385a9c4aae1bdc0e0f0743af9786ff21c010ddc06f1070781c641d0e0e7717c9054a8200a45111bce86f4073d0b1792ed2904415e2101883322bdf95f0c0515465b033a90a5012222901066442a1014c80a620cea424121938271e37de145c8514465f032fc0a8404e852f9050882332473c9d8ca7440802891f57aa0bc8508280415049f01e480f2a2f69444d877e96ab2f5e86f721be10df286ee0378837980e740e8e03a281ce0b65411991bdc8def437c21bb81bbe06f1039d0393c0e12bcf60802891f44130209c08840886044381110127e04a003b403b5c08c88dee46f7a1bb81bbe0710039d03a381c360e4f179a075582f02411058888a3b04eba26fc17dc86050d6c0b0e82f0219915e580cea579182fb914ce09bf13df0b9a03160b0f82f02bc8c17dc89bf04f7a13e5150c96ee18ae04d109e30401448fa14d50bc0ae6d453f0bb310a9c0a9f03c203e180f880fb607df01f88227e0f5f423324be11bdc8b9b05cb01bb81f5e8dfe038283a3809429b6d08030257814cc08b704bb223bc5df0843a021a846b52144ae9b1a3f0a3b1772811911bdc8def437ca1bb81bbe0de606ff03a381c9e073802c32a808172c07d947d7a52615f64247d116e0b1f176d21bb81bfc04a15575a2dec16ee2ece1f5f091f433221c641c9c058645cd02e6c09428702437a01d282bac33aa0fb2abd328212ec8479b81e905c765a120bc08664574b8babd188e062403128189819ce0bdb089803dad4a4a86f1038f011991bde8ddf070d8393c09e28b0f458721340172c2afe5d5a2a3854f10401448fa19910a42052205238337c0f5c889b0233237b91bde86ee06ef8376c0e200740070dae9983480237cd94495b94ad457da0802891f42f0219910b8205c205c3819d00ff20ff607b3a226c08cc8dee46f7a1be10df286ee06ef81bc41bcc0ddb070b81c400e740e4f038481ce0161e8bbb462b815100a900bee48c585d31232e89bf04172306c13b608b609f32e6a468f0b7e15404b9890a3c0f3607c301f380fa22e2c57309006868f2e59848fa3a390e949239437701bd01bdc070254f7091f43322b8c95bf02e4f4290814881e6e07c407cfaafd9724a3ef80fc42aeb08b0844fc23342efd5c7c8790058f860d4235aa1cf034b260991a5c063028a12e3843d60a6510de20709051d93b19719a40a90de20745051d9775947c29c29715a3bdc0f02078403c803c9c5bf0ac86177eae1e49b0a1b991b9e8690069381b041a4c0dae058f815d143866082163e183502ba22b18551c61720800ae14177f040045dfaaa88163e183515e30873c426415d20e6c87384377037980df2b54a403a85910ebd075216a60f3f844d011991bdc8def43770377c0e4a0e3b072782bd80bc08b9b044d0ac90974c2479198eadc1428f028fc0a400eae03c001e080f320f3603e103e181f2e0f9b03e701f400fa207c545bd82ddc0f9087ca458f815885b9e91ad468fa349953a00a3b03480349c1f1c86c103630ae990ae2857a02288155110b4b5300ae88f8e4360a1a400d740a3b16e1a135809bc0f6f423e050e95d3222dd6334b6c10988077c03cd01e701e8e0f4e07a781ea81eac0f3b458f82dec16ee07a043d12b1b0bb7c2efd198ead9c42f4818800c420766078f83f3916f60b7703f823fa9163e0c7b436f2ad7d0d200d1f235b263118f72d9843b488075163e3aea177e8cc756a5a2f580c8006410321032181e4c079407ab81f480fc207fa07ff01fa116f60b7703f921fd95ac88435021d046b51a3e8691451d81a400d2406c106cd8367c163e056205ada15c516ae847a0242015480ba210a2459fa3f69094405c40f9b0ae991776abb6039b21bb96a74100154582d5b0206223dc0aca0b5b46cf2af046cfc11c40aaa05a04e78a47c86cdc11991bdc86ee03928af68232a1199112e089a0200a5d3848fc2bdd53e41001123c8b7b05bb8b489102c08ce0467811a008d2046a077b81e040f080f1a03c803c9c100c0406049303c390f149bac078ba2c7c0ac4183502b8a1550cc6411c439e0b492080086c1436121a400d240d1f03670103108e20555167d2d0f454b01e141e740f8703ed03eec0fc0b44a123c8ae74360a361d0d20069503520351d417c28ed419c237c171c2cfa58508401567ba3c181e6e07c407cf83e980f8ca9d0051d83e3d4aaa8719471b238dd0ddc06f106f30376c0e740709037c8b0ad6224b3d059e6ac530fa92c531e1f2c4316380b14c0800891e429aa3f1d0fc88fc644e382c78593a2c9e1667a14f026c286e646e721ba10d200692069701a841aac06c906cf81b901a9e2cad0a5da10600832048a423d024bd0b8c4bda0800891e429aaad81509a06de46df236fd0d200692069381a900d540d9e06e38363c0d9c0dc606a30b2b429768418020c810680914847a0497a171835fa858242d1214980a480628192f0400448f214d5084c042504278122911be092f45d3025a90b5c8b1b452f018c0657c11f164cc14d50a8011b149cfab60820022479590e136115b021b791b7e8690069381a901a8c048a42388237c08e414bb4497a2138d02c1001123c86e646e72373d0dd0869003490349c1a5c06a106bb01ad81a9e048a42388237c08e414bb4497a27ec109c55060b22987658a60fcf03f481e7814762c5755d321005085c045a048fab1790ddc0dfe039d012855888889a2e710dee070781199139e89d6444d030dc80c410053e6c2aa415db082e88d6a347d1a4c869643480349c1a5c06de06e781b616234236c09a4142a09bcb116163ea6020a601456147668b60802891f4332217040b8407a403fc83fd80fca8bbb439b239bd0e7086ee03788379853a00a3b06ed81ce80e1206f903f5268b508ca8466421712318200a247d0cc8ac0515f8a17040b840b87078d81e901f6c07e547ef23f9d1776aa1c15160af3457a60736473724f510ddc0ddf02c88376c1c9e07ea55f5a10900aca082e4573a225c0aa2161a08028f06079b81f100f8c8f9643e4aa9f554582a1c15f5a109014762555438ca38dd0ddc0de606ed81be49194afa51f9e8feb43f8aaf3457a65c0e0800aa8c08192b7915eeaaf7d57c4078c07f701f655decaf54200433a90c9c19820fd207d457b50faf078b03f995dec1001577a8f0f478b21e3154582bc6081906c146c3a1a400d2a06a406a3a9ca829aa5264ebc42fb909c277a6134c0c9f0a150ddf0e890b1f0c1aaa2f82f02309c0a0c19820d200692035081a954e54aee954382ba71f8f2b8855d3aa89915eea9ca112e046646f7237bd0df086ee06ef81bc40e4a073a0727839f80e120af615c8176994eb07ee8200a178108ca9f3606f7237bd0df086ee06ef81bc41bb60725039d0393c1cfc0709057b041102ed289d655c805634417410050c6c089708c1021180b0c8b0e45cd0c5b820023f1d0fc8ab5f1516028ec0818842415b003f192d0886f1037801c241cee4eda55442b5907e3a1f911f8caa1c15afab60851d9e5982a004d850dcc8dcf43480349c0d420d5e0693276a861f028ec331419910ce49d9e0d480d4606af846c53b542c78d7b41b791b7e8690069381a901a8ca72a123e8664468f0ad090b8205c2076383c6c0f480fb603fc83fd80fca8bbb45bf01cd91cde86ee03788376c0e740e460d93a8e88200a247d56568826041381108110c093f03b403b5c1d76846446f721be10df286ee0378837980e740e8e03a281ce014765222563c0fcf03f481e781e1e07d4051dab22855fa1808587c7cd83d84a6510de20a3b350305e0433222df855ea2b1242fa0339c0f240a3b061f040a90de2a6d20802891f5581a1050093c0795051d830f83502954b02bca1bc40df010f742c21ac0848fa199155f68521029103cdc1f4c0a3b34ff2af9451da7678da40abd914765482364ea646080285e042a702a780f0c07c407df01f8852d8a6520ca01696113444360ddc0de606ed81be4b19410050bc08664556385a1119d486f105cd01bc00e120e770417258c9116c09be06f7237bd0ddc0ddf070b81c400e4a0e4f15648276813de8a8604eb26ad892a4226c0c5855f614ce040142f025a110de206f0073b820b92c6488b604df037b91bde86ee06ef8385c0e200e1b04f7a27d913b486340d762226c17dc8545062b813444f342f690daa8dae43480349c0d4206a623e106f0437896848200214d55518854009b0a1b990d2006a103608123110760b1f15d52a94153e2a93857b82c7c54ee9da04c1a815d10b12058a43db2a7748d8a1a910d4c8d4f43480349c1a5c06de06d701ba153fc1d15481c28ed2a8c2c7c2ef276821f1e85914e8904654233211688de428ed52041001163e1b850c1a859385754a95854bc2a60446f81001123c8b1f0dc2860d4122e8574551782b182144840c4c2e212c40b12899609188b1f370b0535425e025ec236290a2435221a400d82a8be0a6aaa4844bd846c50d4886a643480349c0d4206c106cd81b481a4c06cc548f0b1f28930cc747ff811c40aaa09164a3401664a2fc5a110de206f00384839dc2ed2904412bf89d682f0219910c880c8e07b725a110de2051c038b1a38858f82b1c2ba42c7c31e4347d1a4c8690069381a840d4ca72a0a6aaa1f42c8895794c3a8540053f1b39879f83f6c537ca8320800891e429aa150026c286e646e7a1ba10d200d27069701a841a4c0d4f02462a76048bc1ec52e54051c04cf858a9225c1a5e437881c241cee9b06123e866445bb9662848faa7790de2071e14f8237b91bde86ee06ef81c401c3609df42a1014a425f427be123e8464445b812850a5209df470d2386d1c3c8e1f43770377c1bcc06f40392839b80e0807294005091f437c01c3808c889df445ba79d82388237c8e242c7c0ac418350ae923df122f251913bf0b1f403b0af702c88807530ec2c787eb427684f7c73ac50fc46c4d98c247d0cc887000737841610b8205c2176f29b94b47858c9534e5d522d3a401a080285e042bca6d582bc458c92ce0975c22c306f1061f010050de007090723027590af0857942189a6483480347c8d441524151e2999176f0b9b177d06a443532353d0d200d27069701b781b5c06e82ef506d5037317798378a9948593a99894188e6f947c0a6510de20e4652db074853051cc2105d128f1bcf2915547c040191d1c8748437701bc40e420e7751d105764390a39190ddc06f1074704019440c10c44eb45de4c1341154114e428a0bc092bf4743a1bb81c7c073a02b602fb90ab42bae0bc08e7703a286825364e065c0a408cc6873ba8ea837883918187c2bae08008bbf54a10a50008c2846054a701154114e29370a2c8a5550c60177945ed253b41b7e840c46938357c92fc100118fc982606dfa10311a4e08372ccd06e646e72373d0d200692069381ab01abc06ae0693036b828b29dae1a749ee53d8f0460448f24130114c29370a2c851d424209049125f0400448f236b90db08d27069701a980d2c092f4824840c82a4040191d1c8748437701bc40e42a0b60bc08664464f0326c9ca4247d0e000e6f0da68bbe848fa552c369486f10380039bc0bbc85d605d71e84859386d205102a8f8037883919474411c824441991198c8662464d92bb848fa19910bac0bae06752128519365a22172c1df4431b0664468d81a30675416e416de1f924dc09e6e02dc07a2891204888378248310de2070003a406db487bc331d19ae86e64348034e80dbc046148630c7f82f026920080285e042bca15e10ab40ab60db00bee82bca15e1156e6ad6509e1f561f4e8ae64360a1b091b0c9817434801a481a4e06a4037301b380d3c0dbf09b08118508c08c7f448f2331d0c640455066ba24bd19d60cef033b01288128e28b442d0841111f5c8e7745cb01bc545b42479129c0947167d091f43802029848f214d512fc28a002b921b051b0c8d8743480349c0d2a06a4034f0351c08c28460422a824bd128e27a80919091e448fa19910b7205b807d721f61172c26d00f3721bc41cde074805dd21744175c05d60250a33a909440ceb13d1024bd0d4a8d4f4349034b80d9206e83569065c29030cb729030700073781d203d5043de193e4e6211762858430a814d52362897b035221a951a9c8d4f434801a480d2a0d2e034d036380d3806b40364835980dd004ec02240160115fe86290637017103568858c42e886035177491fa4737a1358ce1414d52362897b03522353d0d200d2e036f01ba13cdca0b050661dca198e86c84364a1a400d2406de06e7280982e20bba848fa3ffc0ba205d545dd2257892dc259c2c6424bd08f40ba60b590cc7436401b9819ae85d235690664473781d20adb484c47af440b10de20e46505b048c49ad89178f8b95fd93f1a9f944fc88ada07af2a0505048a82326c3281d46e721ba10d240d2e03648353d4004a0550d90869006db81b7810ee061a1403a79b8d4127d78663a36391b1e8690034901b980db80dbe09b0821dc0c340c7e4cae0c7f8d7621bc40e00070c0389039bc0e849fb2123c891f4d7621bc40e00070c0389038d81cde074213f6024bd12bc04550250a2c5d0a5205d102a52299ce5b4247d0944088e0250a2bfd14cc05c435e50b7e021e0fa787af29f0d0b6c0b7e07d3a15c91b0c8d2705bb81a782ee450f60de26bb2123e8cc7433221c001c6c074813e40335d19d60629067522bf914ce05c413cf054a8663a1a000cca1cb642e89ab493cf84d84198ea7a913cba1a910d4a86900349035e81b1c06c913d886ad119ae85d1034006a08e5b414d5198e8629057f219e40a828a572ce506901b6f0535428d09e943dcc1bc4f3743d79133e0a4e4e010455023024e79074c9bcc48f4691c0a5212860cb433aa198e8c7f4e43985e8e76113d848f29bb5123c85354663a34e91a768d3e434801a480d2a06c803730363c0d7c136113bf024bd111c0aff44a782e3c0a828cd746839ab4848f214d5198e84551074a2c5d0c5204b4057f219e42a0c1001123c84604230a1118111c556e123c904c085e046193ad04e58d93013914e9a13962eea877a4ce4874582cb1ec986eda1bc11bce86ee037881bd01d0e0748073d2752820022efd08c29ae70d63871b1106e05e1133d1b270d09a33193cf61e7f48dd0400448ba123110ac083a08190fff03cc81f084c3a1f320800853545dfa3ffc4e4e8a96054b815301d6e0785079d01f081f0e07da07dba3eec0fc00aea4360a1a400dcc13611394a27e81ebc877244c3a5ee8663a9abc92c41001177e8fff135721310098a04c6075303bd80ef8079903cd01e701e8e07a547a783d580a6aa6b9076da27e814760d1e137b89ba90f2c851a0797a267c149c04de1380241611bfc8700437701bc41c1e0e7720b304de0298015290e328e36437701bc40e74070920b3091e429aa150026c286e6437421a401a5c0d3a06a78118508c0888e2709053544bf018d84d8e855203d022dec4da0105811e9039dc0e8a10440663279b80cc48c9e064d81e89194c13980797a11f0122e99c148b286a186ff21c010e0486ee037881bd01d0e0e7703a5218d8663a2ba923fc86c14c0ba18a4b43c1781133e119704eba273d17dc84de05ff9cb484c3a6b083d1232b831f20a1e1e5f040142f0296284b7420ba4bdc1e5a32b8605e198e8fff130e81ff01ff6076503c703c780f4c07cc07cd01f701fde2395077729a050c500aa6057521b051b0c8690069381b981b7e1361031e21ed14c6c0a3b03190335d19d60664531f033a90d180a670527018d82eb4854a4597238dd1bcc395e123ea676133ba28ec0982097f0250a37f90e009cd20e030a3b4ce50535468b0345c14fe98aa177e8cc747ff886a90d828d8643480349c1a3e06d506db01b981b7e07b445ed218c0158c0c0e031e218a419ae86800200219910c6c1a26131f033a91a3626420206220bc4c9689be045b0730108ca86f1072b0b2e8200a18d841ac882e4378839582c848b2e0533156b87ff810904c5c263941ad0636074725a750ddc072a165d07be4378814c0b214247d151e04c104bf882e0250c471c36f4167922c81b0a0ca86b8a177e8ac60b939af6820022efd198e8cd750d201b991b9e8690069381b041b5c0aea51cd0574829aa271c4bd8851e03ac01e000f040f3607c303e5c0f9c07d112fc227e93064118508c0844628330535421e025f84c0e853e4bed040050d521b051b0c8d8743480349c0d2a0d1f034f0351c22d88461448ba111891241dc1130e97be177ea1aa4360a5a946c3455b038ac2be863dc84c47adc3d6d0a380d1e42630400448f214d54b8488ce0467811a008d2046a03a803bdc0f020784078d01e401e4e0806020301244375825c503b62261c4b9c89f7053f029bc14f40efb428e1c3f90c5867e1154c0571468f028ec38308b7702b10f17829aa27e808786e32472a25bf4ad11a300efd053552daa29fc434846b61836275a137c08b60e6022759183627da0a6a8bbf4663a46b5086a043a068fa1a451a4c869650d221a400d240d270697027dc0d3406c106c701b780d3806c906e781b604b108aa602b702f690c60063c4314815f815f40cd750da22c590ba811660ddc0e870cc306a403730375922842938b1741340112c279a0ae28bbf456302f690c50236c42c4863c85bb83f9d1f14100539f8178236145da60de2070e073f81eb90bc0863604cf813c118b4a57043008943c384418d835b0316a0c6c09ef427d226fc31ac1340112c277e0a6aa37b453f029fc14de0a7a11e0834780a38952633901d160aa40aea4360a361d0d200695068f81a901a8e91e2123e86644290814882a54247d0cc885c102e101e901f6c07f907fb1cbc848fa1991435486c146c32361d0d200d27034a8347c0d4806c806d381b981b7e0d471297a17040b8407a407db01fe41fec1cbc45bd891e07ef417810cc8a5181284a311c0c4c0f6b5290891e03f8c57d846341c3839b08529022604f282462236c133e0a4e03280285909e087164378870e82f0219910c880645064703db94a16066143a22377c0e2a68e2122ea4e909190b7b123c0fe6848fa199149f08521029101d641e0c0f3703e201eb90a948719471b21bb80de2073a0384a1278200a247d49d68826041381108110c0e9e527682319221e6a0616f624780ec124e547b704de38a70400448f2237808e047120802891f42f029279082c098e04c78132009920efa02070104017bc05f2079729280496089174246223bc11b623df07a3292350de20716038f01c801cbc0731055f02b5c496c24b81260012850a52283e0cc88dff43812377c0de80e9a03a5091fc67542e5c193616a214cc08b705d7025d916d6865a38c3091f49d8a73a81c1e87084384a1bb81bbe06f106ff039981c6c0e6f0e7121285175e917a16f624780f430401523ca10540efca49745bd891e078b4245d0918a47811ef83c590f18a48d4378839dc208879ba198e866443a401d301d36247f0675233ac0a540b97064d8335d19fe86323acb0cc7434007ec519ae8c5e0314863c922028f1048bc1bc40e1209ff04cf84d6413f609cf43dd213582874247d0e00070c0389038d81cce0e6b073781d0848bca4610250a2998bc64247d0930052935e706644e5b22ee90cd80a670f1b05d0833225aa019768a670343015291774852935b7091e448fa331d0cc88b6745b522eb80bac0ca60250a33a909440ceb0497a335d0c6468f60802891f42f0290410a9c0a9e02a803d7d1f5e8b7b048ba123111de08db11ef81f6548421b5f4378839780e62074505a7a169916ce8b6a432f01730175c12bf491384a1920ca1bc41cbc073102d3217685b3c19680bac2d9a198e866443a401d301d362378031e231780c648992122e848c446d88f7c472e2409109887b2820022479123e866447ff8722c350286f10703839bc0e900e9b11f128fa8125e84a202370128508188bae0563810a017748b97067521a000a68065a02ea81a2518bc2c6e123c891f44af012c40942a111429481730e9dc84c47b341bc126f68d9e0800891e447b91c188df840c831b03b681dcc076e048ba8f101dd48b7b11e7a1bc41cac0b2f36bf0e7703a2841100cc48cc64f370327819360eeb49cc011f076fc1001123ca39e09190400448f2261c0a920a8f076d01de00ef4077103bb03a781dcc076e082c237f90e008702437701bc40de80e87073b81d28473886c146c3a1a400d2a0d1f03520351c431a0917424623ba911be144923890aea42a92267855382f690acc103216f60b770fdd0400429aa27e84348109f11c48862c46c28aea42ba22a9c085410320a6a854009b0a1b990dd086900697034e80d820d4f0230a15d1111c044621bd18354355224c46b1055215d50cc74332231380c520cd7434005909396c8cea42a101768193633fe123c8628081724321129c11221bb68de7437701bd01d0e0e7a431b234c493da1a910d4c8690069381b040dbc0dae34d50400448f214d5469688cf03b6227e8469c45c61d0e0e7a40070535429f1f288f830460919e03b680a380636118f22bdc165e872a472b21bb80de2073a074701d14431a8cde0a6a89fa1129860d444ca897e1dd485521198015c50ac41a8145bb8eeb829aa331d0d8286c246c3260d50d2006920693829fc0dcc21bd46c7836fc0c50102e431e21714b42c1001123c8535517721b051b0e9835434801a5413f40a7e053d0347c0d4806c806d38351c1dbc91ad02462245d11b622f945638103108dc14490497a3ba941d2847904cf829380ca00ceb076fa592c50b41001123c8cc747ff82c5d0b188d0604b3024bd0baa846e27b905355167a29e80a7c2265112f810010a6a91ad028d02ba90ae89b85076fa2b1c0ac4040c4775a20ec0aaa0b77065d06e211dd484de0298023bc0ca00a2f4330a712c717414d5177ea2575160a29fc26c28dce46e7a1a481a4e06c906d707bb8439e2f6a0a6aa1ed44fd029f814ec0ede5138a347d0d228d26434a288590d200692069381a540d4006a106cd81b480dbc06e903648373c1b34091f4663a89f94170228502b8a15881dd6859905bb86a050de20e07073781d200e982288077528a380b40984843240126009441e390f000cd7846d86121149c16724d33022782574247d0cc88b963ceb055402b703ba9162e8b9605bd81744e5e42479177e8cc74575212310aa8055605fb82fe80c788632066ba47208fcc1001235a21cc0575215d1437a91d70348010310d42593a431a3baa0d4a24be439c885a3f62685608008aea42ba2107097f41001213e0aea42ba27c18158e08be420e040c829aa1dd113f421ed429aa345c0a8013614d3c01b99213e57fe0a6a8bbf445d816544470853e053f84d850dcc8dce46e7a1a400d240d27036081b241b5c1eee05ed26d490e7c87bd0800891e510ea2338119e04680234811a8100c0406024881e21443c869010dea2a98444686c24349034d8224415c50ac40f17428e02ddce2541a6822448854437a869003608885843dc91ad435521c9177f0400448f2331d43dc86280553087f10d8286c246c321a400d240d270373034d81b1e06d906df82bf90c78894e03190112119ae883730210400448f286a90ae284180563810311a3e8690034d036380890894e15fd21c003c4a1cb848f22efd198ea1cf10dea1a400d420d7a06bf01b7818fe8c7e4318018c817b48dae436c2349c1a5c06a606e781a5823620cd748d681231122e86780b3a846e0497c873134f08c4f307d11ad438707b1451da1318348a1a590d240d2e036481b610dd4100115d4981f0ae90a3b10cca23390dc42efd0d9006d50f770bda8f5f21a2829aa85f914fc0a7a42d70bbf468fa1a450d2c86900349034b81b1c06c9036c218e820022efd15d48574455302a9d0b6460f90c52867e177e9eb40f478bda8663a34993544982646938317cc2ec271c42e20bbf4d7b21b791b7c8690034901b200daa0d8f0f771dd685bd84110f40c2efd198e86c146c32605d0d200d27036a81b981b7e0c7f4314018a4bff42efd35eca15f036f236fd0d200d27036401b541b0c1eee057522a985ed414d513ee0a7e0537829e908bc2b1d0994857c4272a14f4360a36190d200d271074a36fc0c5220244318063c85dfa46b51a3e8691434b21a400d240d2e036081b240db020fd4553015b817b486300b190400448f284e50d8286c246c3a1a400d240695068f81a900d900d8f06a3824bd0918846e0252810310b028ac7031c058c820022efd15d48574455302a9c23ae0ac6206520e34d13082e0116e0a660463284990de20709073b8828906b438380e180712071b01d080e90204942a52376d1bce89de037701bd01c1e0e7a2ed3091e50682249812bc2106107181ec916f6091f4e4586a05094286f10737839fc0e90074c41f50552107ea1b050d8486900349083a51b1e05c515ff0aea507c281b08d6c2dec352683d615d485714563204f831b01730177485d1099583d992bc01a2c4e900326c352a062e2d110cc7436401b9819ae85d403190b1a848fa6898417004a1429481130118c88b6106b21bc40e1c0e360f00854a8200a1bc00e120e77041721340bb4c820d16f60b7702002247941309a26105c0831108d0046902031c3f848fa827d235a843a021a8347d21448690025101b041b1c20ad094305e046ff21c010ddc06f10707839dc2088176944eb21344ac1c1005116e0a660463272e4414286f1037801c241cee082e4822158c871b06bc502c42479405086c1434801a90125e84a22c55091e477d81ec91ecc855202b1015c50d8286c246c3a1a400d240695068f81a901b1e0d4708d6824bd15fe84a509191a930e45869f8350286f106f581be01c1c070c038901d080e90204904ed03bec40e22030492ca04a856382b1840d691ad5027a407c68fc247940c684a20497a42890d488aa703481b6a82002247d094288b7053305e30118c89764228223bc105e52a608008bbf502522b1c158c204f057522a98154e40ca177e91ad42b701a5935421602407810020802891f4fe4a299c0a9485290250a22dc2f1809764463272e409dc46720ae88571420d046b5086a0691485121a48094406c90e6c231782c6424790d4806c80497a163109440c5e39b11a47094305744575215880aa41fba177e86c1436121a400d2406d506c79acf8200224790a6a8fff020401024087c087e043f81104125c0e9f03a903abc1d6c0ec603b223b380ed409270fb4227e814fe075443a72261cffa44110f41c247d11360464445b82bd80942852905cd812b9177c8b0f42c32315c168e2afe1a3c0a3b0d1307fb42bf28465445b956b8200a247d0cc8920142cb016540ebc9fc742db06a4c39161a7e0d40a1bc41c1c070c0389039581cce0e6f03a101d203f92866c0533815290a5204a1445b85e30348e9cb904bb26b6d105c885f360f091f4fdb0664848fa19913f321f9a462f018c03f5c856203b0a2ddc35261c8b0d40a1bc40e900e9b0fd8833a92c84852a0533075cc250c175814ce065a0d130bbf4fd482f6921908aa6297906d5436b21a400d2406c106c701b240ae28581458ba15480b8805d1075fa2dece5e4778031e431380c700628031487e3116f60b77075fa1d850aa4056202c627a402b8c2efd198e9a81437881d200e981f7a05ed21b591b5c8692069381b241b9e0b1a466ba17440d0072da198e86644f77a2b180d9086c9434801a480d820dce02b8a335d0aa40680075fa33a919360b97306d053545dfa7bec3e90868a068b0150026c286e646e72373d1476069003490349c1a740d8e036481b501b5c08bf03a727d350b2a1eef03af27bf05ed43ffc3d940eba4d6aa6b48f9c47cd50b6c1f4405bf0eba828e07ca00e9c8b7b05bb83afd0ec285620bb381d790b2a1f360ea9075443af26898add47c850a387cb20d748d76434801a480dbc06d606e7177a8f9401d393e4e9f232d8f1f0f22d9074e4d40a1bc420589ed54f719eec875d2347814761f0f0f8d01d3924027b2a332214d61a4e0dbf35ed05e04dcd218780c0a15e60de2113d424c0795ce76434e91a7e8690069701b540dcc06e12ef506290e388cd7869d21a791a7e93bd43480349c1a5c06d506c301b84c1fc18a0f76425dc130e074e445fa34e91a7e8690069701b540dcc06e12ef7047c122f1201431802b182c6416542402875e486422a981b1c9a69434801b989b0c18a00ea8875e42ca8226c08cc8dee437ca1bb81bcc0e8e039c0401824a42efa177e85950900a1d793d988629063fa1b79331c778234921de035b50b7e0aa586d2c815434e90d3c8d3f43480349c1a5c06d506af81b84aa9c2efd3d700c7f48ff236fd17f6497a177e8bf702fe055c857542efd3d6086090305111685dfa31f9302e0dbf42ba2349c0c18458a112c20ba36da177a0ae88aea42462245d107608570819091e429aa2efd198e8bda462f8182809c88d5e46afa1a401a4e06e606bd8335d147c0a3f0a8312590d910400436aa1b610d200d2e06af01b040d2c04e442ba26888a46473b0250c19893cfe331a0cc49e7b198d05e0433221968196e6c5e0bc08664464f0326c17dc865919d50bba45d70175809428cea4af00326c8b1c17811cee0745033123319196e411611ee6c4e0cc89e354336079313cb00a670d3fa14a43d842479215e0c7e4497a1b7908b0444a350440b20b2c091f4aa586d290de20e360735839bc21ee85de44ad81758d79c69f8350286f1037b01c300e240e6f03a4079050a841a663459091f4332215290a52095b04ed02ee91a1e6afe1dbc9a7e0533814a42a5419913c1e9e250773a6a4c35029d20061f1e2b8d5fa14a44ed41bc4198c87483591185e0c7d0ee642cb07d482cb077f9352605420d40a1bc40df01d730f610bbf46df81bb00c7c9a3f43140303c5ed41bb81c1e0e3a03908275d15de84d00ac11cec4378839180e8a1e080ef986d28773c10050bc0854e054f03b9925fe1f523af04f3e09ec4baa3bee8a570332269f80a948a56067523a3939121d223bd01a8239d908ef371110b8177d06644b5b033a90b9c0a5605df239b91bbe0e970d4a937a832e0a2e82c7077891d0e86ee06ed9d208d8789d68ee5a77503a742efd0dbc8dbe434801a480d9006d506c781631158c0bda431410c8833226a4c3a3c86f1037c01d2019d48a560eb987548e8e81001123c8664431b069f835261d1e437881be01cfe074803a60714919d485d102ed029580a949a950ed2a1028119e04680234811a8100c040603b6216540c641d960e25216e40f148c9b0b44275cc3174767c3b4285300eb98f5a82980edf8ecc8535829aa75d01db606320ecb0763d14fc11b149cf8c7e830a84f3d0cc486d6465301a481bae1a120800891e4ebda1a401a3e06a4035503758235a092f4342211e4194c096a4330a326c1dd485b904578512420641b780c788c4e276f06d84a2ba34b80d2c46b60c6475c60802844c3a47040045dfa7591098a04c60b2321a400dbc064e066325a210c2a0c4e0c7905354eaca29f8236286a4435321a401a4e06de06d704f3c63f42efd3a8091ad421d010d41a3e8691434b242890d2006920697011e40dbc0d5606eb81b6012d4868449e7811440ca8063c4463249f45ed474f00d089d3a48e80dd6865312c5822604ae8200224790d088dd74376237690d240d27069701a440d4a0d6b06bb8355c125e847904b52144509109c554214827ed08e0103234bc88c6426815f68743a6890e8341c24e39410050a6a875a0e85227e81ebc8772429481130344c1a7e0d4981529118c89ee045b020b909a010e034bd1c87430a86a4c39f4840142f023a1d0e8c86ee06f301ce80e1409d644eba26f8137e6c2e0cc88cc64327033a91d1c8748437701bc41c1e71ca0b40848c4af886ce823c89178a9f07728af60664828009fb829aa27e81e5c93b143b7214a408981a5f0e13091f431b01c000e2407420250a18d414cc13e219360b970b4b091f438001c4809428a66045b84fa837701bc41bcc0e0f073b85da520886c2a123c85354292024bd0ba81a3d423c871e10ca872c21bce928f17dd05e04384839dc2d00273e177487364d3e0e6f8d1302258463419386634714914cc590a1c4e071604ff050886f3070a8200214d52362047902a0a25a9115e040c4e212266808e005010244210e80834056802ff22c590c5015ea344c231a09c8977642002139124be6cea0d489c684348018a0af6c19911bfc8702437701bd01d0e074a0d64066186ff21c010ddc06f138e90400448f22efd0a980a9a0783818c818fc86de434801a900d90092f42ea0b16882a84a185dfa1b5417b4865435570e0f0743839dcd39c34fd298a8d2e062f81b8463f41001340c955f0acb89bb85dfa1a910d4c8690069381b781b5c5df60cc88705438321bb81bbe0719039b03a3c0a94913117750cba3365097e09110535452d8a1f82980514848fa19910e000e6f03a40128525062eea0ddc3a1e0a6a9c2744fb813f014fc0a6f053d070fc77dc356c0d7404dc0a1d166a4350a1a401ab606ba0e170267c38600efe4298013782ce489cf480324894707c287d2cb66356177e85e1026e014381dfc8530068f167282f026eb0383090064cfc23a390e908bef037701bc41c1e0e7705f72465d133e3bee33f08bbf42f082fbc138e1b7c0dd526eb038020f0e42cb02c9c0ed887884314031fd1b7e8d2706a3014d512fc166a428d1bf585dfa6f7537e88bf70553031fd0f108dbf42ca8349c0ed88d46321118631dfd1b8c421e01db10b2a07884314031fd1b7c8dbf43490349c0d9c0d8602b8a14d50a340efe42b103c5d197410d44c7c0323cdb5c6e310878076c42ca81e210c500aa6063fa1b791b7c8dbf434801a481a4e0d5b035d034d81b1e06ce06d3035181b0c18850b35215c50ac40f174d41039bc0e901bb703c521681191e10d4077f2635513ce1372166e1bb442e21bad833223ffc177485d60675233ac0b92180f0b051b890a6b0af7165f1a820380039bc0e901b5f087ba17790f1485c40db681e210c500aae059f2366d27001b3a080285e0437801c241c8c0e7705f7255c50c380578456b01850105c884609d505354dc426e150a7c6d4a0a6a8489453d89168350a35191a8e8690069381a540daa0dbf06c39a6a82c702c7c1e1c9b76437883918da541c001cde0748087ba177936da078842c90682c3b64247d367a19920b401e2a0d822baa0bc09b270db286adc2bcc10052ae29b2702ae015e115ac20ba123e86644380039bc0e9010f742ef22e5c0b986cee0ad2056a05f722ae8417414d50a801361437324740b3541779173648ba0de20e7703a29b30848fa19910e748e77437701bc40e6c070003a4043dd0bbc8b9b05cd043e8250c13602064331d19ac0766078f84991273e46c60d2006a10998145c82f026c9c34128cc642bc215e5184c0c0717dd06a1091514830bc10400421a010e4206469e10c5260fa080086d84a4c234b808680439293b05e0433221970196c0bee464d0cea83f922dbc3fb411c4206414d512fc11a8122f040142f02138409c01a2e17dd05e0426902698d6cc19912b9289ef44ed213b80a5408c6067525e6c1a1e177a123c86de46df21a400d2406a4035492ba863fa31f90c52692635c0152a2f182eea09dc152a0a948a4e0f6104260427051182f021c241cee15fd4d5b16808200268192abe04d82981056116b709b6183506290cf51a160cc90a660bc60152917749a140cc91a4918fd1a8b17dd05e045ff030184ebc2c690b1885620bab0bbf4318031bc21902f6a213e4eae123e866444ad8295825762eea0c9c33aa177e9a994d032557c09b404e544cb8bda82ca04668bc2040183000cc686870cea822704ae88d5019442d4418c0158c2c5a156e2fba137e40b60ad22fba08008bbf4663a1530153407c207dd03efc2d0a2c5a177e8cc7435d01b981bac0511466ba182834242af82d44533c5dfc34b80c505142123c86a406cf024bd174c2d7a14b4287e0800955f020622658272c3268215033fe1bb68de7437701bd01c1e0e8734f30cea432705098200a1bc80e14082e427109d685dfa17a41f9c95b41ddf06f10384839dcd3b415290e328e36437701bc40e7469de1cf469ce34ea331e0e12074534e70d264c0c982682f0241103238066244eb2309c5f7432681874331a0a601efa307e31fe18fe858048fd8dbe83322173888742ad8417414d51ffe09fa0ae18eee837881be00e1c0e3604632277d09ec152a0bfc8a07436d21a5435cc2479198e9a49063f21b790d2006a4037303758125e9a3f19af1805198f061e24610664473781d2021f42eea0e2427be0cc88e3603a4163e829aa29780ba81a120c945a06175c05b445a30bba84cf8293828443a390ddc5a42149c1ed20cc8866c274310b70bbd0a4e04cf8a0f84d3882e882209d68332238d81cde074802a5244105dd437b92e9886ee039d10448200221d815d4841e09cb0c370cc505e046eda379d0ddc06f40743839e8cd7c1a202ec442d066bc33f82e8417811bb68de7437701bd01d0e0e7a0a41866282cb102c82ca15ba83a2866c9186c198a2abe13920a6a88fa052d14a2848f214d50a4a101c43250286814b40a064473092f8453858c8200224791ffe08cf0234011a408d40495077b83c680f1c8790079382018080c09260cc603c3916fc051c068f02efd33560c7e436f236fd0d200d27035d036780daa0d4605ed23038337e18850ce90670078bc14d5338e0a1f0b3523bf912fc0cba03b6266c90b2c06f12055053542f0214681dfc8cba337b10df13ad192e0a6b0ace16b70ca602f0230f80cc48e8743a321bb81bcc073a038502fb9134c5da621f6177a0bc08e7703a282fb90cc48bff0cc306ee0e751990063fa6694177e952c4c0d0cc785dfa17810c5207884593818c017b486d543480366c32d4078a45cb015642a9610f742bca55c40de20c3a24b5097e117f0bbf436f21a400daa54b2177e8d1e0ca482f690daa86d646d721a400d240d2703508366c0dbc0d7606cf81b901b9e0c7f463f228ec32e618850c8401db132be659e198e8b7705bd83c5d0f14996a066ba1a041a0c2d6a198e8cef033b0b3f881521bc432c6195332c30535428d1960850f8656c77f4331d0b2a07884319185e82f021c241cee07450c8e0411017dc865c0cc50cc7465301a0419ae8caf4677819d831aa8b3f0c400efb8607028ec315c0c7f436f236f91b7e869003490349c1a6e06b106b381ae80d8a06c806cf0369c1b8e06e606ad01ae01b8c06ea06a3036180c6064ae0a248a6e0a21065616b705e04c42864200ed8991103c4215e80b2a1918081521bc40e120e7703a282fb90bc0976948220181066342efd16ee0f1742b202d6d182e18af0b19190a45bb82dec1e2e878a42b2015482b8c638c158c64160a6a843c04bf04898663a49610ae28b5b043d015481e2e878a4c788335d30f00efe465d019400cc290d443a3230ec134c0de6318305354663a3ffc0cca05d5058b215f0217605354b35229dc0cf484ce0b32864c85dfa331d194c0c16060b849610ae2843c02a901e2931640cd74c6a8634c77f414d50a34143a0a6a8a17032c216b10ba218bc0b35229dc31808c8f0326219852cbe87464869213281bcc0c3b038509d7833d215f00b18986208b30535429d028d80c980650033d219850b880745487d8bba8663a1a081636903408b30bbf4663a313830e206300c0b831f90dbc8690035d01b140d900d9e06db01b9819ae86800c3a03c5d16ee1878077f232e831248c160341061c82b8c2be858b42b180ae2857442a8810f00ed8988603c4215e80b2a12724928858c8c410efb829aa29b80a7059aa18349824026b01e29133e065004e7a19850e148de60e8d0535428d0296c0ca8287e0ac80ca716b7109d162d0cc74314833bc0cec06300c0b831f91b7c869206bf81b38167e0558056305718c010efb829aa47342cd4853823f5062919af0dcf19af040045dfa605c304c0c7e4575215d10dbc8ac70348010310daa055617b50400493d856a108381186198e8676067785a283b701de80ef0162a1dbd113021dd07c147b7214c0149c5c56300231fa1a3e8d2643480349c0dbc152118ff0dcf036c177982950cff8360a3619302e8690069381b540dcc0dbf2ef3127b0230a60a428301126123c894e04a385a2868fa6078693418a40aa405714c05981785630bda82ab12fe83480349c0dbc0dcf30230dae46938373cb42c1b051b0c8690069381b981b7e136118fd0cee0bfd091e44a30448848f212c022cc2efd198e8609062f815c52758335e0c6006320bd10cd78298167285dfa2ba927d215d217b48c5f19af0400448f214d5177e8cc744bf010f02f6615a8063fa31f92fb617c543480347c0d7806d5037304ff1081884900bef22fdc23ae0bda42ba2317c1b0c8cd7452f95c682002464908504696177e97d00575215d117ee060908eb85eed29aa069006bf05588360a36191b0e8690069381a541a3e13fc434f0351c2a501186123c869a069d01a840d820461424622ba9128e057e0893040045dfa347c0daa040c45ed223d817ee469623de0aea4360a36190d200d2709fe21a78824c1a401a4e06d50373036fcbbd417810cc88624031304f985dfa1b991b9e8690069381b781b5c450a080285e04332218d8105c95c9442f8216c0c4809ef44ed214a819d48d0f0bc28bba848fa17810c6c0baf025c8590813b458ee172c2cbe09f484f8421708ba82f0219910c880646169d0bda462f8c7e89b0831f9177e8cc74319158f826c8bda82f025dc4332413845f742238230c19100c8a19862ed03cfa08008bbf42a605d9c3eac5d5466bc41104ebc15880a6a85520baea15c51a2e0d8648a017568332219b00b9c4bae0ac45d5e123e84aa2cfd06644b4e84438b8ac5d3caea457510c5231fe0cc886f948912379819fc4576275a15c61bb60dfe2011040142f0237b90df086ee03788376c0e74070904eb2275d09a204d005f72138841741bc00e1209d644eba26f8af54473c233410010a6a91ad08d8815c90aa40aa702cc0103111ee0b5b448ba1468657c29383d8c2a5c0a9815c622e61b7a123e970f4294857650de206f00afca37b91bde912243770377c16f60dfe0733012850ba047262bea054a4a23a38dd116c0de62cff0a4f0aeca1bc40de00709073b81d142e0a912245bd96f88232a22d89db42c7c9ea424792362048c448ba237c125e847a0b3aa1fd81fd44d860802891f42f0219911bdc8def43770377c1bfc0705070b81c400e4a0e4f07330128513b40af6045b82ebc09f489ef4955a2eed0c240685042f8174117dc882e444b81578193e0b0e45ff0660839b24078b47c39a92da08ddf1bbd0734473521bb81bbe0dee06ff95c385df255702ef414a0284410050bc0863602a203468200c8e8f4b4ea377c131e04c802f901c440e824be60ad82bba0de2070927630e8e43a521bb80de80dee039b01c08813c199114ce06850343013e10bbc90b70e2106644298032d8b1fc1a401a4e06d506df831fd18fc86282a59047c0a230e8e43a421d290ddc06f1037a037b80de007022b870400448f221fc088027ae1c1e4ec60e6c87384377037981bfc06f92b870736177d0a562c9b06900373018c866bc1be02bb2889a08cd05c50cf504d117dd06f908cb09570adc84668200a275d13ac883f2033091e4663a148027f424790a6a895f238b0a4e04cf96108b19237bd22c28ddf05cd82268af0c1001123c88cf0234048a86af84e5829aa29dc121e140a0bbc8bbe45d7149f820022479119e04690a05040045dfa305c14360bda436aa1b590d200692035081ab809b8884e122f083b091905ce19ff0e0f139f0664438a248890ddc053226e5091e435201ae82a8224be0cc88e3603a4057c02a5433a90a68152a149c58de09f489ef43090635835f0541848fa456c09428a6608a7957c8b1684018663a359c0dcc56f62bf4178208ca8466445b1231848fa17810cc88a4e04cf8584114cc0a670298012851bfc8700438121bb80de206f4070781c501c4e0e7703a50465c13fc0cea45f721948284417810a949222038ca38d90ddc06f1071301ce80e1209cf48cb8275d09bc0bee44ff02ffc28441a401a7411820bc08709073b925684cf95788200a11952adc08b6105d0a66045b815292aea11960d241a8a0a5433aa149c099f09e106de18ff0748094190f78268082e848fa376d0de086ee037881c6421ee895b0a950e06095d091f43322256c14ac12da177506f10e0104d0139f091f437c01c0095cc299c149c152a198e856202b8a1b051b0c8690069381b981b7e0cd743190c7e8200a217c10b627da1a4e067806bd85418200a247d08ca8466445b022dc9454335d0a6a8c66214b089b08cd06f949298bbe85270796867522e5c5dd4331d19ac0766078f849910fe08dbf4ad42349c0870055506c30aea820021b791b7e86e143480349c1a5c0d1f0352036181a7e560a0dcc8dcf43480349c0d820d262b09042908c106de46dfa1a401a4e0d1f06c3158482670a07866ba40f4a9641388948426f84eb426f841741b550db08690069701b040d2c109f282109bf17dd040c484f849ec0ae8842a08c10af6161f05de42a521ce50de81c72232e09d74ab984f0871ba379837cc2ff85f744450272c17810aec8c1e0af3089608cd0e1b46ef8708848fa376d0de086ee0378837b80e000466422604a18200221d8a5ec27ec50f4100110cc086f08191044257f13cc08190400469d21a790d200d27068f8357ca4dc2efd28b204e549dea31f909c885fc03050bda8390a39191c8e86ee0378837980e740e8e073781d18a44414d508f20a5a0a1d0b261f4f0401448fa178109428dfe438021bb80de206fa038a01bc0105c898e026484dc10a10865011dd063017b50bbf4a80a1820a7e41001123c904904a38103111ec12221a4e0dcf26c3079e461f010050bc0898e04c781e7909d48b7e0707a1c250e1486ee0378837981d1c0e6f087ba1d18a5942efd0bf00c670c7d0bbf430404dc869d234f90d200695037301af826c215060800840c426e21a450d241aba08008bbf42062347d0d228d26434801a481a4e06de03570373c09b8936103050c7e85dfa347d1a4c869643480349c1a5c0d5e036f0373c0db004e549b082f690bf831fe080086d5436c21a401a5c0d3a034b01185088c103208008bbf4a6281185088c040c468fa34990d2c86900693834b80dbc0dcf036c04d848a142efd1a7493bd4348018a08c64103109ca883708c30436081911fc0ae304004206221ed1a3e86900d330bbf4663a1908190e287a257e177a08008535447b011e4081890a2468fa25eca4b410311a3e8d2643480349c0d4206a6238d0d6a035d027ec287412850bac4a0e0d2c103228ee1002081884d809c9097b036aa515d0d2008df24af040142f021970197e0bee426a828590844181a085810320cb8463a0b7005b90fdd05e045bf02ef90bbc92bf461b030e85f74327c5f7410050bc0866444c70263c09920508428aa19389b8c347c24da10320d4886a643480349c1abc0d26027221001177e89af084d82f6924be103208008cc747ff823dc120e040c42aa82b9d16ac0b3e42d0233b82e54245d0918847a265b0bbf46171385848f21b551b5c8690069381a840d4c51020db02f6a235a9030279f0bbf4663a18800c4218fa08e20555265f054a438ca38dd0ddc0de6094701be4233424bd2362047a122f0400448f214d5177e8a9702a602a6c0eb40f0703e103e9d0fb0897e021e015c90d828d8643480349c0d480d9e034f024bd08c0847a04b385ac82b2840c848f21a901b3c092f42588259c5ad41a8522e44f3e283008a70819040047ff811180838083602e505a283e521f2108008aea42ba24f510aaa056520630400429aa25f827f88690069d01b0422d884614575215d10854041c022a90a2848f22efd1a3e06a4036a81b98125e936109f3a1a791a7e93bd4693834b81b0c06e10575215d118fc8bf703048bda82002247922d884614229012c40818841c041b02ba9233e122611ee10320aaa1032215e10b3063da4808844445f527544f3e177e8aea42ba215500ac82f6a177e8c2f030b0bda8229092f848f21b551b5c86d843480349c1a5c06a1035301a58125e91b108d6811e8244c34e91a7e8690069701b980dc24df20c9c33fe080293b104172411009a4275e080285e044c70263c4e7c4d8523841b0608aa11820daa8dae436c21a401a4e0d2e069d01a980d2c42220b9c4e422140373e23e61a920d2034ea0c6c08ea02572113808942cbe0bc08664465b0197019d48bee43a421bc473bc17605dd41bb80e2814220c6c04ae42270b2f86fd01c600a288515465d0482830c0bda822a892f89030582858f016403ba41a400d2406e606df04d8463fc1bc43a44199121ee8bbe437881cd921e886ee032703a38675432d8675410050bc0898e02648a0f8200a17811ffe05f603e201f711f7c07e2020884b641a3c4d460a6a8cc7468b108c85d3096a8298054a89128cea846f811e8497c3d7d0a600a4e026f0267c0a9489cf486f8e36848fa4c2c2640853009a38128525048e3746f301be4976419911bfc8dff438121bb81bbe06f4038c81bf01c5e074a02a5214a019d48cb6099a8120809bc28be16ee4b960ac4047a02ba2467c48bc237c24642ba9233e123211ee047121450535425e011e812d486aa46ab21a400d2406a10348846b448bc247d0cc8846546f721be50ddc0de606ff01cd01d1c0e37039c01285149e054a4299033a90b9c0bbe45dda2ddc2ec414c425fa054a4527022dc08ca8dee43770385c0e2009da026f09ef85bf12e88563840c871ba37980df24ae2116e12860c6a13e208cc91cc0b0d091e437321ba10d200d2e03540353c125e91b1046f84a88949846682ec0bbb84cf89df844d05868816215d90de2391a0cc88dfe438121bb80de80719039b01d280a9485de4294017586754247d254412b7447d812851bfc8702437701bd00e320e8703a50401825940b7f2525091a096201529245a8a27032706618332214a0141c0cea465b06618332233190cc4867c03430cea8254092f8250a22dc232c4acd0ddc0dfb05bf891b848fa37f80e0a0e8e0250a40180a6208b703322119512ec86f945d78379819d48e370294054a8332211d0149e12930233237b91bde86f943770377c1bcc0e8e0703038dc200c4a1a08983d7e091c915c205909a617dd06f41cf50401448fa376c1bfc082e422504a182a5214c867541529095c853202e70cea848fa22dc0a6004a14527854a8314112e82b28ae7848f214d5097c097a125f0f8e07e321dd1164c42220ddc38ba0cc891e4491c82e686754499420041001177e8cc746b381b5417b4908b0623047384f5c2efd198e862003108c7a859d8598826604e58272a349c6afc2c787c741730250c39dc5f741a40360c451c63fc1a842464275d232e061e17dd0de60e710b9b22c30480048fa199108a2046546f7237bd0ddc0ddf06ff01c140e4a0e8e072782bd8200c0b0e42c2a2268173411224250a33a90bb2428e08028e8e43a421bb80de20dee037801199112e20ba0c382fba0bbc8bae0943091f4332214c40a6404a1467521c090de81d2a0ddc3a3a085010320cf4335e0e28871543770377c1bfc0e8e038d041608e5412902a0c24791b7e86e14693834b81a8c0d3f02462251c230c1001216610320e0041621bbe37aa1bb686f0437701bc40e6c0748208d046146c7a1a4869dc40dc69d44660370c3ffc1d7485960ec90aea48a30c7f836121a486c7c319c27a414d51ffe08e742e40149433d414c44bb41a4036f41a400d4846c6236212320800883b020e0123122d01186106c11260aca08f70573a16b1206a1b06080290f7437881bc0105c88970233237b90df286ee06f303a380e7043d608008bbf42b30215c17b48917436aa1a40350c437c37c410a427a41ac4276444146f7c14b04dd440182a542ebc5ddc129433d41a4068fc46c448bc12c82a0c103108f024be0d201b9a0818847a0237092f866ba34b837442268250c1a486cfc319c8d9420ec2064100108dc08df02062156010ae2b9e163e31fa123c853544bd812f0497c1001086a043a081905e04301119d8200210c810dc10320a6a897e0593010f0122e8aea46a3a1a546c3c301c67fc20b910be27be0dc2846046970d3f82f02275d183e273e171c12a211be24be164c043c08b62459c57542718517c2c988bec1b545ed4178123040bee44df8273d13ac84d0060d8276827c417810abc09a7058722ff84ebc41b820fc1088469d234fd0d200d2e036a81b980dc2429217b486900dab053544bf010f022d891680919053544bf010f0164c118222cc351a1b0c8d270d3d06900d7506920d9d062c19ff0d5f09c906f948912379817340738177d06f10dfd066446ff21c090ddc06f4038c81cd80e94054a45df2177917344412123e84ba0881a15291734071c45df21bd039cc15d11b7e8d271b0d082e422d046585ed218a063fc349c6dfc1f5911363d7e123e86644380038d81cde0748087ba12850bbc84ba05d78152919fc33aa1ed6889b0fd9044c044d07b1848fa11991bdc86f94377037981bfc073821f306f1071b054a848fa19911bdc86f94377037981bfc0e8e039c0128519d48baf0bbd0574427221b111a5c1ac20d2006b106b3909c837886f885338cea8200a17810a9c0a9f03eb22e6c177c90c70b0d0ddf1c9f068819d5091f433222ebc09740cea42a523a390ddc1c660de239be175e33aa094284b90bbd0e6f03a4040185df417811cee074505f7219850c1c331a0bc086644623818981ed68f7f426f0267c149c053004f3213e11c3486ee0e2109cf437887098200224790a6a840c4497a10a812f41182123c84a604a7067a865d019850bc08e8743a321bb81bcc073a038502fb9208804e113ad0aa60b01109a1c9f091e4663a335d0dcc86e84348034b81b740d4f031522238497c14e8146c064c0cf50e8e4377073686ef872e8267050286758cea85dfa331d1a3e90ab20fd0bbf4663a1a9120dc869003100188480ec178117fc0601198d052e09e9103a2131053412ed04004802891e86938d2682002219c81b42be82bd413b04f5c26b82724377c7374377c38ac2efd198e909243108422d207a335e0a6a8bbf4663a31ed18fc8620068b8cd785dfa331d0c4241760800891e429aa41c8081888a6043381181209804be125f053545dfa331d1a3e8d26434b21a401a4e0d2e036f0373c0db0418a123c8438082484130497c14d5177e8cc7435221a991a9e86900693834b80dbc0dae0374040e819ae8d17081e831f90c622f6a123c8fff03e6092f882204e8848fa1300098412861bfc8700437701bc41d0e0e7708220cc6848f24104663c14d512f4045408c10535425f01114230c40182ef432785f74178118760c3717dd066a125f091e4663a125866bc14d51a2e0c4f18ff0535468b0319863f41a40364410e020641a406cf413b027a41bb86ff42f69081886d84697069683140afe830e09d683a4040180df0070007378119908ca891f42ef22ef90972095a094306c843480d8e83770ddb836f0c7b829aa14940a32150609c020ba0802891f42f021348134c0bee439d239dd1cf486ee037881bd01bdc070006f3811950942845a105d10040cc9100208190d1a03470cea86932349c0d4c24be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20183 24278 == neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20183 24278 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b68 : f 68 = false) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 44, 79, 90, 113, 120, 136, 169, 175, 176, 181, 193, 206, 249] := by
    by_contra hno
    have : (neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 68 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b22 b39 b45 b56 b60 b68 b84 b87 b88 b90 b96 b103 b124

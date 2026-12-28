import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 81923079708803)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 43432789811215)) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723179) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085)))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288703129) (leaf 136902151184565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 125907840311429)) (.fork (leaf 136617030286625992909299906) (leaf 136617030286625992707948676))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 127008023060679) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59928820162629)))) (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323533) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 52232238784583) (leaf 61028331806791)) (.fork (leaf 61029271347279) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 46734814781461)) (.fork (leaf 64327135043605) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65426781003847)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 130307497500845))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 70926084202605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162423)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (leaf 4211071))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4473253))) (.fork (.fork (leaf 4407719) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (leaf 4440525)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4473303))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4506089))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 14227767307) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 876563)) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 16643981331) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 136353669906516) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (.fork (leaf 1794155) (leaf 1794163)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe09048483a542e5209f90b5c85d643db20da49ee4c2a2411a63cc9048582f6c3fa608e519c08356c16b61f0b064585d2c19d609090b6483a5279930d4b0fad8242412620e3105b14a32611a61f330b998248c12b60b0b0bf582fd2769308011b1082e02669308d304ba8c42415d61eeb04f585c0c12161f0b064582f6c1ab609db19c089e441ca52a498b4e87a74133a0d9d05ce88fc47722319107048242410e20801054482e042dc21ee105c48f744631217a305d18ab4411620bdb04858312a631308d3072982b6c3db6090b0f8582f6c1ab61fd305c1882227913093b0f9d834ec11760ae7072b8810261131f591900482263d860c229f84c394c7ba23c309b84cd0c43fa5270986ad8ec263e162b09851585d6266130b0b066d48c261616085a9e84c30f43f0625709a84c2a2476a20d489c84c5e342f06310984ba884267ac209229f04c2c2c2fd52e098f61832e26c131ec31ae849826541236b11ae84a82611a616c31e608c4843fa52c09855587a6c798216b89c04c242c1cb52809856d8376c12160e8b06658232c5de127f185448234c1c4a0d25065c48fc610020a890740827441ba20e4906078243c526121f184858332c70a12ef19c28824226de3093d051e8394c55e32de104914cbc614a6097d056d8242c14b534f1859d85cec15f538f18485820aa51e30d3d0bac4c3c612160d4a9078c20ac2eb13f718710832e25ee308e50b618308c1cb60b5b04858322c19960ceb1c2883a524ae30e530fac82b6c62e3090b0695485c611920a551a5087fea6ce308d3066587b2c12160e8b072d82b6c18760c2307298e1c62d8608b30fe94c1c62f620d489038c22ec3e753fb18f9c82d625f630b0b0b754dec658020a5493d8c37ac1d16092b0bac4cec6143a1f1c91d8c2a243eca1fe506a487b24156539b186618dac415b6090b055582664157136b184698294c1ca60a7d04f182ae4155616ab048582c2c746217db13c84c2c611a60e0b0b858242c3e160adb1d1887f6c7f213331846982c8c121e0e5312c882b6c7263090b07054a4c67ca20a089898ce1441c1121318fe98278c16e52e318f9483a526c630b8105d88352274630e5b056d8308c2f7a0a529e18c7f4c15b63431848582f6a486308d3072d8356c12161f0b05ed87b6c3fa609e305294ef462e5216b895e8c21cc3fa533d18fe983a2c18753dd1847285b0c6ba316b9055585aac12160b0b072d82b6c13360c231368c394c187a0b5c9568c234c187a1ea31c6887f4a59a31edb1a68c7c2c1ab637509c68c23942d860c230b5c8396c5ea3090b05554dd463d860b8d07114ed4611a60ccb0b6587b2c12161f0b07458396c15b60d9b061d8b24242a309d90fac4f94677220cc304698352c2e9608cb048587c2c1d160bdb06ad8376c40a138518544839a418d20d489028c308c7f230a5307298278c4f2317330fe94ee461a9633e10465882441d160c3d06ed8394a4b2308010bd0829841701319184698382c2e160a8b048587c2c1d160e5b056d87f6c2f362c91872982d74187a1ea31448c308c612316c30fe94824611a60d4b0ba58232c12161f0b074587a6c17b60d5b06ed82d7418460e530b618c4463d461fd29088c7a6c17b60d5b18104d8463e960c8b04f54e8464bc20d5a9508c5ab412ea0aeb04f58242c19161e9b04ed82d7417460e529008c242c1c160b8097f0c20042e160a2b1ce082e0257c31e9b05ae4cf8616ba090b0f4d4f78618462de190b087b6a6bc309a30729497863e16174a9cf0cfb84105529e19b7085b6a63c3090b056d4878615b63ee18485829aa5dc3095b1b70c2c2c123526e1866985f0c5c412ae18f858cb8614560b589170c5dec40c20abb06768938613ce0c9c9c70c7c84111128e1845d837ea61c30a9d05be835f42de52f6185c6834d414060d610bac8a6841ce92361873a8f5861ab61f0b0f754d5867b020b5c92b0c38542eb139618bac8248c62c30a2b10b0c7c2c1ab53e6190c0823225cc30e8906698301c1c4e1ee7072b8a2841192089d0bd48287414aa0bb306994c1861c4e0a549030c3a2419a6097b0bbd834ec15761ffb062b8279c11920d33050e822724b430e751cd0c2d6453430deb0745824aa43430de506994fa867e4208bb14504da8615e60d329350c3a2419a60a1d0bd4834cc14aa0c571a50c34ec184d24a1845d87b9a71430a1d06994a2863dce0e571600832727e430a9d0ff385e5c3fba3b2185a982df43ea53321856c828e246431ea505594f48613aa1ff49690c234c670222c104914e486161616ab065c4c4861b361f0b0fed4f8861a760ae69710c5acc1a85362184698382c784234c09510c234c19963b411e10c242c2e061f03188049086153a1f3d0b5e87d4a6043338118e0480863ee20be50fd44bf0610023401054449f0610020da11cc04af063d8617350511831d415ea0c8c9ae0c3594158a0c849ce0c7a6416b129c18b9d8231a638308d3136087c0c79823b810fe949b0611a60a23071185c0c45830df30fe94f30611a61f0313204d30611a60e0b0b8582a2c12161f0b07458396c3fb6179b18a04ed0611a60ccb0b6587b2c12161f0b07458396c1b360c3b18a0cce043fa60df31dc08388c4c830cc305ae4e9061d120b690bb48232244830a891fc08234a58831efb06fd834ec11760c570f73881065802089c9fc0c2f4c1a912f8185448234c1c921fd29dc0c37cc1706092299c0c27cc2d860e229ec0c5e0c12452d8185468d6061cb6090b040d4e60610c20b8094c0c2c2c12b5318184bd886061a761ffa9f40c2d745d030b810bcd83a2c15153a818bc182fd255030829064e4ca061a7608bb049d837ec69030e4106788222271030e57160089c0261030c010f9d837ec1c8208f1044449c0616f60c070f738cc062da20ad1074482274193a0ba905148232252030d3b049d4c4061cb60a229080c30043e760dfb04448322411e22a018b588390264030a79045c4880611923c0185c8839025803300106694d00617020d490b8587c2c2d9530018ff98302c1a65) (ReplayFast.packedGroup 6 0x8890f96829b42f5a08bf04ef8200c12f20dc5121a82324100e0e070b9d87aec14f61ec704ab8b00411a60cd305c68214415ca0a5505d287e94180a17af0699825143f661ee3052982b6c3db6090b0f8582f6c1ab61fd306218248a486b1f91057782e341a6a375106ad87c2c3dd627d58f6a821d277ab0e890ffd85c1c130e16c7062b82324580216e5196a4a75619a60ad10fd485dec143a0abb06998eb56124e1fa5052a4cb5612f20a0318aa8389c124e08bb055d837ec2ef60889056887cb414da1f91045f82bbc18b20dc51ba882d141ab61ee30f858a5563db60a5298aac334c14aa1fa50602834cc148a0a1d062c8e7943f51225587448334c2f8616d104bd835ec2ef60d3b0b9d82aec3ff60c5706d382d9c122e092704f382324580216e5052a82e943f4a0d3306a1828741c1a36958f7687c724d2b0cd3055885e94642a1f2d053685eb4117e16df04ef82fcc100625150b68825ec1af6177b069d85cec15760c5706838249c58023014928ac34442f5e0e79188ac290c2f1a1ed504918d8561ab61f0b0f75834d410e9321586448885651c238809e0ac30041d12093b0ffd8e0561c820a1104644c05614aa09290f728bf962dda0d329bf2c5dc4119127e5852185e343daa09231da48356c116a1f0b0f75821d273cb0e890fc882b94119217a5052a4bb96701209229b72c5cf43f36085b048582c2c17b6095b14484b3963e160caa9a72c35a41d2924e59080822ec1cf60b7b1072c214419a13f658544825a414d20d4893b2c7bec1a7616c695b2cb1041111336584008234c15561e9b05ae8f30419063f710b5c4c59611a617030f818308a5ccb0ba304664d9961a3217589332c7c2c14553a6591b08248a54cb0d4b04844c996157609e69132c242c78cb082b05ac4b19612220e409a32c2004151208d31012830541a2a3c25179282a0415c216e10f7082adc140226a514d285a74187a0b831f844a69611a62c09048582b6c1ca61733130449a967e4a2c09048587f2c10561f2b072d82b6c2fb20c2307298a8241b4620689f92c5a746c112f259c288332c3d96090b07458396c15b60c3b07298234c411217030b9987f4c1b1a33809f12c3a2419a616e50f72823241a660e070f5d8255a784b08010b7487ba413ae38510f618e4841595202584008af141202170105ce8217466712bc584698c5144e8a3cc51d2287c0c19061e9d0bce8308c62f20e5b06ad8242c3e16174b070482424146223b89e62c2004151216e10f7082adc14020b0115248cce419863de11b5849d1610020a89046985c0c748a16e10f708280416022a491cd88cce2628b080104aa834043e020d9d0fce8b3a2748b08011f288382412122a8505188a92462f20cc3185882e041a420b2105108cbc413c6368516c28242c15562985055c4b61611a60adb072985ccc799129858469834ac17b61f591742c310c3fa5368586118356c3e162fe09542c200411a63ef910828d41453d22f710fe98c6e43d463ae9046082b046f720d2b0f4d87d64798223058fec8308c5a0b298104554d41668f20a889282ca82416ba0c231c0487a6a420b08d31e8489014196609d910a8834ac12160d6b056d8369413f20e529202c2a2411a629e9117c8242c19960d2b055587a6c1c760d490fac82d7479821f650b94822a418861eb90fe9829f416e53ef99e3c8a3e453d222f9048588ee417062178917cc234c2ed60adb074a8394c11ca2790947cc200411a60cb310bc8242c3eb60adb0729827e4187a0b63150482cc462f230b11b588288417013179965c8d9a242f30a8904698332c17b623b906a487f4c2d3a17291ee84f1e6151224791a3ccd9c460e1247984698a7a45ee21fd318dc87a8c477237b9848585dac74620e950fb28d42247730a89066582aac3d360d491e6087d9477a131b9872982b6c2db61edb048582c2c3e160ccb051d823ac47620e94965cc200411a617010f808ece42e061f0306118356c3e16174b159c4ece67ca22b3984388382266730801126c825547c7236690b7487ba4125e2d991bcc8cf627c73080105448234c190216e10f7082adc17120b5d1f288f7443d360d9b04848242c3e160c4b056d87f6c1ca61fd305a68f9a267b3080104698d9a415d216e90f74824bc5b32305904728a96465b20e530b9987f4c68623cc8996cc234c15b6090b05ed8d36610861fd2926cc200459d20ae90b7487ba413ae092f16cc8de6460b208e51eac8242c41e13d5985448234c17b61fd3132c8394c2db62809058587b24147635a8932cc234c2e662a5993848822264b31f470463834ec2e761ffb062b8289c748237b0982cc3a542ed6090b05558b8226f330a89046987f942d9209a504848a4641a952d99854488a641ca60adb06ed8242c1d160ccb05558232c1a920e090fb285ca41171229985448234c4632090906a585d2c12161f0b066582aac17b608eb06a487d9419723871074a48c6611a63ae915f487f9413f22e19148cc242c15560bdb1848832e25c330a8904698352c1ad60e5b0704836946fd21fd30bed830ec16160e8b0b5587b2c1172172906a44dfa62d860a4306114efa62f660d3295f4c234c53d21fd3047285b0c1d2a0cb917a885daa53d30a8905ed830ec12160e8b0bb587b2c47513ae984698268c11660da31fd4822c259d3080105448234c5cd20a810b7087b84156e0b8905ae8f9447ba21e9b06cd8242412161f0b062582b6c3fb60e530fe98268c7cd30da304584b9a648d2366984008234c17020e0b18c88242c2e061f03072d8308a48d3080105aa820fc1b1a25a89034c5c642eb13fa985448312c1496090b05858332c3ed623a986a487d941d292da98f6c85d626b5308430559496a611a630a9072982b6c3db609db048587c2c19160bdb04758356c1c56092307118ce043fa60cb31fd883a5261530a8904698a3247b92392904858352c1cb60e0919c087f4c18760e8b0f658c1c272530a8904698332c15560bdb06a487f4c3eca16c319c08256c1ab60b5b058587c2c19160b6b0ba5828ac19d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc11d31839026bc70a9d06698b38c1a660a57072b85cec11760afb0f638838c13e20e0505a287df41aa52ce39bb18354c1c0a20e3045d839ec10a120e38b7d8271c13e209449bb1c2a743efa30e1066b822ec2df609c704f882d126ac70a9d0669833ec2d8e0c570fab827c4168a0d33057e85bca74c7387d059d4a98e18020e89054e8334c2dda0829044287c64157a0e4106a987cec2e2608bb072b834ca77472fe504944ae8e6b460d3b0fa382b9c550221a29ad1c33ec2d8e09f105224a68e153a22a30fee4868e18020a9d06f485fa4160926a38ff389f0c117617791c4048a8e18020a9d04718d48c1a76093b1e0a839043d621f1904428231c158e173b055d82e5c2f761f531691c32f417813523874482a743e8e0ae706cb832743ea60829055e822124c470c01074482a741bd20be90bf487f3c19260e450b638271c1a7608bb0fa38a28410520b0493e1c3a2417ce17e70ff3834ec2e7608bb04bd829ec428628a094e1c3004153a1fff072a87d5411aa0cd5056a85f741a6e1ef70f6782a7c3d3e1fdf051f838fc167e173f04208290411ba16dd10d685e3c593a0a0b1dc1831e43ef217790bd782bbc138a3e4290a1c28a441c93e4386b08280c5886224318418be0c2dbd324386ea82e02448708d304f988b0258870bdb0fed8242c3e16082b1821cbf84183217589fc1c242c1c752f838bc68290c3daa31089dc1cc17412f2308305018271411a629fd04f9837cc152a1fd305ed85f6c3fb60c3b048582c2c3e160e8b06a582bac1cb60c1b0b8587b2c4b2220829841c7ab42dbd2083840082a2412120e09061888ff47102366d045d8331c2f2e3a0304ca8d80c3ec63e250b6f83324166236309b01c2d4c3f0a1f049d01c200415120a550bd287e9440c20ad10f888aff415de3bfd06948352414620b8d15e082e0277fb347d07444aff63f2220fd1d8e48ff615120bad0b6f8277c12621fb106a44a7f61d123edd121e87c4444fa0ae5107e8232473ca09271b3682aec3e5a0bad0bbd85b7c13be25150b68483f619a617c30ffd8201c1c0e0d3b0b9d87aec184e0c1706cb82bec3d8e0957052a87e941a661713193e827c4128a0a0506818354a64fb0bad13d6489f61d120aef1dde8d1f6119208071c3ec5cec14f60850983ec24c41211207d84ba8d84412112fbd864587d2a6f7b0c7105988bf02777b0a890469833242f4a373d0b68834442f5e0a430bc68248c54423621072d8356c16b6385106a48964412161f0b064587d9417b60a2b067583a543d4a1fd316d48e3426e7b0cd304bd835ec2ef60d3b0b9d82aec18ae0b5704938279c14aa1ee5069985bb43ec60c9d0bd987cb41b0616df0bc687b546c4225911884490f61d120cd30568825ec2ef60d3b055d87fec3ece0c5704938279c119217a5052a87b941a6639dd8b76832743e3a0bad070e4fb761d120cd30be1834a42dca3e9d052a82e943f4a365d0568825ec1a76170705c38391c162e0c570fab8a75419b20d3304d485c4c2de6174305e182e341b720e23054c8356c3e160d6119704d9761d121f9105d485aa415de205d0f9682ab4710209df045d8399c1259305d84368827240bb0801054482e346ea22a211b108356c70a20d4912c887c2c2e961eeb0484839d41462219d8b9a82e027d3b09271b3682aec3e5a0bad0bbd85b7c13be243505684b276117e0bf305e28dc72713b08c90fc882b42613b0e1d0f8e4827671020d75045d85a9a6e3b097906018cc72763b17791cf282b42663b0e8905da826b41ac237ad0bbc82b94503a179516008315c12ae0d3b0f5d825ec1c0e0ad10b6887e44119217c90688889342f5d281d95b68d7b43f220ad104bd82dec1a7608bb0b838315c12ce29d50b78839b26bdb0e891c768295464b20c2705138249c1a76173b055d87fec150e177b046485b442f920d11162685eba71db0e890bd282e9411921ffb069d821ec12f6240d0b684adb61d12246d1b36829542f4a0ba50fd28232440c21ffb0b68834ec10f6240c9b36c309c124e0d27069d82aec3d761ffb0bbd8379c6601246d874482d243f220ad10bbd8818415763ad49bd6cd19415dd27ad866987fec1c0e0d3b0f5d8309c15ce0957052a822743f4a31ad840e834ca435b378d063c831541b2a0b950fbc85de42f5e0aef1c168280c615a08bf05f9837147b9930ad8744829b47c5a2bcd0be187bec1bf60bfb0bfd8b1041a7608bb055d87aec18ae28a1070b8215c48593e2d8be187fec1c0e0d3b0f5d82b9c182e0d9704ab82274193a242d86818a7d2705b0e890636835d4154e1ea7069d82aec3ff60bfb15e6c322411120ab11bf24f736429a24cd0b8487bec13f60d3b0b9d8261c2d8e0a8704638316411320b45044287b8c2d462cd104294d336148609229266c2ac42dbe16ad17a685eb44c9a09de97a6c3a2411122b650f7d834ec3ff609870b6385a5c11920c59050e8307413260b4490a6c2bc413be0cad0b6f899362f1a1ed513f2839846691224d864387d1c589b0899044285a8c1ca61edb0f8585e347f1b0a4306ad8248a6f1b0e89134a889541bc2317506d882bc42ee209df046487fec1c0e0d3b0f5d821ec12f61f47061382b9c1b2e095705688b0043e2236f51f068c8543e5a0a6d045f8200c12f20dc516068265415ca1785057787c142d460e53056d87b6c12161f0b0bc6884427c1b0b090b6f822b44fea08bf0401825e41b8a380d1606c2954174a240d847a85c42701b0ae5057785e343daa33490fd083984769127f59efa829547c4a0c450fb182d4a7beb0cd30fd2834141a66171305a94a7d619a61f530ba987acc5deb1f7306994dbd6151208d304f9837cc17e60a15058a82a543fa608bf05ed85f6c18760a6d048582c2c1d163215044e8327413960dcb0f65830c413da0b6d055482f241a913175933a82fcc117e0a6d110a822224ceb0e8916da8c8542e121f2d053685eb43df60dfb045f85b7c13be0d3b045d8200c3ff60b7b046482b443f220aef053c890d25b6b0e890b6f8ef541a76097b0f7d8309c15a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105448374417a20c0f0487893ee4ab60c849c7dc2a2411a60a25046f82fcc1d292f7b857c82c126ef71efb06fd85fec1a7608bb0f5d82f9c18ae1ee7042b8e86a72f727ab05c04a5ee154e16a70f53834ec11760abb05f38315c3dce1f971d0d489ee2f620b6506424b1ee14060c749a3dc7f6c4485247b95e88388a70f70e0b0b8582a2c12161f0b0745820ac1cb61fdb0bcd85d6444863dbb85ae838f4124535bb870585c2c1516090b0f8583a2c1cb61fdb0bcd8890c6ac13abb8fc58aeac1216178315f04f2ee3e060a22965dc2d6462c20a22925dc2a742d762edb0f5d8240c1c0608170fee4dcee14320dd8939dc230c16b93b3b843983a1256770801072e826dc121e389b05c0835942d320d0b1ced884ee16160e6a9f1dc7e8417012e3b860083a24153a0cd306f485fa4111e0a6d16c9823243ff608070703834ec2e761ebb0f7d87d1c15ce0afb04ab822242e0a089d06f887d8c635925db966d8e76e11a61723045182a1243b7089905824fb6e105208c8976dc24ec3e763c89069d822ec1b2e0e5714fa8a28259b7226505354d36e10020d9905cc82e041c160a8b048583a2c1056179b1af58946a56b717790fbc85aba46b7177905474f56e10020b811dcd8342a4ab70a6b07358242c1616082b04cd8d7ac16b1365b8400821c42f620b8117e08382c1cd2211a962dc382c2e16090b0f858352c2d963130902dc2d6471e22f9b84d5829ac11f20c849dcdc2c2c2d562e0899cdc2324103a2fe49ecdc966c7e352d9b8bf883a126b3716b505ba4966e10020a89064082a042dc21ee1055b826dc6bd6177904cd87f5c1616169906b285aac1171249b854582e027137177905f74a26e2ef209ee984dc5de419dd209b980d820027e370801054485b843dc217790feb85a641aca0b5919008bd441055251b940d85d6272370a0318554a46e3d3625eb108dc242c12622a64970dc5c841701361b84848986e5f7a0e2a9d0dc2a7410da0c9d044e8a7d458370e03048187f7248370a6d0b588322250370a1905ae4c06e1c16336505c04ffae16b22feb84008266473823beb85ae8d994170133eb8704824243f6237bc96f5c7e0c16b935eb85fe8cd4a4bd70a890f4d8366c12161f0b06a585b2c7cd536eb840082e8418c20b811da482a2c17fa1ffd0745893ae2f360b5c9c75c358410ed28eb846987a6c1b36090b0f858396c3fb6338117428b48266d70c1905c048dae166217d5103e4b5ae14aa0c270493834ec15763c150bbd85b427cd70d491c2887ec41c11266b861e8248a74d70b9f04cf8c9ae10020975073a881ac2faa08b517404e1ae147a1fbd05ae4c1ae2faa0b809035c25d41cea0bd50f9a82d724f57089106a44eeae3d861f6e95d5c7e2c1096090b074582f6c2eb63d5292d5c7d8c2f6539ab9c698263412f20a9d132582a7c147e0b3f046e85b747056178f1d9585ebc2dbe0d61050187ab461571ed517c1825d45e5722431b95cd0c415d5272b86488294276570cd3131585c4c19261f79052a8309c1a4e0d3b0f5d87d9c18ae0de71715c34cc2dda3d329315ca8ac7be617969515c5d4c2f861f79052a8389c11760a1710054e0ae15620c890f7d827ec1bf617fb069d85cec11761ebb062b87d5c1a0e091705ab8389c10ae0a550fbc8334c2f8617af1a6585c4c1a661f630b7685ecc12520a0d05a14d32e19a60b530ba985a8c3ec609fd069987ecc7696175104944ed2e11a60b6d068e85bcc1486174305118396c12b6090b058582f6c14762243119087f4a4c970e89054e8334c5a66230b0576828a42dda0829068e8822c59662d53045d8395c19ae0d330b798862c19121efb0bfd834ec3d760be7042b87f74631730e10ba94862e153a328b0fee82f9c1a760c1706cb8a02a65170a9d1870833f42ea60d97069d85e9c18ce2ad31ab14822e18020a9d05f485fa45b2621a305f88bb4c3e8d230b860082a7419a63ff306f482fa42fd21edd16c982fc445a608bb072b8db4c1a761f47060b8365c2e0a1f63069985c4c501717530be18802e189a0d029ff9c30044be60d9705cb834ec2e76093b0683883ca7be708bb071387de414a925f3860082a7419a62f330fb18b2cc2ea63fb3045d82c1c3dce0e570b8e834cc103a21730fee8205c3d7616bb1079c81cc1c813f73840082ba43dd21f0f0ba7827141486095905ec830ac6ae70b0b0455495ce16b239738fe98d0c4105531739c048332a42e70c01054e87df440e60e41049d82cec1a76173b0f7d82bec3d8e0e4505a282414191209f09039c7ac479653fb3860082a7419a61f3b0b7d8271c3f4e0e670ff3884041c82094d0fee87ac43efa177d05a2827c41c5a081d06998315c1a7609071e59c284412512cb3854e8334c2e260893069987f741cae08bb0ff34bcce7e420b53045d85c4c19260ce70f738f4ce1c3a171c9699c2a742eba0cdd04718b8cc16a617131ca98d0ca5c670c0106cb82e5c1a76173b049d8231c1c821eb111a94d0ce18020a9d066987d4c48420abd1ae9839043d6208850fa38331c1a7608bb062b85d5c77d135d38669824ec3e760d3b045d8355c1cae3be89769c34ec6da716c71ad18324c1c892ad3868e8cb4e129a0e2c9169c5bec138e0a4507228324c13e138d3860083a24153a2c5305f485fa44c462d93056682fc4574533538ffe82d7246a71f1904424f54e4486092296a9c2a743fce3b130fee4e54e153a0cd30b76834cc18ae0e57069d822ec3e8e0d970ff387f7411c62a629629c3004538626a311518a68c112637931c498c64c51413793855883224642a1efb0bbc834ec782a24e496c9c223c15620c8910d18a70413f53193845d87cec1c821eb10508824a4120e0d07069d85cec18f61ffb06bd8289c44253893874482bb4145216ed04148b04c762608bb13094ec4e18020a9d0f9d82eec138e17270bcb8fc841c8217530fbe8380c1c8a0a35070282f024c270e7b05bd8301c1c4e221386688ec7410a12c138600821b4175a091d1ab1834ec1376097b05938365c19a216d1051a85de46bc6) (ReplayFast.packedGroup 6 0x3c9707114eabe3daa0a43145789cbc124636150fdf4d2be11be0b9f05f98c452515f08d3059185c8c17fe0c5305f98abc24e5f0bf315a38248a565f0801057487ba4195e174f05c682fcc100622669497c206412b2082b06158242c16160d2b04558290c645f0801054487f641bb20ae1046c490be605e0e889c17c3a245d9e302f84328e89c11761f3b17d3825ec1af60d3b0b9d87fec16ce08c90f768cec24b9f2ba7052a8b5ac124e1791055d8b85a5d9f1f2519678ff5c14da0bad1fdb4cb3e2f4a3a27045d87cec1bf61fe70bcb8a3dc18020ad10b688a99c5b8e179106f087fec100e0a07193e839041a76173b055d8906c1ace09470fc3833643dda0cd3064e87c743e5a0cf305dc82a64671e086f0fd78323c1b1a09790501835841a6a1ed504e28e68410e9338f85448234c1cf2348f194783494173e099f050182e341a6a1ed50521821d42fb235730b754ca3e79ee288f1247827143f1d348f85018fdca491f09c505018e7da511f270f16878200415d217cf17b087c3a4e1f1f8f065f8363414060d61069a896825a1f080105018e7dc1ac20b590415828ac1c56092b048587c2c19160e8b066587a6c17b608eb0fa5837ac6fee0a81055b826dc3e6e0b8d10354dfde1512385104848382412620d490fd889f9c10fe1fbf11214e7de3dae094f05c78293c109e0b8d0f6a834d410ea30ab197bc2bac45ef393116fd4f3de181e090f06fb8e3ac171a391a947bc30041d120a9d0669825ec1af60d3b0b9d87fec2e0e0b8707238269c1b4e0b670464833643eea1f91050e87ee41b7229d50f8e82bf42ee60ca10f7687f741c820911061a8238c1c1a1f3d06a94fede18020e89054e8334c5a6e0b490714830a43f921f1d0b6887dcc19e6097b06bd82dec1a76173b045d824ec130e0b87072382d1c1b760c970bcb833643f720cf905dc85e441c8220e3119b8354c2dc609bd06de82f02466f0a9d0fbe829625a6f3a270732822ec1b8e0bc70f9d834ec2e761ffb06bd8b71a4c6f0ae714808f65a546f173b059d4c8de18ca2ba719038f65c5f4e097b069d87fec3ece2197184e4ff5e1d120c9d044e838a4143a33d695ebc5b8c16a533d790ab8232247af3d9717d38327412f6218110cb4e75e18ae0957069d87aec12f60ae707038cc024daf0adb0f6d8ab5e12161f0b0f4d8356c59af0923071185e0c4e7538d785388361251af0e8906698e2046cda3657045d834cc3e760de51ecb82954193a089d07148287440c208c917d38855e3ff60e65069d8371a6caf3881045d87cec7b2e0c9d10cb87fec3f5e0d3b04bd8c39a70af17fd06fe82d7260af3de7043b4815e18ae0e5704ab834ec11761ebb04bd87cec1c0e2dc69ecbc2b9c13ce0d3b055d87fec2ef62dc698cbcfb841d09219787448334c2dda0bb315d382322752f0a6517b34aa5e12160bdb114bc2b0c3fa53c9784698dc5c3fa60bdb0fed8242c3e160adb06cd8bd1c14a53717846987d0c10e60b5d120b8294a462f2dfb048c85d625a2f0e1905c04d45e2eda0ab2928bc2004151209d105e885fe2422f0e5319e385fe25c2f177b05684d85e105222c70b684e85e6dca08d2950bc34ec1ace0ae71b4a4f05e17ce0d3b060b4d05e3d8a0a52920bcc7843d35381785448234c3ffe0e250bc4831241ad238fa93f3c2a2416522e3095f3c27d43dea174c91f3cd86c2eb13de7840082a2413a20dd106044e79e113a0c9d18f3c3074673521e7846987a6c17b63f669b73c2004151209d105e8837e265cf17a31de348b9e7c421ffa9e73c25e412b12ce786698315c3eae2da69c73c801c183a3c889873c9c0440e22fa69fb3cc44416b92f678b7685eca6ecf0be3052949d9e19a60e27072b8e69c14a92367869d8309c14a92d67869982f9414a925679f308309a72cf31a704694a59e11a60a7304b98294c5bc20e229b33c7ee41b720afd06e14a99e78ce0c009933c21cc1c45226785218c19a78cf0ad10b6885e4458c9246785ed8e19e70120e229433ccb1c17b5306784918b4141bb13fa78515825625f4f0c0105688b41c2f220e4095d3c27943f220a5511c382b425b4f16f306994d69e1bc61fd292d3c2c2c169539a78632834ca534f09791b534c69e1cb60adb049185ccc1ca536a786c68ca9a4d4f0e571d53cbf9451412aa7871482952654f09590469820ac14560e2b048587c2c19160bdb06ad8276c1c46372784918394c14a6087313c84cc9e1d120cd30714829946a4f31ad0b8e4949e11760c069c93c30c4156208cf0f6289f1a7c4f16ed0f8e832742f5a0e1c9d13c3a2416f60c071c4e4889e16160c2a9e13c234c1a6a0875057587bac12161f0b05ed8356c3fa637c785618388a4f8f1fa31de3c394c3ff233c78b6d88f1e16161faa9ee3c210c12452dc7860083a2415a216d10bc887e44702921c78444832245d8f0c01056885b443e421ec107204cb1e121617aa9163c5dec64ca0c9c9663c300411120c8905b88a802518f0d5b15a387c2c1bc6295497a3c5ef416b937478fe98c48416b93b47855e87f72568f08d3072d8356c12161f0b05ed87b6c6bc21fd294a3c382c1516090b074582bac1cb6179b043a8248c147a0b5c9123c34d4530d3c4785628204c14a5344792108911e2dc63f209c23c3a245cc208bb06fd8222413521ea9044e82954570f0de70f5d8349a470f0927055d85dea5b0f1ea9052a4d61e1b8a16c5044f4e61e1352089c94c3c21d469a21eea90c3c2a741aea177d0bba4da1e740e0c009343c3a2412761f3b069d822ec3df60ae7060383224710f3edb064e4a21e1d120a9d066985f0c10660af30f8e828a415da0a39069c8f41e3d7a09429683c38442da1350786448a384514139078600831b419120889044e837041be20c2d06ba4e81e3d8209c1051c4c81e1d12093b0f9d834ec1176097b060385b441a2208c89003c3a2419a61f3b1e44822ec103a0c07072b8a2845fca08c896fdc20041cc23e3a92fdc294c15b6090b04d5829ac11f20a84977dc7de42fad36fb869582aac61113afb8fbc835da55f7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b0fed88a5af3c30b35073a5678616161f0b046d87b6c3f2634172f305078615d61eeb048587c2c17b60d5b2b70c890c1c4566e1840085e0c13aa0a23043a85c34e5c30c210ffa83504170142e184618388c1ab61f0b0f7582cd410ea1f4137305138645ee0e5abc70c90c44d5d58e185ae8f25c70ce1e9ab870c8bdc15b550e1854487ffc1b9208ecbfb0c234c3fa63967048587a6c43ce0b5d07298b78477015b6185ed87f6c12161f0b072d82b6c1b3626d10491575864e0228e104445358611a61fbd0fa19958610ea372b0fe95e58611a60aeb04f58242c19160bdb04ed87f4c10e61f92af30c5ccc16c56e6184698210c15ea7a613330c230c15864860bd30c20041c460e5b04858382c10360b810fe083232f8c308c304be8234c191a0e8d067a831cc3fa60ab30fa28358ad0c30aa906a452186b7421fd2b830c27141b8a0b4eb030c25d470d60e74bfd0c2d743e861fd2b7d0c2b6c3db677a1848587c2c3d360bdb06ad9e682b7430bdb0fed8242c3e160e5b06cd8d58287430e89054e85f0c143a0ba913b3833646ccd65a185ae87d0c1c4579a187119668611a60ac3046187f4c77020b5cb0d0c2e6416b941a1854e9da8419a55ea187448365ccd423e60bb50c328c15460b52b350c3a242f2e0857045d87aec3dce17fb044e826a4111142a1860083a24153a0cd31730822ec11f60dfb06c382a5c2f2e344704448322416e209a90bb885aa41362089d04e082b9c2dce0d3b0b9d82e1c1c8e0c570623834cc12720ad926909f48616a61753045e85b8a9a430cd3068985dcc14b20878a290cf71c3fa5792196c382222b2432a8106445a4861d1217c9051483224193a24a106fd5f8863daa6d81043a837cc3dd62161176f59886153a0cd326109af0419460aa306a785ffc14160a6d138082d4c11761796a610c3a24153a09dd06ee837fc1c9e0a0b053689c0411761f3b06fd8222419122ec73b80825ec2ef60d3b055d87fec13ce398704645af0689820bcf0b6f90f0414160bbea1e0c2efce98238811ceb822ec3e760dfb0fd79730410ca0ba5104f89e7c14060b8d146b82b443e1e098f0527821dc3dae0b8f04a782a3c3e220a791b1083594118a169916fd82d6471e236faae60d5304ee0232150fc75d30614da1f8eaa60c7e3c14da31bea260c3004153a34bf25a087e0418820cdd0f6e82abc111e0a0b05368e204642a08bb3b80823ec1362384718568b8ea96830e8906699b204169e0c8f04c78293c129e178f05059690416920d110b68825ec1af6177b069d85cec15760b870fb38315c188e091704938279c14aa31ff04198e772b4830c0107449110414aa0c270493834ec1576093b0ffd85dec11920ad116838f00288830cd320208d1fc15a216d118bf82c447afe0d32a020c3a2419a60833059993604574e0da90bd482a3c15a20a790bbd82aec13ce089d05d68213c2f1a1ed521405b6061a6a29bea6c0c30041d123207046487fec100e0c07069d85cec1176097b0fe38299c3f4e0ad116838be9c129a0e4105c685f94151e1f210450829e43daa7c81042790a061a6a39bebe40c2eb419260b2cb640c3a24153a6701046e85b74117e0a0b05368e2046cda3215045d829541bf608890f549dc047c5a08c8bb80c3a242f923616b380c3a249202176f0505829b47102366d190a822ec14aa1f3b06fd822245d8e1ea904bd85dec1a760abb0ffd8279c710d4901860083a24e4022c01062b8395c12ae0d3b045d87aec12f61f3b070382b442da22d07068888802e4030e8906698dbfc16920d110b68825ec1af6177b069d85cec15760b870fb38315c188e091704938279c14aa31ff04198f89a6fff0a890469821d415d6090b066585c6c17b60d490fe9825c4142617cc98ffc334c44fe0d33056c8a21a6dff0c0107448334c637e0a6d0bd68237c17fe09ff053f82e34777e347f056885b445a0e0b1118bf834cc7afe0a5510b78309a7aff0e890669836a415e608c9150b87fea62ff0e89062b8255c1a761ebb06138381c14aa0da90464489fe19a6205710d08973a68ff0e890669825ec2ef60d3b055d87fec18ae092716b382322777f0cd3041982ccc3daa0d35191b87fbc14f239bf85018a6fe62de3c2698dfc3a24710232151c23822ec1192320706fd87fec11123cbf869d825ec5d8d34bf8bca8265479be0aaf046f82ffc13fe0b4f0bb7822fc18ca086505d28db7c2f5a0a7f05c68280c1d120cd3101f85b4412f60d7b0bbd834ec2e760abb0ffd8315c16ce09e70464834cc143a1f1d047a87bb2407f0cd3058887b541a6a0875057587bac12161f0b05ed8356c44862edf053c87fbc40ae26371217834ca5dbf3dc71e134db7e710232151030822ec5a0e08fb04d84f37e7b3e0bad1c408e75c71ce08bb047d837ec3f4e0e6718af8cd7c2f1e094d152f4cd7e18020e89190a89e7c3f9208410bd782e941361315f860087e043e9e088f043282e9413623214952fc300419a6279f06478319410ca0d33103082c4c103a0ad11683834b43e420e4093cfc3a24642a08890fe48827c5d8d3d9f860083a24763e0a6d1c408d9b473ae3215045d87f2411f616fb06fd85e5c1112209f056885b442d521f210f60837c44fea09b0904fc334c2ef62061055d82ecc49c13b1f8f878323c131e0a4f043b87b5c109e0b8f04a785e3c111e0c65043282e941d1e0a0305c6825e419a6356f102b898dc744e0d33045d8e0bc3e761fe705888a99c1a6a097b06bd834ec2e7609a706d387dd42d8a3aef11218a7be17b61fdb048587c2c15d6170b1377cb7ec64d53aef97b782bac3dd60deb048587c2c1d160e0b0f4d8356c12560e23118b89cea5edf0a9d1935821d45bf616d514a383834177a0e430fee4d5be151e1ed5069a8891c62df2f2b043a485be1a76093b0ffd888026cdf080105f98248c1cb6095b06ad8242c16161f0b0705834ac3d3608ab0f7587b6c645e0e530529834f47b5e33af84aa8355410e93daf85ae831f42fc63a650bfb87cdc5bf531af85218c19c12460d3d19f08396a4d5f) (ReplayFast.packedGroup 6 0x1ebb0f7d87cec1c0e0c8934f882222fe9371f1184057d263ffe43492ba4832dccf11574984698282c177e438905ae87a6ce9e2090b0fe98396c7b8d4349bae885ef418fa17e30711907841cb6095b048582c2c3d36085b30a485eb43e6e4510b0a4c7ffc196e61890b5f579263ffe0cff05059d122ec930a9d04698334c3ffe7f8905ee828cc19fe7e89362482d743d36090b072d9b9c2d893544920d09d1269a1217feaa24c365c10ae0d3b0f5d824ec3ff617fb064482224ede20e13063f5fe26bd121fff32f89fa24196e5d8933c4c2bfc3f5a17bf0b5f90e2416ba1e9b048582bac4ddd43898bde831f4bc215d898fff9d7442f7a0c7d0711907841cb6095b048582c2c2d7e1e9b042d986261cea45513d485fa2614da7a30af44c3a2419a61fff2584825b41ada08b70617839fc186665f10b8e82b9c2dce1ee7069d85cec1176093b064b837ec2f2e0c89040083004153a4d0905bf9e6c416a60bbd0bae82d7488121e9b072082314121617c1041582bace4120b80a584d74241bae5309b2f893424bc114309844489d941a895d09ba849e8c2da130aff2684c2b1488e175098bc996422aa1308bb064482224180e76f0ac84d97c4bc124a0905de9f0244a4e79b0a084c22ec3e762ec6af04d28242f7a0c7d20f091442ac130cd3071387b9c1cae0a551b5085c72941351f135b85c82610020e6104ba85b042eb17c0985de8384c87e240090f9b95026191276f10444510262d6216e2bc04c30041d1208c906f8832c415f62a37072050026153a1efb0bfd834ec3d760be7042b926c2cfe30cd30fb8830741112171d0bfd87acc3d76085705a950fc6153a093b0b5d834ec3d760d97040b926c2cbe30a8b248883a2c2f7a24eab4f8ddbc4a3e217beb8f8c5dc4b6e151f184699d3c41c261fd305ae8210c5dca1e9abb78c30041d120cf123b851bc610521fc90b8e8295495e30af3070e5cbc617661eeca978c2f6c3fb6090b0f858396c1b362f4707115d3c614260c1335b8593c6189a3880a278c5e5cf3620e030ba95a3c618020e89062b8395c12ae0d3b045d87aec3df61f3b07038322411124771872087dc4b6e30cb104645adc611a60b5d26b887a6c10e63866a1b8c388c1cb6090b040d87c329ae30b5d04898cc24133565718b9a839d28ae308d30ba282094cce20b5d0f4d8366c12161f0b072d87f6cdce309230711821ccd5615671b1a883212cce317bd053e8388c1cb60d5b048587c2c1c160a2b0ff185edc5bf60b58b638c200415120dd105e892ac2c8e36fa10529511c63fc67871aa988234ab0e317e306f19274290e30b9928585c1c6156a0bcca838c300452f6377b06ba8222419120dc13bd8c33c41c8157b187448334c180e0887071387b9c1cae0d3306f28207440420a55199382322db6317e304e685c3c13da79b1125082272f3630a9d0ff385e5c93631fdd0ba9822f416a561b18fee834ec17cd7eb1ab588248c1cb64eb1848587a6c4e7556b185619aac43fb61f0b06cd89cead56334d9046952ac6a96272b185ae94ac63d360d9b048587c2c1cb61fdb32888248ae963261b0504552c6ae62092306ad87c2c3dd60b35043a87b541bed50b185c282054130940b18b968222418ce0d3b0f7d53cc61c260bccbb98c33141909573184698210c11860e23072d8242c14d60bdb0fe985d9418260b9905c2574c68a6275d106e28210cf1c15531a4e882b4cb1c1453184918396c12161e9b05ae83714fc615131bf18984c693a26fa11bb35f8c62d3a78e104218248c1ab61f0b0f6d87f8c14a57a31840082a24b5a20ae10b7082784156e17b705f995f442d3a7fd104918256c1ab60b0b0f8585fac3db60dc504699e3841ca61f3304065ff4611a60dc53c7085cccefa36fa1072955f469ba20923072d8356c12161f0b040d87b6c1b8a08d324e88294c10e60c730546537462f0675d185ae87a6c12160e5b07118371472ce3c96a4e8d6d84fec171d18fed87f4aa3a3080120f0924441c460975073a8396c2e6a090b05c087a6c3faa0b5cad68c200411a657510b8187c0c110609ff051182fcc1cb6095b06ad8242c16161f0b070585fac3dd640d13868c25d41cea173519215034610026f510bda9cb82dea30801043a87d04f4c15751ba4882fcccd22665129a887f6c3e16170b16fd54d46baa27950b1a8c2d941a914351841087d0417015d518469965442f7a1f430fe985cccfca14551a17082002f2a369512ca8d24445bf5695184699794417060c3d0fe9821ccfca370e10fc95794616ba179b074582a2c5bf5565194a38b7eacca357e13bc89ce44d8a20b5d0f4d8242c1cb61f5b056d8388ced226be0b628c234cd0a241e10711839d412b60d5b063e96782d0a308d30fde85ef43e860e750fe9827ac2e660c8b04ed87e4aef230bdb0fed8242c3e160aeb072d8366c9723606107115ce4611a64591073a82bac13d641e104858322c3d3609db2d4882d728b23080130c8832d43f7a41e124888c1ac12e9619185ae87a6c12160e5b071195a44ed230ac51cb355a461b8a3c96b348dc2445bf65810bd48d4a444fa95a918fa185ef43fa609a30fc954a46100217b5061082e042e8278112648c2e8c2e79749185df9cc4417aa771104ba85e0ce1222dfaa448c7b341c997091870585c2cc123090b0f858396c68f60922b788c7f6c2f3659a0bb88c2bac3dd641e1048587c2c3d360bdb06ad96682e6236e11348882d743d360d9b048587c2c1cb61fdb112199446f2220e22a288cb7ec1ce9791184699644610862296b488c2cd4a221491187059f7842e155111842187b5410ea4d6120f05784683c227d4b708d284444860bdb0fed8242c3e160e5b06cd89cec14454a1184918396c1ab6090b0f8587a6c3dd60b5d059a89f52e82308011d328c424196a306abc08c2cd416b95811840082fcc12463a6518848396c12160e0b0f4d82cd416ba77e18fea88672afc30b83051e830f412ea796120f05af8611a61fd31e4b821cc3d8a0b630fc95f78612161f0b072d87f6cadc175e185ae8366ccbc3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83d12828b7ece8214df9866985f942e7269f90f5982d4c3dc65618b4fcc24a41bc21fff0688829bc114a081905218899c3fb208d918b887caacdf31fff0fd9837943dde1f451a608b7ec2d320b590415828ac12161f0b0f4d82f6c1ab631c0b27cc2a24153a0cd30fff85be4faf21f630471834cc3fba094d05798379411e61eef0ba98a8846982177d06a4838b42f7e08c516fd85a6412e2205abebcc7c146c060af8b6bcd4d6419121efb04fd837ec1a76173b045d82e1c168e0c5706838311c118e091705ab82dec1c4e0a5504b2969e41b8a0caf391c569e610025c79057485ba4199e092f0b978a69c195d5c798fff9c8e49d72177f047f8203c10be17df04bc8363419a61fff236c82c7c87720d3305999bfa46de253b932dc87acc3dde16bf044282e8c2f061fe91d0b54ee612520de12f1c50ee63ffe1fb306f2927443dde1fe30fcc897eacb730cd306f282b941a660af90f5987c12e3730a9d066985f0c1a720a3906d98f41add7309b9056c53ae6fdd2098d04bc82004a572095505aa8327c107e093f2fec54ae6d97228af06c18290c9bb20d6eb65cdd2e4da714cb9a5c88248ae9730a890469828941a4a0a5f339c824a4ac1226d7072985a8ce3b217b3040f822143fd20c391133826bace730cd30b7682bb41a660de5136b82b641ca60a530ff1950e4635e09aeb69cdd4e4181e7a30ba9cc334c927216ed069987ecc93a2169d24cc524e61252560906f082cccdfd236f12f1cc7ffc2f06092304ad82c2cdf4217eb054d8394c181a0ba304765c8e63ffe170f046f82ffc15fe1f3f3f7482634e0727a30aa1cc3a24153a17c30b76828a4abb23d07051c5c0e619a60a79073c87fbcfdb2176eafecc334c97b216ed069982b7c3f66272f06c18290cabb20baea5ecc24a41bc27dd9052183444175d7dd9849187fd47c12095aa6ecd5764ebb30d110494557661d120cd30b76828a41a660d3906f282b62e3b31fa304cf5476619a60bef06b79fb661bca0d111dd15bb6611a61e9b05ed838ec42620b5ca36cc334c3ffe177f047f8203c10be17df346c829e41cf21eef0537837941a2208d10699824a413720db3069c5a366d6b20adb0f6d8242c3e161e9b06ad8248c1c461783066987ffcdfd23cc10599886843ddd6b5987298294c2f464528a9acc7ffc18620ab13b2c85dfc11fe0a2f042f85f7c15fe0b1f0b5f87b143f460e530f6d87c2c1ab60d8d372c825e47b016e5984bc8f71cdfd17659840096a64db3243990f6295e64d8b2659904aa85d5415be42598fd18394c53c208ccb62cc234c16461f230451836fc1ca616db0f6d82c2c3e161fab048d8356c2ff208cd0fa6824542dea0df5049155e6611a617030f8187afc3f460e530f6d87c2c1ab64c99041150e663e3e171f060f99662db3308010574827a4724e0dceb2ccc3634158a6e9928cc825e493336c712294991c2a33309793f4c85e8cefa17e99870f82e8cefa16e9985448234c144a092504cf8207c3f462116ad4cc5c3c11be0bff04ff832bc2f6e1f3f044f82efce9324c9984c69dc02e9330979244c5526616f60a47071382344147209b9052a5226610020a89308c8298c2f0608352c8c9c24412460e5b04ad8242c16160ccb040d8286c1236085b06a483334119a173d0bb6839342d9a1ecd058c940641d1a0a9105c0564662f065619049182a94ec3264a8b08cd14a4ac320aa50421992a41246761994c0828eaac330a890469940641c460e5b04858332c17b60e3b06a49daa43fa57c1984698389c3dce5609052a85c741666096504f694064d0330e232d948dc241cb55019b3308234ac0330cd30f738395c7142171cb7f4de384f0e14fe98669936a498d25fa90f5982d4af7d30d030ba956fa61be20888b5f4c3a2419a6171d0714820a42dda0a55305485b8c1a6608990f728bdeacbd30c010478832842f7217e4b4f4c300412760cfb0720823c4895217e4bf74c334c3df60dfb1620834ec11760af3062b8ea9af5d30c01074482a7419a60c890444832c415620829072083274514208f10573822ec1a7616fb054b85e5cf3621ffb072385f1c2ea669a906be912a4106617e4bbb4c3a241c4e0d27045d87aec1bf60de72c9052da6180255691730822ec11f60dfb333483224e652178104d8555a61d121fc907148d41af2d30e893b34822ecac1208290644827ec2ff6173b0f5d8325c10ae2bd6bb34c2a5c2f2e2bd6b334c3004153a0cd30f9d837ec152e17973cd88390419120b530bae826cc88114c6987449c1a411760dfb044487aa413520a5515c385c72e0d30e89071387b9c14aa17a90b8e57ea61d1226a13ed4822ec1bf608890f5482954144e0d270b9d87aec16ce0de70f7685c72fb530cd307138395c5acd4da9874485e5c10ae08bb0f5d8389c2ff67920b4d4c2a74c3520b530bae85b8ac3530e893cd89002411760c89041495822ed530ce52a5455aa61d120d970bcb8215c1a7608bb0f5d824ec3ff61f670f7385fec1912088904149d2a6ede23d32aa54c5fb416e564a986318d45a89530c01064482224ede27809239487c842f7160a98744827ec1bf6173b045d8311c3dce0d39051485c728e530c010650837c2b6530e2305b98fe0c1cb573298744832241a0a0b5306cb834ecda53093b0ffd8b31c1191552986009c4a41d1145298f71915c4a5e25bc90b5b94c22e2531f710678823243ff60c07069d822ec3df61f3b120d83902cc530e89044487bec1a761ffb0bd38319c1192094d060e834b2f8530d3b0b9d82b9c11ce3d32ba14c30041d120c2705138389c1a76173b045d824ec3ff60c9706fd85e5c1912088905a9910241c820b71046482ac42dc55bc9bb2497924a7914bc986449cb24111153c98fff997c49b920e7f05059342416fd4dc98fff9e7241c5e0a0b268482abaf3935f4929648282c58020c57072b8255c1a7608bb0f5d87bec3e760e07064482224ede24d0928f8829fad5932cc7055882322e5937f49074454b263ffe6d09066987ffc2f26080b0bf9834cc18ae0e5704ab834ec1176) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b128d572d6916a6cb58521820041246709106ad8b7ec17021f0b060c8ac22916b1eaf24229a394a0322dfb0bac8c5841c456f358669834cce90a0e5735f2822ec61017b35856f822b43dbd6b3586fb822b42fed7335b6bc9d89412f24934a19addda4e94a0a5506589fba4191175358600823c419e21f2135f29c7942dda7484a49ac3004d06a17810658832243df609fb06fd834ec2e7608bb063d8315c1a0e0b7b071382954e86a523587448334c10660de52b04828a4986b085104685d0d619a60d330b768f054125178358bb1890842f65683587448334ce94a098d31d29c754106656a506899d0a4f2d20a55055887b941bca0c890f7d827ec1bf60d3b0b9d822ec170e0b4705438311c118e09172b0482b6415f20a2905769c6e443b571d5b43282ef4a1ca0db1376a97b562e5e6d64b76ac2004151257550f7082524156e09b7060083a2419a66f55067882bc4d1e20e4135f2834cc12760837069d87bec190e084706cb83224193241150be485acc167217d704529ec52deab1f37069a9f8842e6d57558469969541cba0b230b9187c8c1146090f06009795410fe0cf107208231412760d3b06df87bec184e0c89052a830c412ca0e8505358242c3daa0e1b0466579561a6a6e5585e685c6c3e36090b058582bac1a164510ad2ac334cb8aa30810578822ec19ce1ee7072b8b8aab8ab08d335f29d21416667b95062e85c0c181e31650b8f8396c1ab61f45048587c2c1c160a2b0f7582004e4122dfb05c085cd474c97b95840082a24a32a098104e882f442fa20e49363885ddc3e8a091932ca95aa4822965958b5187fe41bee0c6b05ea83a2c163608cca8cac2a2411a65b150512824941a4a0c9f040f87d14f52966958bfc94e941d097a95b24a93b94173e17c1347295aa4822a0d350b518a51c17f22dfb0fd58bec41ce96495860083a2419a60cf10720824ec1a761efb06438211c1b2e0c89064c904542f9216b3059c826bcf62b0819113356c5610020c01270a825541aaa17552372833c41c82093b069d82b7c3df60d97043a83224822a16eb061885a8ca22b0b0b048d82332822b3b21054e5f8561c82171d1f10824ea9c2b08c5230a87e84a03251d0a30ac30041d120cd323f287c4c19e279690720824ec1a761efb06438211c1b2e0c89064c82d4c2f9216b3059c93f94d1ca08d324228b7eca3a2175905618e5ca9fcb0e1f0f578c2ac908a2dfaa3f2c30049dca1f2122f25af9619a60ab1064487bec13f60d3b0b9d82d1c18ae08c7057c834cc3ec61f04a2f2c3a24d9ca0c89041485f24e3cb08d104bd85dec1a760abb0fb38279c7a654ee586008390469e20df0b372d40641c4546e58400825541aaa6ae5b97287b7a95cb090b070d5cb9611a608751bff82bac83c20e731b845b39619a61efb06fd834ec11761f67062b87b9c5c5568e58400824641c323e80a872c300419a608890f7d837ec1a7608bb049d85e9c18ce1f67062b87b9c1c820d330b7685c741c3a436584a687c4c3d6a0b2cb6b2c200411a60cd3057485ba413d209d7053b8333c125e4c6506d8822243df60dfb069d822ec18ae0e270699829541666096504628256410560a2b048587c2c14d60bdb06ad891ec15094c6585448231412b2082b04858332c14d65670b432c2a743fba470505f385f9c3fce08170b76834ec2e7608bb0f5d87bec15ce08e7060385aec191274a9044454e967dc217aab1d2c2a742eba56a5238285d8c2dda65a52b5482d4acb4b4685121085ecc6ba60d5705ab85d5c1a76173b045d87fec2d2e09fb25e495a14191156a587448334c106661a9047987dcc14aa0e270693822ec3d760dfb06f3832241052171cba52c30041d120a9d06699a484eed22687052a83904fdd20c89044482ac410521f210478833c451420c9d045d82b9c2dce0e870ff382a5c132e0d3b0b9d82e1c1c8e17c706239e4942eba79b1047982e4af24b0a9d066987f747e420c99122385acc16720833066c997a411fa7ae8bb12c30041d121fff0bbf823fc196e080f05178217c2fbe0979301282954184e0e270493834ec11760abb049d837ec2ef60c890444832c42f925dc4b012c259418020e890fff9141418620cb10558820a42f920b1f36e282f9c102e0d3b0f5d825ec3df616bb236257716d08a0e40b6e2c2a7419a60b8d2642820cc9b0a175d3f22947142ea6177d2d625471618020d970bcb8215c1a7608bb0f5d824ec16f617fb2362c390471c208d0ad62c2a7419a61fff0fbe835f42d8a7745069d8321c108e0d97064c82d4c2d4616b3059c829bc114a0819040285eac3f56090b05858382c18562dfb0bac5dd1618020cd3049d87eec170e0e4705a385f1c1c820cf938a287a8411a265e906bd82dec19b2173b045d82a1c188e3f21064c925162d660b38b8a2c30042f221f21218485f92fc8b0c01054e8224c3e2616fd0f7e823f4848a0e41049d82cec1a76173b0f7d82becb7d14245b822822ec16f608270bf29a11411121efb069d87eecb08b17910f505a116ce0a0c00a422d761411a5704586008334c1bf60e871f90822242d661f21064c8234412f60d7b069d85cec3ff60b87072385f1c188e69e9059c83362bb0b170b32f0924429b0b0a9d0fee85d8cc10a4685121085ecc6ba60d5705ab85d5c1a76173b045d87fec2d2e09fb184095a16111276f105c951a1618020d97042b834ec3d76093b0b4b85fec1c8208890678823c417254c85b37c9d216153a0cd3069991c1418ae0e570bae834ec11760897122358216180279b1200490fc411760889072082decce0b1f21046851c1618020cd306998315c14ae0e57069d85cec11761efb0f4b87cec610279b104449dec417254505864487bec13f617fb069d85cec3d760b8705a385f1c2f4e0c6705f38315c1a0e0c4704638215c2f1a0cd30fff993e4163e66f9069982ccc3ffe4df9057282b643dde34c137fc824a43ffe2dfb06888f05414de17c105218ed241baa3108b7fcc3a24153a0cd30fff828a43d660db3069c85afc16a60a6f04498290c3fba) (ReplayFast.packedGroup 6 0x645d053f85ab4197d645d8656822b4177d785d85ba835d4197a0e34a42ecc78410a5705d8fff9eb34803a5c9d06789d67414aa0965280e90e7419620c8904fd85cec1a0e0cd338ce9923411e60d32a1cec334c855a73ed069985bb4b7d9759d8713972b411760cb106fd83222b33b08d30fe98a82448cd719da34e83794855a0cb1064487bec1bf60d3b045d831ec16f6601ca34ec334c3ffe0d3339f6832c4191209fb0b9d8341cc91a501cae4ec334c11121efb04fd837ec1a76173b045d824ec3f7617c70bd38319c2d2e0d07064b82d5c1c4e1ee7052a82594e03a7ee904c690c74c63a0d3339f685bb4b239631da0568334a863b0cd30f71823cc1a660b330b7685c7413da082d348e9647619623cb2b48ec30041c8208d333d6986b4ef5a741d05589a87415c617b306c1825e4b83a0923154b8396ad43b0a9d0bae8364c15ca6c1d053c87b0cb83b681904695b0762dde16ad0ff75d076153a0929240e85d741b26084504a887a82903b57ed054e5c0763ffe501dae9682bfac03b0a11261a5007618ae68f1069d833c43df60888bbf6c2534125957ed8fee83a4c3dfa58450bf256fb618020cf105169f852e7db0c01066997db411121efb04fd837ec1a76173b045d824ec170e0e4705a385f1c162e0c57046382d5c16f60e4106999ebb43ffe0aff0fff9ebb4ba5946ed857282be2f5db0c010b7694bb4bb9a08a1046854bb618020e89054e85f0c2f920d11066c977343d6a08a10b5087f741b8617b90bf290c2419f20ce30bd987af411095f6d860083a2419a61fff067883904d1e2093b0f9d834cc1a7608bb0599825ec3df60ae7044b8355c19120ab1041485f24b8da177f047f832dc101e0a2f042f85f7c15fe16bf058f825e4ecd94e6d8b5a87f72ecdb666d04c685b42ccdb526d0bc182464106a0923264888c2412b5526dab0c8234c17c652f10fe9571b62e3a28a104f682634b0d9546d846982c8c2e460852bc36c2f8c10a5586db0d699eb4ef5a406d0f9f981b62d5a0adea036d7eb4195e6facafd6d3eb4df5b09793dd653eb62d5a0dcebbd6c2ffc2d5a0dbeb3d6c237c2d5a099ebdd6d46b415c63a9706c18248ce1220e5b06ad8242c3e1666ad05158d61cd35a16ad06fb85cdc462e0e1eb4d6c5c3c2f6e2317044f546b6107a7eacb0d6c27fc2d5a1ebebf56c234ccd5a090b072d8388c118675e0b356c234c3d360bdb071d82d743fa61f4305b99bb64e9e142ad8669823cce9595cad86008309c65020e26ba56c334cbe5a08890f7d837ec1a7608bb0bd38319c1c4e0a552056c2bcc129a0d2caf96c30041d120cf10720824ec16760d3b0b9d825ec3df60c27053d8322414aa17c906f2930d2ba5b16ad0b5f5b4b618020a9d066987ffc2f267e8d0bbf823fc196e080f05178217c2fbe0979212696334b99a7acd3fe6960b410660b130ba982d4c117a1fdd3a1485df414aa0af326168390419e240b0a616c2cec1976173b055d8299c10ce32d2ac16c2a74de6a76cd0ba982d4c117a47cd0fee5ff3618020d97042b834ec3d76093b0bfd8d2028f9b0a9d0fff904542ea61f630bbe82c7cbb9a0d3b0f7d9e732bb9b0c01049d85e9c18ce0e4104a6833c4165979cd860083a2419120889061885f2419e20e41049d834ec184e5ac5052a5db36153a1f1323429b3343fb97acd85f387f9c102e0d3b045d87aec3df60c070b5d95022b99b1fff2aa65b3362ec665a505a95d33619a60dfb2004822ec11e63060ac66c30041d121fff0414828a419121efb04fd837ec2ff60d3b0b9d822ec3d76093b05a385e9c18ce0be7062b8311c118e0e27042b8390414aa17c132a695536971a17beb2a6c2a7419a61fff06789e9341a661eb306d990d94faf21f530fee82c7c157a16c5059c85e34d96a0a6ebd26c2a7419a608f30579900242ea6177d0b965093619620c890f7d827ec1bf617fb069d85cec11761ebb05a385e9c18ce0be7062b836ec1a0e08c705ab82dec1c4e0857052a82594a71a3cb30744828a42da14b8d8fff9ce36115a16bea9c6c3a24153a0cd30fff82634c9f20b1f337c834cca31a1fdd0bb19e0d43ea60a29055e8b48aa31b0cd3208a87acc79657e8d86008334c866a098d224685e0419620c890f7d827ec1bf60d3b0b9d822ec18f60c57068382dec1c4e0a55291a834ccc91b16ed1e595123619a663a53886820ccad4a0d133a149e5a414aa0ab106f282bcc19121efb04fd837ec2ff60d3b0b9d822ec3d760b8705a38315c150e0c4704638245c192e1ee72b048215c15b27d790576950e44dc26be8b886dbcd4166616ed04bc9e832fc1b0d85109d85f6adc1b0a9d044494394c3621efab306c247c115a0e1ebd06da19419a60bbd287297b54ad520db1208a85a8c2d661f633c065303616ca0e84ba06c36fc115a087eb206c267c115a0b9ebc06c200418020a8926fa933d413a20bd107248303c121e177706fb85b14d66a08ad0678940641c820e230f9d8256c11760b0b3e0c87eacd6e209190ffc537d610020c0107448355416aa0c1f0b629ecd419e20e41049d834ec12f61efb06438211c15ce0c89064c85c74186217c904f682ce411a20baf0f8882064114a088d04028cb1c10354cf5840083004151208d335ba82b8413c20949055b826dc2e6e08ad0f9b833c43daa5ba107209f7643fa61f3b0bc19d3c411767c18b5bac30041d1208d32b3a833c4118a0e41049d834ec3df60c8704238309c19120c99052a85f2412ca0b3937da85c8c11460d6f07428290c5dca0a6abb3acbb8412455675860083a24c0ea0e413a9a85f241a220c890f7d827ec1bf60d3b0b9d822ec170e0b470fb38315c150e08c7064b8389c3dce0cd9070e9afa2c0eb093b3e1482ceaff6b1fbf045687afadf6b0c0107448234c19e208c50720824ec1a76097b0f7d8321c108e0ae70644832642e3a17c904f682ce411a21f1138da97ad43e06088316c08c592e36b0a890469828941a4a6495040f57ad6b96a1fa12d5a87ebc2e6a50190f6a9078418e95ab585218248c1cb60d5b048587c2c3d36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67ad04cf9b38c9dc608890f7d834ecfdc71ffb0b839638c11914ee3860083a243ee20cf1046487fec180e0d3b045d87bec3e760c890720830c42d626e98b671d29741a6a26d70f6a8294c2fc6565115085638e18020a9d0fb883074111266290f7d834ec3e4e17a7063385a5c129a092d0b7e9ad8c114209b4b5b1c7ea440427fa2b9b1c200415120e8104c083924181e090f06fb85ab41b8a097928985158e19820b80bcb1c31345cc208bb0f9d85bec1bf61727065385a9c1912466304445398e1c463809376c5598e3fc6085904be5198eb4c622e117635698ec4c60c01054e839041542785cb131c30042f020dc110c3835d41b6a1f7105789dbc445ce3906bc31c334c3dda3526b431db4a41d114863874485dc415ca2170b031c8f1c18554063a5788334aff4716e506c957e8e13ca43a1052a85c74e5e20cd2b3d1c3a2411a60b4906649d77413e60df305f982854162a0895064a82a541b1a663d3f9185c3c11be0bff04ff832bc2f6e1f3f0fe982f6c3fb6090b0f85820ac2e160d9b2ba893174803a759d385182954b07a089f0558832243df609fb069d85cec168e08c716fd85d6416b21fe917f582c148dda1feeb851c3a243f920e290614972f2fe47563d359e92ef498464623359196c8c964609b73f6156c8e13ae7ec2b591c24dcfd854b23840082a2411a61fff3f6182b842dc209e104a4821243fa60bdb0bed87f6c12160b0b0f8582fac1836169b06cd9d88c151a0c8d069a87fb2ec4708c30fe18f48416b94623840083a041302090f17c085ddc17b61fdb048587c2c2f560d9b23e15308e15620c890f7d827ec1bf675c3069d85cec11760c7b05c382d1c18ae0a8704638245c192e0b7b071387b9cf10547c3874482a746dce25170b51834f416ba0bbd0fee9d70c19120cb10fe498e92eb871efb04fd837ec2ff60d3b0b9d822ec3d760c5705ab87b9c10ae7d02bf61c234c95fa5903064487bec13f60dfb0bfd834ec2e7608bb0f5d831ec170e0b47062b8341c150e0c4704638245c192e0b5705bd8389c3dce08573e8185a8cf1064143072e825742e461f23045182f4c3e3e087f20fe836fce81a1f3122a18242c2f560bf90ff4820641ade0865052a947641a22173919905150e10020a8907058332c17020d49045a839c4dca94143aac182a2411a663832e4197e0c4486092506928327c133e0b9f320687cc4e886090b070587a6c5bf6583d14d0881aae88717ab057582fe474d61fe9040c839643f4209af1ead821941a2254990fb757e0e10020bdb0fed8242c3e16082b057585c2c1b36583d04aa83554f66a0874b1c1c200411a60ae904f48333c119e493d05fc5560e100208d338c182ba4199e08cf249e82012e3075c8304008234ced06095506aa8327cf66a6560bb41c2a2411a67a8304929ec0af50708d30fe982f6c3fb6090b0f85820ac2e160d9b2c1e5720e11a6081f060f8247c1c3e660d14f787f4af1070c01066985f0c2f4a1f63047182954ac120d33057683474cb72523504a182b642f026be8bd81c5fe42f561fab048582c2c1c161e9b0615960f2fa070a9d06699045416a61fdd3f1e89084e99a3a9706995640e15120e89054e8234c18620cb10558820a43f9217c931d287f74177a41fd3ffe82494199e0c9f040f8267c173e640d360185a8ca38a4114b601c5fe42f561fab04358242c16161f0b070587a6c2dd6095b0ff582d74cdc2326abffec234c19a641fd0fe982f6c3fb6090b0f85820ac2f56170b06cd9d7f493fa16a31f909045411765609041995aa2ebfb08cf060f8247c1c3e660d05ae82f54db0149fd84008201415d2653d2c1e507f611a60b230f918228c3e3e0dbf3a0685fe418d60e8b058d87b5411994afd874482a7411a60cd3200e9d674d4fa0c31065882ac410521fc90be498e94ff9a1fdd0f89904542ea679690b5185acc2efa08332ee69b8341a760db104bd8321c108e0ae70468832642e3a1f11059c827b4cafa5e7d26bec5c8c114666950f8f595f6151208d3049283494103e09af0bfc8290c1032086b167283762bcfb0a89046987f4c2fb60c3b058583a2c1b961ecb34305a9f619a60c890f7d827ec1bf617fb069d85cec11761ebb049d831ec18ce0d0705ab82dec3dce08571993829549f7a16ed06999e93419e25234a7dec300419a6171d2b0482bccf06a648d3bd89b832977b0a8904698317414ba17030f818220c2fa60ab706078288c1cb6095b0bad8242c16160e8b07058332c10360d8b0fd585fac10960d493d9e87efc803a473d355e87b543d7d6abd8ffa82fd41bc20b6d2e5e82ac4b17a171eae5ec322413f60dfb0b9d822ec1a0e1ee71993824a2b17b0801074482a7418620cb10fe498e94ff9a1fdd208a85a8c100a0cc1040c830428e7b27c113955ecf617da0d350f865acf61d120cd305f385f9cf59a0d3b0b9d87bec184e0ae7047391bc41911653d8400825541aaa0c9f3d9a9ab92927b28670fe95c4f6181e1777128b8a19c5f017e3d87448334c1c520a65177a85c72ac7b5569219a598f63ffe177f047f832dc101e0a2f042f85f7c15fe224305ed87f6c12161f0b041585c2c1b367fdd058f960f61002231716fd82d7416b217590bcc8b45affbb0ab10bd2832243df609fb06fd85fec1a76173b045d87aec168e17a7063382f9c18ae08c707138215cc9f20a54baeec3a2419a67c5d0f9287f241c5217a504328299418520c890f7d827ec1bf617fb069d85cec11761ebb062b8325c16f60ba70f738215c1a661fb305da9b372f9bb089b3bd08326ad9bb44dd199385f0c2da208f50526513763ffe575d0bbf823fc10be17bf0537839e42f1a1fff39c6834d43ffe7e210b5f55d7619a655690b8e826343ee6425d262e825e4e2ba080104aa83574193e083f049f87cfc3dbe0baf060f8891cdb021ec506218d9bae2bb415d04cf8d2bc135d415dbb2e8acbcf4620c0f2d2e85c3aecbb0bff06df835bc3e3e1ec51d57569762eee1ec52898529762f9e0b9f043f85fdcf461425dbe9082a72f8bb733536969c17498bb) (ReplayFast.packedGroup 6 0xa190fc185cf2ce5727013a9587e0c75f55b2b85f98890c2e1e0bdb04128242c1c367d2b8ba68233416da16a31f505d4ae3dce28a1044e82db413da174d070d8246c12160b0b0b8d8256c139a1fb504915b8ae53c22e64a715c2ad4e0e21ee336d8598ae10020a8935c582a54182a0d150734831a4ef165bcb04e8837442fa20d6124155d0ae2ef23afb05bb828642d3258b31cf08f39a90572afb050482e641a960b4b0fa58242c16160c8b0f4d8246c1c560b5d205985d62b797080105449152c15c21ee104a48280414e20d61366597b2c14120d4b0fa58242c19160a6b05ed838acc696175905cc82d741c7a7ccaaf65c234c2e62205b05cc82d748c96090b04d5829ac17b608f907428284c3fa60b833e65c2f54171a3108b665c234c3d36099b06cd82e6c12160b0b0f858322c1a961fcb041587cac1cb60e6b0fed82eac141217590b98823e41d0a0a130fe994d2c2e320b8d1dc054d2e188617d8b1a5cbe6c71ae0e1321d982d743f5609190585830ac79cd454b85448234cd49609250538835841002744b127d82e641b320b5d3fc582e041c16090b2325c20ac1cb643f30bac5a92edf1608010544829c41a922c5b06658242c1a96082b38255d12e10021e9b0bcd8242c1d160d4b041582a2ce0970a0905ac82cc480970d9905c05fe2e166274b11b325be2e17420c6117e05de2e11a617d3055b8303c62ca31731c285ae2e11a65ab32a4585f4c156e1e9d0b69829c41ac2080107048b16c1a960b4b0ba587d2c12160b0b0f858322c13560a6b050d8246c11b60d5b0715827ac62ca0b590bac82fcc142a0d99387982e0411f20963059885b041d0a08cd2448829d2a9175f0b20459422cce6655f305d08318484e65f32a845c38dc15ee480aa045c338415ae480aaf85c20041512680b05d08318414e2690b0b7087b8412922efb0bbc87f5c2d320d65045c85aac3d560b0b0f85836ac12d63fa72c598206411f1690b85448234cbe660e0b068585c2c11160a8b048582c2c3e160c8b07458352c2ed61f9b072d839ac3e361fdb05d585e6c181209310b989102c124a58b30bbc87dba881708f91121916cc5f81680b9ecd957ca901756f304d09bbcc14e20e0906a585d2c3e96090b0f858322c3d360bdb06ad838ac44860b590bac82e6416ba43f3871e82e3412455df38600892ec2ec208e10720557ce10020a7107048352c3e96090b06458382c3d360e2b05ac8366417323beab779c200415126af3046955bce10020a89046983584dee66af3871282494186e0a7107048352c3e96090b06458382c14d61e9b071583a14ee620e1306cc8efaa91e7307d19f55c3ce10021731048488f9c1a960e1910085bdce10020a7107048352c2e961f4b04658242c3e160c8b07458382c3d360bdb06ad838ac1bb60b590bac836641732169905ae8d99412320e3d050c82e042fae0dd7069b85adc1b6e08370feb82e9444863c47049185edc131a1fc515d3889fc640e23d6a139c29c41c160d0b0b858222c12160b0b0f858322c1a96176b0fcd8396c1cd61f1b0fed82eac18122243049885cc45f8208f922d959ece153a63b3227887d4c16ea17750b7e826f43fb963b3960d82a72876708d307098284c16ba1fd3048c8298c154a0804a2d9c234c44f60b6505cc839641d0a0e9505ae8284c3fa608b306598ee041846173d0586834341a9a09ccad59c2004151209d10be88303c60ae0d4b05a587d2c12160b0b064587a6c12360e2b06b0922cab1670d650b4c9dcc2916723e705ac82e6416ba40b3869e82cf411995f33840082e8418c20b80bb99d211410867090b399c20042f36291b074582e8418c2249ab999c7f742ec60d32b199c300c3e7d4333866993fa43dda08330f59970caea670e892f508b98411761f3b047d837ec132e0c89044492f4c18020e89066992da498661f71166385dc4135209b1044e87b042dce173b05e39b0cc106609b32e19d045417256c33a1508399298670e890669823243ff60807069d85cec15ce08e7044e828b43ee60e1ca019de58cfba6098d1730822ec3e760dfb064482224a7a60e8913cf92f4e14aa384712b354f4e1d121ea921e9d044c11917dd3860083a24b0a6170f046f82ffc13fe0caf0bdb87cfc88a6401d05df9d14c11921ffb04038301c1a76173b045d825ec3df6084706e38309c1ace0ae70fe387cec191208890618836c415e20cf10720825042d621ec1044f87d14faa6099504bc8334ce6a6173906f2834cc166608010468826e4908a368705c085dbc114a0d9914975cd4e19a617e52e89820ccf0c57d53852a87c94f8a66c5304008334c2ede0e65059982ecc2e3a09ed052182344908a1f1105c085cd4cca6501904118d6041d19665384f982854152a22432f3e82f6c3eda081104858272c17917c53873c85dbcd8a70c652e899e18ae8a71f7104449624c3df54453a62e825e4f461585385f99d64ad0a72ae106ad5214e12460e23042194062c0a708010469825541aaa0c9f041f821d483c20aeb0f75827ac12161f0b064582f6c1ab609db1b9350e4e2f960ceb1c0b5764e10720a54b6c9d80643f4a4c68bac9c200411a673633e498397412ba0b230b9187c8c136e0dbf3bd687e4c15b616db04ed8242c16160c8b07058246c13d61ed50466821d412ea0c2105a082e02f927080106e29e24c15d216e90667824bc9f5a29a6bc49c25e4d1255893869d9d78ad127080104699578cca264c5d3d18825541aaa083f056f87b7c10ea28c70575827ac1246090b064582f6c13b60e53052985ccc6b4d5d1384268b984bac23215117090422ca27401d3f098b98471ce08bb06fd83224111276f12089cf2fc3ff57e138400830041d1275e3069d87bec1ace0ae706448222418621f71067882324180e08bb0f9d83904128216b13409825542eaa0adf060f85ab484b1681384008234cf46261ad0b5685cdc1c3e084d3c3182cccdf42501924228388c17020e5b0b9a8242c3d360a5b05ed9598c3fa60b5d05f185e8c10a575e3bf7183a22abc70e89061b8327c14be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c00a0c3dbbec13ca2766af43c5d1c198e0af90b825da1ebe66568785ac986848d0f080105ac8d99480956a878fd298a1a950f0ccb35fd8242cb4756287854e8334cf59a401d2a94834cc11121f630f7d827ec2ff60d3b0b9d87aec168e08c7042b82be43ea641151da385c129e0f080105448355416aa16f705618388c1cb6090b06658206c1a9217ed0f865f41e118a3ce70469820ac1456090b0f85829ac1ab6326705425a41e14162c01044f8315c1cae0957069d822ec3d761efb0f9d8381cd80e0c88a303c8d9cd0c57a07872d8356c12161f0b070587a6c14562dfb05ae9701e17320b58b603dab241d114c0784258eaec1d161f430bad8388af00f0ae5243182954111228e107135401e15d216e904ac5001e10020d5505aa87b7c15860ded21b855fee3ffe0c75073a87b541b595bfb871083642d7f70ccb0b658242c3e160e5b06cd99682fbf70c933cd8577ee10020a89046983a0413020dd105e8947ec14e6087306399398ce9e151fb9be38396c12160a6b0bb283a12ddf70e8906698301c3dce0e5704648bf942e395afb8b4e820f412f26c7b0b8782fcc153a0cd330bd975ec3dc608130bfb90074f59a1fdd1ec08396c12160a6b05ed8be0416660d33040e95dec16ee16991ae055dee13860de5167385bcc1a7608d70f7d85cec19120889059d8201cede15d7b84699e5ec770209230fe9830f490ba0bdabcbdc396c1ab6090b0f858879c3db60852b0bdc2f8c2eca0e8505358242c1cb60adb0491830f410a5467b848c9eeec2f46519b0ffc8242c3f560bdb05858be042db6786cb63dc234c2f2678bb29dd85ddc1232519b0485829ac17b67bbb17c095eec3ff21fab05858256c1c4673bb1d9d55eee187a0a6335cd8248af7773b8105528256c478e5e3ab9dddb8ec11a553bbb25d93aecd66a0a9d200e9eb34aa5270a30fee99e8c15626be50549836541912081d0f7d85fec1a761ebb0fab8215c63154ebb854e8334c11121efb0bfd834ec3d7617a7063382f9c18ae08570fee904543ec60d3304a68344caa761752b25dc2a74fe760cd2bc5dc27cc142a22430bed82c2c1cd60cdb209d83a12fe772101045d8301c1cae793b044487bec2ff60d3b0f5d85e9c18ce0be7042b825343fba4115044987d8c2ea60d332a9ddacd42efa081d04965e4ee1d121771047882324cf4617a506ca8e6aa8277091305669acd2bc774a3b06fc5b8ee3fca17650fe98ee0410c6095b11e385fe2b4770e5b1ec05a8ee12f26c3aa51dc34f42ff1723b84698294c1ca60c3d10f3821cc10456c3bba1d930ee71d64bdaba1dc2fc4e0766bdb396d82314e5627c1b346d85c3ae0771ef305058b004d8e2170f200e85a741b8a17f724e8961c452ce0a5318cb82b6ad7b7169d24ed52f6e10ee43db2eed82254cbd543db840487c5414115ddb86a585d2c3e96090b0f858322c3d360d5b04f5932e2d3b767a32e895276ea3b6098d30ed5476ee5b641dab0edc2314943541dba76d9eb6c2e1e0dc5309853b6e10ee09c51c758282474223d80bd6dc2fc495b608c5346d52b6e134252dab96dc2254993552db846290b6ac5b709d51c8450b6e7b02095b06ad82c2c3e16091b051585d64167a0d3d0466837dad1b77e9b3958820f41bee755b1ec08396c12b6090b058582f6c123608350ba68233416da176d0b518be04a0323f21045d87b9c2e3a09ed0bb296ca2eab708d305ea9056c1c4609231dc0821cc187a1fd3046692b9417b5415b84698334c3ffe17c3072d8256c1ab60b5b048582c2c3e160c8b05ed82dac12361eeb0be5833ac2e9a08cd04ba82db42d460a630f99825847e42177717c0835a411761fb30539823d41a2e0e570bab834cc1d2a1fa512d5836942db20b42b5cdc256c1ab60b0b0f858362c3f5617eb054d828ac3ff20df90bac830f4127a086304529438412c20c1106065466e2f560e5b133587fe2fd370bbd0b4e9726c12160a6b0b8d977acf36243f12004822ec11120c8906039dbc42fee0ab527985726e1cb67eb107115326e13e60bf3050a82c544486170f05ed85f6c3fb6083b048582c2c3e160c8b0f958386c1cb60e6b066d8366c2e56731b05ae8321414fa0e84b98dc5a74107a0df7041a85e0c2e9a08cd051182db42d460d3d053187b0c7e42177705bb8c8bc11760d7707428389c19ce1ee705d282de41226171d052a9c1a4159a4062b50dc7b8c1d094a1bba0d837dae437091919735486e5f02087304b983a12f8370b990ff1942c443c20a52ba0ddcbac11d275eb26f582fcc4486170f0bed87f6c104a0b0b0f85839ac3e360d9b05ae82ef48fd64e2b0bfb51fae1d120cd32ef59e6c411760c070f738395c514231e7044e577ae3dc64870b6f5c7b5412e94deb85c692ac2ebd708771c759e7aacbd70a9532758890af3d70a0906a582d2c2e961f4b048582c2c3e160c8b0f4d82f6c12360d5b071582d7444860b59043e8308c57ce0e22b975c20f4c2d617f704748e39c106a78eb054a8890cb65664eb85ed8c3c460ad78ebbe3585c3c92d609a12db58358471d6082534559f4ac1176091b138082c2c2ef2095b1ba882ddab6d70a9d3f55915ac10ee756b0fca993c411761fe70fee98ecc6b35756ba9d5822ece8562700a2b5c2a74104a50713d66939b292d76c6b0504919ac10ed616bafd5961ac106a6c6b0504821dcb6567c6b0b87919ae104a7d2b048d82c2c1856095b0bac838f42f1a0922be35c2e8cdc560e52b635c2d2c3e960b0b06458246c1c5628f10466561ae10d21f69043b8c15c47ce0b4b059e834f4a2295fab84d0823a4b95676ab0b879faac106a43ab041296cacfb5673ab845d94eae3fce179733d950eaecc560876bed5c7b9c5142089d05b6827b42e9a0e1b048d8242c1616171b04ad85e0c139a0c2306868248afd5716a714bd822ec3f2a2700bb55c2fcc788e0813056d85b6c12160b0b0b8d8246c1b9a0bcd1732824346de15cab86b08e3ac17aa5b2b3395822ecd156170f37158f11ad157179304129f4ac7e420d1b0b518322c18b6772b1d7d99882ee57) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8904698290c10860baf0fe985f6c1616178b06c8834a411921ffb069d825ec3ef61efb04688222419127b350708954a41361473784d08b1ec3dd61f0b06ad8248c108677d6b19bc27cc44860bdb0bed8242c16160aeb05f585e2c1836169b163d82684140667a30fff908dc13da4e372f1bc7fb4159a7b34a71bc2a241d120d29065482324191a1ffb0fe1834ec17ea0ae705b685c72846f0e890f86822343d861fc30f88836443fea0d2906f082324630208d0a41bd00dcc06d703785e28200cc0a5603785019c75a806f1ead056f5ff5e10865fd786b08280c42122c7abbebc234c14062c7b05758aa5c83c15bd7842185db417e94bd7a9c38b982e7af08010544829441ca20be10bf08e5eadbaf5f3305ac9175c2eb155d7870c9012acbaf0c4d39535175e10020e0904848348415820b80b8ebc2004f5ae0895064a8890c17b6090b041582bac8dae33af2c2b51b5ea00e0800bd6bc2004b9ae5857057485ba412f208c504699795c12b15cd784008234c12aa0d55043a825e415d61eeb20f08242c3e160bdb06ad96444124540d78fff8203c145e17df16fd825e4decd575784009355c12aa0d55064f825d415d6090b05ed8890c12f208d31d329644483c14d5784009195c15d216e906679855c192a224305ed8242c10560d58b0abc234c12f20d592f2bc20ac1456090b0f8582f6c1ab675a6a32bc7ffcb0ae080f042f9315c13aa097505758242c17b6224304bc98b6a98af645704bc9759ca1cd645784f9837cc192a4716ac2bc25e410020a89274b87b4413a20dd105e885f441c9216d7073b833dc3dee1ff705078343c1b121f89261d82fc43ed2499704d09165c3de60bf3044a85c3c104a71e6a2cbd8b6cbace0e75059a9cac2932f56170ba2820942f8a170f0bbb82fcce4365d30a74bc2a2411a67717197b9a25c2f0609d5043a8b7ec12c20e6139b38382c144a0d2504858262c3e560beb072d8288c6e76170d2b735a25e9e2e2dfb054583a2c2f360b5d059a821d43daa099ea78bdbd9c5bf57717af0b82254b22e4d16a38bc200411a61fd337b382f6c3fb6090b0f8582bac1b3609753cf3839d29a2f654705ae9e7841bd60e8b04959701ab22f09d504ba82bac1bd6090b07458382c12564686af0bd439c15d62ad70f755d85e15d66deaab0bda8ec14da17ad06fb85c3c2fee1ed505f99605c10ea1f353ae885e0cecea2e64a60bc34ec11760abb049d837ec2ef621c6ac0bd759c2e2a7166a40bc7b5412ea0aeb04f58242c19160e0b066587d2ce7cd77e787448334c164a1725052a5ef9e148e7d870432834441a7173e7a6f383822a7cf0cd320c385c7410660de5262387bb29bcf08010544824241262236b1b185e79e1baa0b5d065a82e0293cf092105c05c79e10020a8904e88374417a217d106c487e24d5ce0876ab73c2a242f063a811e908272418216ae7b67385c3c14da6bdb396d9bc9cef22084320635b39e17e65ca72c539e1c2a9cf44e716fd9639a89cf484505c19c242b1cf080104ba9df841ce970e7ae539dd9aa1cf080104ba839d413aa0dd529335bd9ee122084333b35dd9eb14e654705ae59d9e11a6170b1add924443e161f4338e85cd9e12ea087516fd8d6ec3f7a4910aeb3c234c15d61eeb20f08242c3e161e9b05ed8356c124617833bd35c59e15d61eeb04f58242c3e160c8b0f4d82f6c1ab609db05299c99c11a617bd04f18d36410457267b91d82d72a4cf173521335899ecf464032a133c2cd47d017c67840082a2419020a81057085b8413c2094904bc9ee9ab0cf67a32c295a19e103a0de5058985bcaa0cf0a6b07358242c16160e5b04cd85f6cf34177a785ae87d0c69b167a784219301c3fa57ba7a2d393a9c448617db0fed82c2c3e160c1b06cd82d7411860b3506465d69e1246591107115969ecf467962a2d3c5e0cd34d79a7848582f6c448569a7a0d38890c17b6090b05f58f482834f092304ad82c2c2fd63d20a753dea9c10860923072d93ac4f08d7aa7a80c9e11ccdc96aa7845d87cecd84d72a7aef98a5ece7562700a153c20acef420a2aae53d929c1246310906ad82cf4761164a7851e838f44f620974ac53dc29c3f7a087d12d05c29e1c4641e106ad839d43e160e7d19705bc9e12463a65072d8356c12161f0b0f4d828ac16ba0e7d05ac5cc9e12460e233fa38310c1ce63746ae93c2a2411a6562704a4826dc924e092307119fd1c188675e0a493c396c1ab6090b0f858206c3d360a2b05ae82d6410fa7446ab13c234ccd8e6ec7059185c8c3e4608a305e99a71c8b8e0b590bac83064e84d6c27860082d84b38d7427840082a2414860923072d8256c1ab6090b058587c2c1c160ccb069585c6c149608ab0ba587bac19361edb17f082e04a8da08d9069085c843f9a0e752bfd8e1443fe21ead045882b242d4a17d8a2e3c28ac3e163f8cace3c7d841c8169c7840c822942eb2606305fc5871e10020b590bac8366466d56ec79a6693b1e1cb6474719f055b1e3d5a099eb363c2004151208d306e882f441c92090f346387a6c13360d9b048582c2c3e160e5b073587f6c12460e2306219486ad18f0b5d3fa38356c3e160a2b2e035031ebbf62f80bfa3c234c12460e230621821f43e862572b3a3c7ab41b7d474784008396c1ab6090b0f858382c14560b590bac85e6466d55d478fc18286472c14d4784918388c3f063cc0b2a3c20043d36179b048583a2c10560aeb05459851e16b20e7539048b86abc8f3cc105ae8388c13326852ab23c5d4cf48e1f52a323c290c17e97a47854e8334c16261f1339995c91e3daa0bf4a923c396c1ab6090b0f8587a6c1456583ca623c219414a97447840082a242dc209e105465e11e1cb6095b048582c2c10361e9b0bf583234166a0b5d0bc18f4829f0f1ead06fb5de1e1a620b80abc3c2334121225a7048d5ee1e1586484507118356cc70e7a06a9c3c9a9c19a56387933291a1a870f0d9b3b435f61e1d120c0706a38232413ca1f910fdc5961eaa526628a2c3c365c10ae0d3b0f5d824ec3ff617fb2a045861e803a) (ReplayFast.packedGroup 6 0xa8b24888242c3e160e8b072d9bc42993f65f707115d27e2f7a0a7d34298388a893f0e270f738a284113a0e89066992f5c5cc20af315535fc7e1b365686af8fcfd94e7ad6f1f84699cf5ccf4e2baaab8fc242c1cb6450ea38fc2d642eb20d9905cc9a392963f450f37b394c7e1cb60d5b048587c2c3d360a2b2b435347e1b363feaba8fc396c1ab6090b0f8587a6c14563feab48fd751c9d8d491f846987ffc8a9e0d23059185c8c3e4608a306e982f4c136e0bb7048782c3c115e175f059f835fc3dfe08ff04749ffbc18f21f791c4d835bcd03e0b8d0f618290cfa9e0a22b40fcb7ec1c16090b072d82e343d86526ebff7c2314dfdd5fef856c838e2dfdf09792cf787bcc10aa2c01050582ffc1ca60adb04ed8242c19160e0b0b8d827ac9bde56ef06df537be1342333104a799bbc10fe17ad200e567bea5de0bff05f98394c15b609db04858322c1c160e2b04f58b7ec95dd56ef8bc69b7aacddf080105c6834d410ea435105e652bbe10020b8d2d1754bbe1d1267cf251790ebcfb5e6faf04a79b09c3ec2093b059d87cec2d760d3b0b9d822ec3d761efb04838321c108e0c2705738365c1aae1f0704a385c5c180e1787072b8205c171a516f06d883424bcaa087f0fb88801c11920b5106a88cc9cc75e092905f785bb4af61516f87449363cc4de0a550fe48b98411920d510fd490e84143a7d4f05f789d9c94df1ec306b7949be14860a22b137c3a24153a0cd304ca98ebc17de09e506f2823241a660829055885f24f06a1f1f064c87f74d38e411524a2835badf5f0b8d2f178e144d25e0dbf35878d96af75f0a9d06499f7ec2ea6177d04a682cb2c75f0d652c1750ebea35e7daf841287f14129e1f1f05c6978bc70a2692f0bd888904194a0e312f7b85fe2a35f0e89311782fbc2f1a452f04a799e8cb95e096504f2823243ff60d3b0f7d822241b620e8505358242cec2e0dbeae57c3a24815e08bb06038221c2f0e0d470f8b823243f2243a10fd4836c43ee2782ea057c334c3e760dfb0fd38399c2f2e0c890444836c4bcaa087f2a9490074ede2094d0f8f87feccb1e69c7069d834cc1ade0c270632829528a5f5e2f1c289205c1b7d692f84008382458b61f4b0645838ac13d65a2eaf17c2004199616cb048587c2c10560aeb0b85968bee412690f05c0528be14da0bad2e178253ac45f4c2f04a79693cc85d5c2f843f97c3c1b7d4c2fadc782634fa9e642f9ba882854b05d782faf2a821fab05f169912ed5a0be174a6d93052a936a4bf5216e505f295e3cd50e1efb2199834ec2d2d67cf84d0835845bf6094f07058342c2e160825053699e8c12160b0b0f8596e3cd3b61f2b0bd58396c2d560e6b059582634ad9e0bef0f618dd4414460a15052187d642d320cb8ab67c3a242e7208d935a7835bcc99e08bb060385e1c1a8e0e270bb387b9c3e2e08c904f290e84a7cd64cf86fd8322411120c3106d883a1412ca1fe50bfc87c7c174a4606afa7c3a2416f60c0707139f61c11921f9104f29764c11a16b4f85218248c142a0b1506ec8396473b57d4f84008396c1ab6090b0f858382c3dd670d0a2a7c234ca09e17030f8182adc181e09793b278b7ec1c16090b072d82e341445764f84629893aac9f08010be285c7cf49f4f8f0bac5693e1cb60d5b048587c2c1c16750eb127c2004171a0a23072d8356c12161f0b0705828ac3dd66146bc27d213c5fc20815104d5213e1832256124875413e3ffe688f065b8203c10be09793dc753e3eabae0b58bbc7c2314eb1d578f874482224cf46790ebdc7c2314ab1d5b8f8744829b4cf465d61190a8e204ea6608bb0f5487cec87a54d8f841287c22eb1f097933475563ee31e668eb2c7c2a74103a0b13071685d4c2efa79b0b8c7c2e34a31f771116fd9539c1516491107458230c49d5768fb61395022ad1f41a10bff59a3e911e224305ed87f6c12161f0b057585c2c1b360b8d073a9639cf0216c8fbbf39923c184e290136135923eefce0c2707139305c124d688fac0790c3a911f0b8d38735c23e10020c19050c8fa02811f08ab111385d62be1f080130879ac3c17020c71045a82f342e367d0f0f8d5ac3e166217d5046695e1c43e20e1aa187c5e34b0ad7d0f848582c2c1a960acb3bfb5d43e1996174b051593fda8a1f0d8d24295e43e3d5208c8ac87c340c12a5690f85c6995c2921f08010bec833041bb1610f87059783c2e157e0f85d2828e2bc1f090b0f858352c2d9677f6ab07c200415120a95112182f6c3fb60c3b048587c2c1d160d4b0b8587b2c1212440f07045d03e1d120cd305d68e79a881f0b3104988d8c2b01f0b8d3e335a03e1c160a8b048583a2c1056179b0bac82d64dfef091930d053fde70a26dd6bbfbce14491e557f7b7d0937dacfef0e0b05458242c1d16082b072d85e6c7b761758b1fbcdbac51d67df796218890cba8e5e46a6fbc394c13460ba337f4597de3d360bdb2cd05e7de19820e2105c05a7de2e063cbaa4fbc234c5d0a0e23049187d0c5bd57ef7b77b82002bdef46f704845bbde12aa0d5505aa95bde1a021f013d7b51bde478e0b4abd7bc2a24e6ee70f7112182f6c2fb60c3b048582c2c1d160beb060d87b2c3ef2309b05d78290c8c8e1ff504e496ddae1ef0a890fbc8c26c175e0a4305018248cfbb20e5b04088242c1996081b2dbbc35243d86099106465cdde18a2483731bbc2e3cf2ee1f3f319982fcc1b8a6577239b915dacaef1f2d3029515decb4e5866bcbbc29b4c06e0a03319b91cdccf465c770469969dc90ee7c7705f585fac12160b0b05ed8256c8a415a7784698206c1836090b05858396c2fb675a6be3bd21dcfb6d5c77874482b9c3dce0d3b045d87fec1bf608c9044487dc4f669487785448234c800e0ac3278382b341c461f0d0646826241cb60c7306b98242c17160e4b0535823141b220d710b4c83612fb6f0a89046987ffced6e09ed0b8e82db417ea46470bfa8210c3fa60bdb0bed8242c1616098b0b4d8304413125e36bb5bc234c3e1a088d0f6187c44f96e0923072d8242c17b60adf2deb87f4af96f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ef05c099e8cd87e0e190b8f695061002a94104aa8355416aa0c9f0b4fba506127e56f6d4a0c3004d84e08890644836c419e20c3104a683904cb1e09410b5887b04118a8e41061285d7d9c8370df77c063906923e48ff3b78ad10413e60df3050a82c543ff60a07069d82aec12f60847061387e1d1882c2410fbc831946d0e0a55375c8234384830a890469bb104124a09af1a6d893ebd88308d32acf87f4b98831f79059c6310611a60b2326be6d10619a6401d069965106f70e1fd2f220c2a743ec61fa539af61106153a1f130bbe838b3b0830af13dd76610611860b99165d6a106d84e5b8ee420c200d62018841840085c842f320c75059e82d73c0830bf30601aee038083401d3d669161cac8dbf818501bae03bf036f6716fdbbe074902603ed7c0d1385af01cf81af1d8398cf605f7818fbc929bc7135d781b4fb8234b2f0363af1c4d79e0611a608a30f8f9a71c1addfb818501a4e0377036f6706e2940fb37036aa7072b7ae06156e09b73e3372e061002095506aa8327c107e77d6c9c0c3144923ea88104d0823159b0208df21c982fcc19160b9b25bf73606153a0cd348c08377415060e8304c18283c1c9e0dff361382fcdb3031f3b045d85e34e1be908104b787de4f7ce403f06f76460610020a897240827441ba20bd1073b85c3c10ee0bf306569b09c2fee093b0f9d8e39c1a7608bb04c687d4416a20d51042385e1c8a1e0e5b06ad8242c3e161e9b05ed828ac16b217590ff49d97d190217392f2382b641432467b06bb9f83c2eed8c8185bb95ec4166640c730bd8be03c903c4815240d567c4485c48185c692c7b0903680f238f9491c1056090b05c69327b5103e081073b85b3c155e0bf36840c3714907d9081a5cfa5003c103d7016f808283c1cbe0dff05f9920fbbe03c80105f985c3c11be0b8d254f8890c5bf6559eeb80c20042e8a0895070a83714e0c2170f06ff8237cc4ce17790fbc82e34953e77113e6e87fbc2ede28eb341f8b7ec3d860e5b04ad8242c1616081b052d82f6c11b60a3b0521ba404aff60c7504568375413aa0b8105ae87a641d227c60f480c2cd42e6a708f1da487f844609b10184d69153ba2030c070f738395ce81da101854e8334c1a460ca30551836dc1a1e1f2f05af834fc2dfe1f5d056e82ed564029a010bff82fcc1006fa01856282e3412f2703ecd00c5f0c14162701045d8285c2f2e590ed900c31e418aa1f950bbc87de42fde0b6f0501ab0041a9e09c505c698fdb5803e4012b4782fcc1b8a0b8d1b10a50065bf6643ef200c3a242f2e08572f50822ec3d761ee70bfd96483d003c801248f6a0063ffe16bee400c2004151248ff04e88374417a20e4906078243c1c020d893cff82e349fff71ff1c7597bfccfff506731ff820942e1e52b105ae82e643fc650b0b1ffd97fca5be0bbd359a977acf362400921f895422cbff170f0b56837daf3ff0a0b309f85c3c135a0876b8ffd419c9f0e08772f7f9ebfcb5fd5effad7d820942f8a170f233d85ddacdff0d4b3bd085d2af5ff749f243856bfe11a60b5d2faf87a6c1b361759048587c2c3f9617ab072d87f6c124640c70b99832cc188625170b8c523fe151208d32def935fc144a0e25052f8357c2f120c4906289f5fc12161e9b29bf8322c96ff0b5b05c68b35aa6ff1fff0be5833ac69c97d7f8fff82f2c2ed634e4a6bfc234ca17e0b230b918228c1ba6094f309f945fc171a667ea8bfcb7ec1c16090b072d82b6ca8da0bff33e78dd447135667f8400931fc104a17c505ff87c7c10a60adb04ed8242c19160e0b07159e93a98ff70bf3eaf99e8cd3b67bbf07058342c12160b0b0bd58396c1cd6092307118dd441486174305f7835bcbe9e08bb32675eefee81a0c010669900741b7e1ed5215f87c2c1ab6092307118dd441b060a430ba182fbc1ade5f4f361f822ec3e7608fb06fd87e9c1cce1797044483224129a76f104d89963c3ff61ec104e0834cc1a760c65042382ce2857f0801051587bac2eb20c750b9a82e0418320e1906b787c7caa52405f04445c2fefabe6266a85fc234c907e17030f818220c3d3a179d18b28293cbebe0e5b04ad8356c2eb6090b058587c2c1d160e0b05c58332c103617eb0f758326c10962dfb2b2782d642eb20b8d3e1f9f8fcc27f0a0b332f93172fc7f08010fff95b7c513662670bc99c8fc1b5a57fb0f6a85cd48ac67dd8b91fc2004f67a0d352dfd83232f87f3f6524cf570feea3e7e5eb61fc2e94cb0e7807058998a1ac87f08d3348f9751ce64e5d26b41fca3ac9a8d483f85c69c0fe953e503f96fd980fea63e450ea01fdd47c6ea17fdf87448301c2f0e0d47071385d9c3dce1f172fd182322b7bf674706b094f7a97bf09ad046f5cf7e171a46dea9efd5b1cfbbd63df85219a47c12457ddf86c68200411a646df0b818220c3d3a179d18b297d7c1cb6095b0bac82d6412160b0b070585fac1b320b8106ea99b7aadbf515f040059b7e19821ff4a36fd0a9c2eb20b593a6f99fdc85be52df85ae98b7eae3e1e9aa16fc20041c7a0b3d068c8b86cbfad74df8400821f41cfa179924889078418ea16c105c05c37e1c1649111c3d8242c10fa3c64afafc20ac1456090b0f8587a6c1ab6316505ae5ed7e3fe217f90bd8832944481735f9f9082af4bd0d635f86cc821c4a1617d5f9c4d87de46ea20d6f06ad87c2c14563042a2afc7de45136784f07375a57e10021fc52aeb85c7aa2bf2fe1066085b043fe97e5f84918ce042f0608432cce5d97e2f8a6ff70bbb5997e10aa6186a32fdbd9cb8be0a95112182f6c1876090b074587e2c3d9673d6ae2fc234cc33e3f65066587b2c950e090b07458396c18764520a42fc2e64190a0a850709835c280bf0e890f7d827ec1bf60d3b0b9d822ec3ff60b6707139a0bc11916b9fa8c79de3a973f0e0b0b8582a2ce122090b0f8583a2c1cb61fdb0bcd927daab3f0bdb0fed8242c3e16082b0b859fc7a933f080107289e7dc14a1619f84699bd9cb53e090b0fc58396ce7ae09230f6592a1c108633d0ad4fc332c17b66f1ea54fc382c2e16) (ReplayFast.packedGroup 6 0x603ed948c3634f5edd29186e28a69b25230803248f9deb4c35abc90c148fae04100617b6de48c200c923e09ad49c07b24617e20a0375c09247c135a4bdf0b87827fc17fea491b7b389645092370615eb0980fb71230801054485e4da7c209810f68827441ba20bd105248392419ee0c0f0487838041b12097905019247d8e220ae70f73834ec1176093b0bd38319c17ce0c57618871c478fc2b311062b8395c12ae0d3b045d87aec3df61f3b0703a2f8366238911045d87cec3f4e0e676188c5e5cac8efd118669837dc129a1ead32c7821dc1a66d841361382ccdc88208c527ff827cc142a0b1511219c4f42fb616a3058582d4c1cd66a1ac488c301c160e17670bab93e1c1d120a9d043b837dc109a1ed53b88b7f8594220935163d82684cf46c0413fef82324f0c6177d05bb99fc43fba1ee3041e823142d32dfc133ff728461d120cd34408824ec16760cbb069d85cec15760d9704538299c10ce564704a6a6044183a081d068e823241a66332733d19e0d416a2812104949e91c1a120b2ccc08c24b508821f7149109bbeb10230e893b479b09c3df667a3069d823242f4e0c67060e87dc4efd9dfe19d7d87d442ef20a4305bb87b0c14460e5b048582f6c448608c5640071f8617ce1fe7040b834ec11761ebb0f7d8301c2d768be186fb87ab4ed1e0876e9f0ef08411760c07058385e1c148e0d47071385d9c3dce0d170f8b8395c2eae0cd76eb08365c10ae0d3b0f5d824ec19f61f270bd38319c17ce17fb0501bae0583c20c250b4f8257c2ebe77e7063caf68383c3097965b0bbb84193e491f3b47b8b03ddc308015b70825541aaa0b556c106db86923ee6e13b47b3703cdc3c6e13b47b47038dc3fae1254f8b7ebf5c30a9d0669b7384f48e084d3b47bf3841a660b330bb187d8c3fba0bbd242282314ee22ae20fe70c334c10668ce0ee70c213419a6c8e1069982c4d19c3081d0b8e9da3c1d120a9d3c318253416922ad30696a48843d6a0cfd0f7887b942de5c8e184629c37c10020e897bb082324752e0d83456082d642eb274df67b082d746ccacac105c073d863d36609106cd7dd8619a60c1d0b8e82ecc1b66fb61361387dc41111fb61c56085d643fd288c10fbc94f9cbfddcb61860083a243fa20831057b827dc1c1e0b0f26c7831dc1ac285c0deb0c37cd3c41dd6187448334d7f02e1610fa482bdc13ee0e0f058785d2412f20a0304269bd9c5bf6896105a982c4c1a660b330462a788312c37863059987d8c3eee16c54f107858615120a9d04698334da7420c25051283894124a0c9f052f8357c12f20a0304cf9247c3d5a098f042687b551f4216a35c30a71841a667863058982075e24233270ba985c7415b208bd65108c3841b2a54390462ac30338c30e890669826cc3d661f630b8e8207c183a16c534e39ec0c119209af06189d76370c30a9d04d08b7ecf59ac041070582a2cf48e08bd048583a2d94421f9b0bcd82ef41afa0b5d6c9085e0c2e7a1f63048c8207b1f430e89066982d4d02421ee30589890841a663a97046282325b5421f6f1dd585a644fe20a850f5587c2c12d5d3a1dcd085a7c12be175f3bf3825e41406bda18fbc85de41b5e08ef37b387b0cee220a4314758b7ecfbee0895070a82714f9bae9012bfd6e68614060e8904698334c12f2e0a17c9083974164617230451836fc923e1ead04a7a6a8416a681210589890841a663a97046282324183a171d0676b6a8417de63af0fd083984567667ceed50c5de4bf459aa187448334df1420d330bb185acc13661eb30fb185c743e3e0c1d0b6282325c942e7810688824a419621f79662099e8c19326c2714808321bc94309a10fd083984567667a2fc50c2a741626081d789085d4c17de08bd65108c3841b2a08c533e798ebbc14308d30669831742e061f03044187afdaf020e5b04ad8356c12160b0b0f858382c103617eb05158b7ed7a42ab210699820742e3a0b6d39236ac8610020cd30f5987d8c2e3a171f04f685b142eb20a8d0f868386493cdbd21866982d4d02420b131210834cc752e08c530e382d641cde1699042687de4ffbe09eefc90c2004ddeebe20ec90c334c1a667863040e85bcc1b2a67a2f890c2a74162668670ba982d4c1afa08bd6510604863ea6411565106f886953e2dfb771067887d44208d2f710c2315df01ae21c56085d6416b2c6210f5691b7c1c3e22431890960f38c4308010fc783a3c3daa68e50b90831d3d443559f1121a510394430a9d0be187f74782e0d02e910d7ccd9c819221860082c4c103a0e2d069682a841369bc218f9d837ec3f4e0e670bcb825e41406eb8145e0820053042095506aa82d5413ee0c9f0b4fb6086107ee940cc10c234d5f02efc1059185c8c11460bd3058785d7c5bf60e0b04858396def0208c533e777f06142a7e0d11217bf06151208d316fd835843f420d0b05858252c1cd60cdb254f83894124a0c4904e9835c4118a485f048983a1317830c010744bd7043fa20831057b827dc1c1e0b0f26c7831dc138a0bf70f569583ce1cdcdc18f5f87ab4149df5c1f5a0be704184a169f04af85d7c1b1e85c184e2a1303f38308017da0a270412aa0d5505aa8327dd28189c1a48f82315a582d1c1b3a38253b238308010415830ac1c56090b05858322c1c160ccb053587eac3e9638513daf98d7cef0dd6c1bd27820032d830e0b068585c2c12160b0b0f858352c2f560e6b0b658b66cf6bdcac1bb88a21031583082b048582f6de181d2c1aacfa5305c58356c704c768b06d01e471f0415830ac12160b0b053587eac11b6cf81069885fc417020d99064265306e1be2243215398b7cad0d84c1b86f91b7c44860bdb0fed8242c3e16082b21c3623076182d740f860c890c854db0c185448234c144a0d2504d78290d3082ef4105ae8dcec1432408ef7a0c7a6c2f36090b0745820ac151661c6eba0dc37cab3e224321539871c8dbe0c8efda0c3174149e491f0f5687afbd683080152a08317412bed781072d8356c12161f0b04628382c1456175905ac9871c2d320d9915ad839bcd84e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa370b5bb1d45d6e1a2f1ee7887bdc3d3e0e3f75d8badc3b9e3ecf10507a59c3d9e30a9d066987ffdd76290f1054183a0c130609330fbf837fc11d2a8f104d09cf7c1c9ed98136136a3c736e20e4f0412930843ef2bb7104b7643c784e296717fb8833a41bae8bb0ffb8c7ffdd6e20a37056785a7c3d3e0c5f066f9247c11d20a0b0f96b6dc4104a6c8f0fbc836bd76e30b8d484076dc61b1e9b7186b09cf7bd6e31fff45b8832dde0e18b718474b55c41caa0d370f6785cfc117e491f050587cb4171a90810bd787de52ba208250fe285e3dd5220a1eeab8c2a7419a681710551836dc3e5e0d3f0fae82b742ffe491f050587cb5420209a105dab05c4104a6c271480aa74382e373df06a7605c7ab2208016b38825541aaa0b55068087c043e7e0a0b05c6b3ec3ace3ea51241f659c610020a890fff83a0413020a49073b833dc3dee080f06879247c11d21f2d740093e1d24e3087736138e39cd669c271840087ffc131aeb817a3883a041cee0cf7040783135cf61f471ea38833a51761d4718fffaa1c4159e169f0f4f8317c3ebe491f062687cb4ee6683b0d438e21c411d2d070c438c7ffde0e30a2f0befaaa43a0e3ea5104009c0fc1caa095506aa82d541a7e0d010f8087cfc1416cfb1bd7b82094171e0d612feb8210d9701e7b18400826043dee0d0f0b879247c14161f2d5c587aec770a2606d05c69814b176309cf78e87cec619c216d7071b87adc176e097905c6af8830763c5b1066f8282c11d22dfb59688363c104a0d9f045685e7d74a26c8f0bbcbdb4411ddc5b1d358bb2c41416e9b112c882714c07de9b18469823a5ed622dfb675885d143f8a0e8f2acfb5b04a48e082b04918388c12161783042187a6cff41ceb1cae8bdb4446b5f6b18412823145bf6dad131efb12c34d631fb70b87a1ac62ffe08bf06ff823a412f2ecb17158826841406491f6240827150b227060f158c280c923ec8010ba2827142d8a70613483a4e03d9630895112182f6c3fb6090b0f85820ac2e160d9b5258cd7adf161c4b184748ad6da7a1f8b196fd95a1b71630a890469b9cc4144a0e250492830dc1c6e08f706678327c14be0d5f0f69823a5ae621745041287f14131e081f050183584923eb7318f56bd343ae63d4d153288267bce63ea515fc08231411a6f931072e82c8c2e4608a305db8243c11d2e3315d28821fd4ca20dbef198c2a24104a1fc504a787c7c14060d6148e09247dad820e0b0b858242c3e160d4b0bd585b2c70a27b5f7018a5b03f26308016f18825541aaa0b55059b85bdc13ee083f068087c0411d27af7041282e3c1ac277d706f99ff5bbc6308d3491885c0c11061eb706078383c11d20a036bc08396c12b60d5b048582c2c3e160e0b0bf5828ac5bf6175905ac9a57da7a256df144d648c610020a890501b7e0413a20dd105e885b5c1c020d89248f823a50ca2f03106b082ab43d5a86d10ff887f14152a0c150bbb9419cf5fe450f07429adc412326b9af818c21dc104aba51359a640c62f624c0cf018c38c4c6a1a031854485fe41c620d3106a48bf0415960b0b073598d7b9fa308d34a68b4f441cba095d059185c8c3e4608a306e9826dc121e65d70bc68280cffde674704a7b3b4574a2740ce9e8c20056ba2d5d1072a825541aaa0b55049b85bdc139e0c9f041f834043e02097959486d746199eea50eae8c25e52ba392d15ce8834dc3dee0a3f06c6b994373a3b1d106eb839ddd3a30b2f78e86a7462f860c1706cb9efa3e3a30b8d6b286c746176a0b8d5b68afe05cca20df76f68821dc3d5ab4d0ef68c280d4ca2ced15d2885fdb9da3449f355396e3beda308c56d686db47a5a20a03248f9fed574a238e7542061b46155ab8910bfba1703b5a35c3f112182f6c3fb6090b0f85820ac9a3db2d184e2b4883a5a30a037da064b462d9e0a9f32eb8267c171ab4d10f5699034115a098f6a688e39c1406a840fa68e8b041001b4d185019247ba9a3b89105cf653474aa209a162a8ae344193eb851046f6e347dea21f3f065785edc2e1e08bf04ff82ffc12f2a0d104c6bb245f701a0d1a24f822ec3e766c27050185e34dece8490f7a8c20051ea20d815c2863d476ea20e5d5c286dd472ea20c5d5c2865d47eca29b517da8b1d4610020a815c287ed47b6a20a0355a876d461af2fd50cda8c20041302b850d5a8ee1441002095506aa82d541a021f010bc695d5c12f209ad31bb7f5463f1a7ef7232f8e15c3d360d9b0bcd8242c3e160e8b0fc585b2c15165f1ed2a8e15458aa309cf4b28615461002995106c0ae144195d9951fb28a8544127e1f3f05f98200c12f2e151313382e3bc2a3178d4d486854770a217b70b87827fc17fe08df05c6825e5f7020bf10501a9243eca30e555c28822fbaca3097973286594770a20aaef328c280d7c41a6518501822b4923d865186a59e69ccdfdba518566ae243b4a30e6f06b782d73d4a30801057485ba413d2092f0b978280c12f2dc51044a8890c17b6090b041591b5bb8a30b8d046291b5c10560a2b048587c2c17b60d5b07118248c11a608430fe9825ccfa0db851840085e4c17e60803702882ba42dd20ccf049785cbc9f5ad290f028f0144ef5a491ee028ffe44c35a491effc8f21052f22f79157c8822ddf401af91e3c89247c2d5aa800fbc8c7ffc3f3ec791042f65e463ffe1ff70407b1e4611d2bb9162c88367b7723097965c887b5c10ee098f684072e472722c3910f6882b5c15eed080c9c8c33842dae0e37684070e479322f9916ac8bb6443dee0a9f68407b6479b2216cf7ac873647a1020e777ac8da23c3e5a9590eac8c2e35d7019591f7489247d7522bc90e2c8c5ab4d11d8591dd48a4e03f3230db7068782d7c171ab69148c8a84039323098d4148a86441a1e0b5f70206464613420dc5258f68647dd22ce91058e9247c2d5a16df05e7aea43dd23688f0b56826fb9d23d691054fa4a456d231f2d344775a47cd221ef75dc079a4725221f2d35cf837dc1b8a57f6dd48cb0053702613ecd48c26b4e06dea9186b0a12035523178d37b38231481ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa890fffae9243da20e490b6b839dc101e0a0f0687bf62374930a89046987ffdbf120c25051283894124a0d25061b838dc15ee0c9f0fcf8217c14be0e5f06af82d7c3da6b851046f8282c12f20a037c248231411d290490fbc82e356181f84986b0839843f42098f0474829b4104a92d10bbc87dbc2d323d5ac824d247c3e5a92d10fe282094103eb73104c777e26153ab3895bc48377416060c3f0f7fa56236f13e78904e7822bdd3a1e789fdc4827dc1c1e0b0f4ac47ee263ffeab890bbf823fc2fbe9588d5c4e2e24176ebd88c5c4ff6241a46bd88d9c4c7ffc19c20ad706eb832dc2d6e0db77ec4c25e56311bd898fffb9624166e09f704e78377c2fbe0c3f069f825e59111958984bca8423cb13097974e8be6241606a108fcc4f66242dfea108ecc4fa6241c1ea108f4c4c7ffd1312177f50846262763120a0379d86c62743120ddf04bf835fd4211a189f5288234db1120e5d059185c8c114609b7048785d7c167eb85105ff8282d1512094f0fb4829b4104acfd1050182314713663af073087e8456758a89850183584138a8289248f87cb411d2978167e860a263f8a1f1f48e085d65ad820e0b068585c2c12160b0b0f858352c2f560e6b0b65a40c470a27b5f0f7ca80c3b1130801644482a04156ea108e444c234d0a120c5d0b8187c0c19060c0f04af87a742f3a8b09052787da570a209ff0505829b4104a95d105c68280c14460e5b06ad8242c3e160e0b0f4d828ac5bf608c530e387de5b4a18b09dc28827fc141608e905c68280c1ac209c505119247c1cb6095b06ad87cb412160b0b0f858382c11560a2b05ac85d64d2be455f4ae8614277212169f50846e4272212a10904008395412aa0d5505aa834043e020a03608464426100209815084c280d8c11c109ff04a18243e7dfe098bc98282c11d2a60905c7827141ac290f1112182f6c12160aeb05c6831d34c1308255948718277412da08c304c371417e6ebb0dd04c2f5de761da09d5f887bcc17e60895054a8890c17b61fdb048587c2c1a96082b0b858366dd8121ed1056b825ddf161ec0985daba944923e1f2d5df8823a5f012b8090b8785edc19be0b7f43587e0262d6eebf0dc04f56455012c8090687bb2c350131ef752587202610020a897c58827441ba20bd1067b87fdc1c020d8943f882fc4104a0b8d78189acd524e2c041200eb440471cee401045d87e9c1ccefd10c3f8c21dc71d61ff0ddf8c7ffc196e080f7c587afc6141eecb0d5f8e4fc43da21ff70507ae144118a90f0c9f8e0fc415ae09770462920fb07e30cd356f8838cc2d6e0d2f5f78a6bc35be30e89066987ffdd5e2096d06b6822dc105e0bdf073f823a570a2688f05bf87cb41416171d057387b9c13ce0d3b045d82aec12760dfb0bbda7bc5ede2bef184c682314e07d9ef18ba2820943f8a0c4f75488347bede3daf1062782e34d84e08890644823145d8e90810fbc831bbb5e31ead055f66bc6118acaf0f578c2315d76290f0e578fcbc5d4a2a2f0f978c20041102) (ReplayFast.packedGroup 0 0xfffa392419d20bd704bb8333c145e0d2f0f97bf6231c93))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 73, 77, 79, 90, 99, 113, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h65, h73, h77, h79, h90, h99, h113, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b36 b38 b39 b45 b49 b56 b72 b84 b96 b103 b106

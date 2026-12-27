import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127550160291368085293949090) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 64325255864341) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115943860034904130) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858284177)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (.fork (leaf 134704470319301) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 65427317923927) (leaf 52232775720983)))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 65426915254295) (.fork (leaf 47834326425623) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116164807) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 136903762043081) (leaf 136903762026697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174052606756504830124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 149311710749391465442230478))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 68727329300533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323383) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4227333))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4309357)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4456839)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4473239) (leaf 4522391))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4407751) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4456919) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (leaf 4456959))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15358caa8530075301dc40f320f3603ee01f880fcc467344ff814000a020502028181554153e05520553919a18cbe43c342dec526a32e919550ea80f3603ee81f981f9c465f2334915403d6d199c0f1319568caa8530075301dc40f3207dc03f101f9a02ec2cf81f7d19568caa8530075301e641e6c07dd03f101f9a234415358ca087a207a78e28a2d1c10058c848826021f01d140e920ea703ae81d888b7046432234114e074742cf83acd19010eed16c6176c8cb7630fa1788178c0c5f0318018c40cc2066203b003bf80f0007fe2311015358310462a03fd21fd9167c45b5535b059e14d6a1fd91e3e9ef1229d112a06fb716920a9a8502229d0f6782a6b18650a0445b8477b81ff62db517e5167c0b3f02d010bc80eb00fe702a6ad38c0c9c0eef03ef03fb81f9e453a2303a3bd88c0a1e3a89502c708621453a03fa112a08b64431062aaa16e80a48055d052f014b4857106a68964057822e3917ad1d6e077a077b83f580ffa104f43c6b14e80da4c4690f63048862f3212440e8c85bc8a1d064e22dd117851dce0fb68b77054d62eb21dc00fca0788629d01eb168328529033e035b8ecad14398ba48eff229c0790a2e8216f0763d12a08a70078e222eb155585ee45b202920157616841001176cc4a802070259c096804b6074781d941d9c079803d044a9a29c078a823401d122a9415350aab16768a741ec60c0c0b7f225437b382af455582a6a2b180eac0774079b83edc0fd807f122d3215546fef115e8b3a37f7889f05bc8621096603a401d980f34386c229c07838200a1535176e89ff0280014040a04459044b7025bc0970074a0767c3c98200a12258b128827024b01e048aa01da68b088ea707db81f948a741eb28a1e4581629107ae8200a12258ade8826021f0110808860745076303a5d1d3c874d452f83a39895045384613016757f6d15ad0eac0761229d0e9683271159514be1e7c43b4106a629742edd8ab885ea077f81ed18a2a85ba21eda2cf87f75155d0ee807e8459f114e078b515558a861eca89500578217bc23083b903bde2a341225136c45434234024b80e880ece03b903bdc8a8a45380ec90b3e059fc51aa29d214c01d4c077103cc81f888a7645380f130b3e1f7d064e225442f782a6b14b90a044532479b01f72291d0175158c079c02de44d6a254015e08a4c8ac6075701dd40f3807dc8999451b479b016f228b416f2213d12a0158c0eae03ba81e700fb807f085f105bc8a310489625435a8a28730f6e201d0f6e213c2edd0cb8863407630297c184c67061d1f0c2a0800848842a6b12a089ec840a040b810f80e88075603ae01d840806080e048b113f10a0442f81d2d44a8227c03a5979b70bde136c44a88623040042442153589a289b602811115c89ac44dd42350235c1d8e85291d552349d0d2a867c067f836580da806de06eb01b481b8c11746fdb44a81e99819381d1c079003b201e3a188512a01d5c077507eb81fc2189d12a089948ac6075701dd40fe042f80f5d44a8226130f6d08d0074503ba03bfc85f01da288ae44bf43a2c438a25410c5d89708468077b03bfc14bef1a68808b5c0432701180888cbbe91ddf054d44af815540e8c0f1603c101e200f1a078388d107a185f90bb7432e217a00bd20668033483af81d7e077d03bf01e901f8c07ee07fb03ffc23a6048942a6b11c913fe05000280814080f9287be47b32297c184c175b2240a1c410e228712437a01bd81bde0e2f0717037fe23a41005091291ba04e3a13502c98041546f3a1bd50de806f6038b01c6088e010507a21446802bc446f82282dd4832703c796b9cc46a02de443582de443c867fb4bc82a6a257c0f14417e03c4911750ebc077c07fb83ff885f01eca1d1c076403c803c780f088a5f7e2b054d456303abc0ee8077603ee9113d12be3c5a889a85bc1e2d064e221aa26d80af0046022230d73878b41818887887ed07ef01fc81e2c8b7f03f42f60870c81faa8634bbe903fa83fb9fbdc3a396b9cbbe90eb34432608d015e2218cd73a215c3a5c0f680f5e07b301da40f650c421d1c0f1603b201e39cdcc1d501dcc07dd07e383f38883e07ad5e998789852f815e0184c07895ae722dfc1f7cc4141aec0efa83b081f820e468e4e5d9081bd01bec07c346f381cc81c4e046002840a24477d407b842ed22e399f3c3c5a18d41005176e841404b7025bc0e940ecf079b01e8c0f4a07a8020802f3c87ba850803c1ad7390c0c04e24388238990de806f9073f01cf414be10b505bf867f5196c879e432e218f419ac8ce603240f2f8712a3cfe0f24c11a7149040142a6a2edd13fe05000280814080a060a9f02a902a9c8786896e04b7812e00e940ecf079b01e8c0f2a87924793aea9414be138287448f5e478b215e014be0c2603f4305150da086d14369219f00cfc0cff067b834b80d780d8f06cb035780d2a048854048168816fe09274effa173808f436ad5ba00f29579d4e7e20912865c619b10e290a680536077303f1c1f9c07ad43dc21f0d14be0401461305e3d64ea1e89422e01c410de80de7020aa131086541938862e8578218d2297c176e865c461310df90c68078105bf99c18200a1225867043584236011b408dc077e076b21db17a383d140ced83b7d0edcb5415e8681de56c5885a1045f8d69908f84145436822dfc7da43b11033e01619229e89c7435802b7809dc09971d8ca1908cebc2edd0cb8bf7b430a018580f7c87c9498605d6c0fb091c31e52a1fd50800c145436821b490cf80cff067b81ab00d6006951073220bc103c84231d57259300a12910e1e8687f983be03fddefb410050912844202218111009300499075f83b181d2e8e8e474f21d350af03a90455b8157874f48c260ced811990b420759475b2f4340ea28b7f1f691d6083c801d901e3d0be20f680f6603b481eca18950be00af0064e2118214900aba055e052f014b616dc1001176c840e04b30259c096804b603a481d941d9c0799079b81e840f480f4e12b790bd80f22864e02bc3f7b82a6a26d80a0442f1459f079d83c1215356faa05292049a18188350855d02af014b41e5c8b7f02a6a11f06bb43510479f2dfa5797c86d042a2819f0ebfc1535859a078d03c223c7c0f100ec703c501d180a0442ce0230104ddcdc42cf878bc12210a9a8cb7616010ad90b8205c2075b81de81fac07fc03d8a1409fc2415350ea4077007db01f900f5885021ff19d959cd621819a6d410010a9a8bb6614da2b1c0ac8056502b301d541dce0fdf0203010240bbc05e003d721f510a04047c2150a2cf87e7cf2f41f9eb7e951f981b417574eca208c00400424421535848a8502212a10a1484d8887e022003a7d16fe0758459f1059424c6075a5bd9ae8b00c0c3cb10e9904004244211a811ae3aaa45bf8349d0d288695433e019f819fe0d96036a01b781bac0d5e03690371822e840361bf6a1da90b3c3a2c0ef13d3342cf0e6b10c101174436a21b551b5c8daf433e019f80d000682069381af41b2e06ca03408f4940ae805a209198dab478ec243e176c8cb74318818c80ec007d9423e02dfc0fec8b3e11dd2a6b50b9806061bd987fa874b01da01ece0f5647abb08e816fe41a91ae021818836ad45a0a9a8a9f02a90e7c11ebe8b7f1d1602cf80f60bd076fc13f8e20d401eb80f220e9603b401eb01ece0b7f02a6b089112be1e120a9ac1a920db906c913fe0500054f8154873e087aa47afa1e110b7804004200a2edd745807b04de0a1b410da286d2433e019f819fe0cf706970363c1b2c06d406eb01bc41a6c06c3034a8168883ba10351be70bb540b983d3f1f6502079082c041560f82470d80748e0e431e831f91db410010846045c040f21191088a41e418f7220bc7a50ba6c023d3ac085db232dd0c44062402f22198d15ae4b42080284884244a1cc91cce8735437a037bc1bec06fe0707838fc0e0c0740037d0470c216a41c1020aa108c08b804644cda01114093484a40493af1b9d36412250cb8889f0232211784bf8049a466b229fc08ea9a7e0a9a8aa7836504601bd98f6083d841e110b7835c043030ec441ebebca303d821685cf942cf87afc1535176c8cb742811061d0bc40bc60318818c80cc40760077f10669167c1fda16fe418914d6a181852980f1f5bd981fe924c686d04369219f019fe0cf7034a816f05212f4ca0a9a895f1e3f054d6007102bc822a417a44af81e200e8c078a078ba3b1c2344b51273e304004244304908256416342068247816fe0eee60b2905ac74963a684763a21bd239c45d10da8867c069383b1d0b78eaaa0da0bfdd6a510400424430535102e087f022081d3116fe075845078e8b00eb4a1b0430c018687568860808ba218a449e486d545cf3cdc820022ed98276856402b281ee516fe41441f9f05bc6fd30a0f1d1601fa54360861a1e97a19f00da012630f15405d03c2ae6e5141e060608ba21b510dac867c067f81b400d3006ec1cf983c5d3b08d7460ea4077007db076551adc867c1a0c878882a6a14a40f140746076381e2082388606802341191cdcae1ac8ba416e8743c917448b2c03d820021535176c840e04b3812d0096a0e8f03b281e60080a04080793302e0820a85290f050782604ba181808c00a0f024421535196e8b7f1bd98d4596fd60f3e50d82186851048629036821b450da48da74aa5a19f00cfc0cff034103398173c0d170697035580d8a0d8f06cb01bc41a6c06a4035d0caf40b4409b742de1032509140b8f045788035166c858c2067a15380cea3a6c42410b678244215350aac8678424e016c5087c12210912854d4493a1290151e2909423d0f4810c8404520d11a1584216a846443a0a1141072c153512be04b002aa046891a5c867c068701a88eb9c10010a9a8bb660492259c09680e8f03b281e60813a895e025802a9823448d2e433e01a280d529e120f04854d429482dfc812c860602de40939bd981e757d303cfa54f213720a9ac02a20292257c8110875203b803ed83b2a917a68330b7f0200301f1081a40801bd981de17d303bba0c0c05bc1d552e92c777410010910854d602f2205c10fc087f0220011048070400a1e9501d390a0c40614303040d50e648e67437a037bc0dfc070608e18d8b00eb4b687756937b31a8b2fa603ad501707128d73a08008bb64563815900aca05660203010240b7836a11f9f078803c50476c80584038076382dfc0e8c11a21d0f218180c101174436a21b590cf80cff036101b841a9e06ec802937b303c626e7078bc15845cc4470e0d52c0310d55040042442153508d208d674d5067c033f01b501bac06e223a906985a88919e82a6a15500a52078a076381d180f1011db1cdca18180c101174436a21b590cf80cff035481b080dc20d4f037602dfc6f66078c4dc08f1783a303b1c0f14e6e60b3a059e059f01d61ff241535196ebffe436a21b550dac867c033f033fc0d520d5703763f7782a6a32dd22e83fef42a702a387fe28c36030c8198d49e48dd7486ebd2c827624225fdec2ed97a4805e45e9521aa50d54867c033f037581ade06e27f8f3fdb7fb90d6e435c219f019fe06d408ba3d26884911749f1b0fe68303040d50e648e664733a1cd50de806f606f7837d80dfc0743038301d000df410b503ce83f3c0fbc0eee7f83054d45db232dd0aacbd24053b39c9878ba153512be05297f7939d10c5911c31efb816f07a4c8cff034c01ae00da40dc6037603dd97f34bf9842a6afeac0aac85427f47048842a6a32dd14ec053a0331a249d0ba0de9a0910854d465ba1518151c09274331a17207a42e7020facbf9607f32d8b03e3412210a9a8cb75be8a150c14ec053a0914b79a82a6a3adc0ef407a007eb01ff00f6285021fc0a2cf87f3cf4dd175e916522e9054d5f290413d0da0867c1a0c878d84db0297c184c3df67eeb16f11b4386638284012210a9a8cb75f5b216747e240b7f1f9a0fc5512be3f5c42e10170c0f400fe74827a1b410cf806c502d083fbd4360a762030c2ebb8200212217e98887e043f811040922075842de0eaf47ea012637e9b06d0433e080340b421d6a08008bb65d70016f07c683ed21e34a2b1c0ac8056502b303b9c080c040902ef017801f9ebcbd1f030dfa54e823dfa59af87a243e242ed9196e85e205e3018c00c6206320633019840cc40760077f01774177e065e065f81fd91e3e848842a6a257c528a860d436ca36d90cf80cff069701b480b7829096fc3074603c681e21f04415350a000501028181554153e05520553816847e0a3f0343de2fbc87c7c1f297de43dfa7d903efe1f7e03ddd7de43e3a0e98bef20e9d3ef947932fbc83ca4fbd416fe07855f7607869f7801f191eec9e8945bfbed285bf8fbad0f7287c45f691e899f6e81ed50ed43ed202722271d3ac005bc026a013541edcb9d313d2af41c3db4fb4809c889c74f448130c098a3c60076b81f010f8285bc7a1b065c43882389933ccbc5c437a01be4191eefee11ee0ae716cd0488465ba29980f300fb61cfb81f091ede8fbf47d327a250f108b7f0cf32190824c6847c084086d082a6afab97964850002808e9cc0f84be6a1edf3e361f2f8f9907d043e8605bf8fa791e7c879d5f510fa607d2af7ea0a9a850002808e9cdf4242dfc7d283e951efd2fa5d6a828c37436107e903ad3c699e873e8f82a6a14000a023a7308e1810055daa3b111bf5816190b0a88ce456f810b820ac1678167c3f9a0f28be6a1e4d0bb6465ba1788178c06300318818c818cc0760077f01774177e065e065f81fe90b3c0f1f5f33a15350a00050103e52e9cc1efca76a0f44a4235efbca5250c1aa24d1b6d054d44af815540e8c0f1f7c11048842a6a32dd0b8205c202e181e800ff80fef47f3a167816fe3e5144af878d82ec21b410da28da6433e019f80d0006c503618371c7c7807bc5d8b016190b0a856902b802c79165e861803112ebb82a6a1404186e103254100f0c975dc2dfc7622d0be176c876505df017840f3a8b3e1bf4aec5c79c6277e1b4981b410da286d2433e019f819fe0d170697035580d6006bc036001b141b1e0d96036f037581a2c0691069b035781aee06c3036e01b981bbe0688034a835f81b6c334b430689d05d5d41e280f04f28208008bb65e5022b1c0aca056607738101808120fcf43c522cf9b50c1ee40e980f26794111c36c5b05c003ae03bd80f4207e107eb81ff816fe054d43c72257c7a743dad03fc21fd10a9abde24281816f06ac8dfa60a9a850802d0816f0762e36931bf4a1b410da286d2433e019f819fe0d2e036001b0c0d1006950352016207b8635ce4280014040f9087bd53b50ec84117e0585457716bf9edd0d761762c3c7d143681ef50fa0a7d81e8d8faf82a6a14000a020aa70315031580f9087bd58552bbb84ed408bf1460087682a6af5b50fe8bd6f02840f6090a0005010553818a80f9087bd4f44a1c411c4c86f4037c81cf424c6bb17036821b490cf80cff067b8363c1b2c069502d1017300b78308b5e7503ebd0a9209a71ec221908192c05b242b81a82832ca1900f7a484293b088618031481b411b4c954b4d49219f00d000b9e068b81b141b2c06d406eb0371c609805bc4ec7054d4281bd3982a6ad73913fe0500028082a7c0aa407c843dea7a251c4c86f9039e81fd1176c8cb742e60498d0b783b1713c601b410da2867c033f037580de20ddf1e9f8315d0c4806220331a1791171c067045eb831b80c721793465b219650fa0855c064b0130dd4f42ed96a54061817e2a9a882f242cf83fa4f0dc32826a320a9a895f1e93245645d7ce03dae0448cc7a4a3c6e121f0cb746eb05bcdb944188c099c13e212ee061913af054d44af8486867f2ea7821891ce82670188c229ce716172e2ebe09108d2e034e0e9b4493c1525e8d4f45824447581134e07104b7c85219d8d8bb14493c130c0a7a05154eb104e48244a69e165641579d3a4f41c3782b05f0487293ad173edfa2080084884de0a1b410da286d2433e019f819fe0cf7069701a701a6c06951e79211e4090404250493af20d0892e9b2080084884243220bc08e2081e4493a1091d36c100108f805cc107322d99105e0ae7103d06e84374a19f019fe06d202ed2c77c2ecc4b002cd415350e8c895f02df029587654bcbc1e57830380c12105342ecabb0c0da886d6443b019f019fe3b2743480349c0dd006ec0487232dd08e885cd02d80badc331cbf150d841819b93c1b410da48da6433e033fc0d0006d406eb01ba41b8ef26e1f6eeb820a9a8a6f21cb0d0e434421a250cf80cff034001b501bac0dc603753c9b82a6a29393d2c2ed9436085ec789b05781e34a16740b3c0b3e79150bb6465babec120a606545e480198d0c860ce702f222f7c31642ed9196e8c6f0336017910bfa18b26a8290734733a37bc0e0c050808e1b9e482002207919ee867c06870349d07741c8d1c9c86f406fb0379c0e640e275d8f0400424421b591b5e8cff034101a600d02f1aa08008488467b834b8713c207a184c3b0a1aa0af0d90b743c5e02de07b886f661e3209ac09ae2c5d0c37030c3c5385dba1c411c4c86f4037c81cc80e7a0bd6463f29f985bb816f01d8e078545070d745176c9d844f45217300da08da64d49218a40cf8068005fb02fdc32ca0d1703628363c1b2c06d406eb0371c0b44304c0b6d194132cb3b595dc58efa47860f076176c85ec783d0bb6465ba1974171c061a0b6c0176950401ee2036821b450cf8067e036001b500d86058802f2217b858f4100108028cb7432e2c8010da08da6433e01a0019ee0d8f06cb037581b8e05a20331a2dfc19cc3aba1df601e195daa3b1102828efdc103c8416020aa1350138e8710471321bd00df20e7e039e833590c7aa7e608028423020aa2b7c74d6857005b3216c911fc06420eb08f0f9a0821895802cef9c200410016fd286d04368a1b497772867c033f033fc08040d2e035e01b001b1e0d96036a037580de20d36036181a540b443bce45c7018683b20a10a0b110400424421535176c8cb75d5d0ee450cc6847a0493a2e3c089204700250215440a9c090f53c3010640bc885ec0b250400465ba1b410da28da65ab2019f00cfc0680067b8363c1b2c06d406eb034580d860ddf06e3820790b443b9d0331aeae811ee0b6651dd2213819cec7ba0a9a8bb645c701868504005e442f7017b42dc285925d0c829dc44bc2ed94ec60b6642f2215d10bd87afa080084884234811a80808080f0763a2dfc76e405da42eca2e380a10054d465ba17340cc68dd6433e0349c090c8a4e029403b795cbe1db60a9a8bb64368a1b490cfc0cff069f81aa80d1006950242a121910ec85510527014a01dbc876d572fa28380ed48c370224013b517bc1306749635281d74817690bb28b8f05c70e87c768a0b7f1d3423b1c091089275a9b048b509500c5e433e0163893a410010a9a8bb65ae0210107554855102940293816fe076d476f2e9a15cbe8505050703b5d0ed491b248b0230dc089006e25b12219f817cc0d3f0983054d452b3a188f5a0b6682a6a29580b7c090f5d0c276a4693c1c8d1c9c86f406fb0379c0e64ec6a71a215361c4e7cd20a9a85250a3d05bc4e9d0723472721bd01bec0de76b950723439321bd00df20e7e039e842d5bd3c12210a9a84ae04af0257c0aa00aa61d75a3b1c124e8d2e4697a1a650cf8067e034101b840de406ee02840ebd016fed2ce75e4307d0f190cb7509c218a40c3416a94331a2e793c343b1c73e23c5e1a5c8698434ca19f019fe0682037081b580ddcd70a09108cb74298014c40a640ea703cc01e681f6c0fc603f201f940b520508082d0297c184c054d48670153573ee0fa65730815590d74868206d38eb040bb285cc14868fbf82de0788824423a580ed0249e171c061a0abc85da865ba5ba90b9a0b8f0331abdf02ed42ed9401a9bb6033e017910dc2a95a080088f604872109851b4100109108469023501218763c1c410e2286f4037b0e2991c5c0a7f5843040145dbaa07409c09e8943010135020e690120399210550de808ee038e101a8200a122508840443022203afc0e9a8e9e423221bf91bfc86f4037b038bc0e640e2e08398676d155e055a04fba26fc4efc9e850ea09073426181cc94b40277e5dd6470e0e088706577581bd01bde2ee60f6b0b9f09550b8f09410c260b09076d4537b688820021221743cb5ce4234011a408d4074503b301dc40ee80ef603be83bfc101e048d1d27230dc4254054d43bc2decd184c07684294816f024341da974888a0f74590d27434aa19f019fe06d406eb03719ae142ed90ef09c2b1095241e10c30061a0370a1791743e1bbf433e018880bb08d170353035580d8a0b16027282cbd0b348601195e88af82d08decd206a87324733a1cd50de80def06fb01bf80e0c06fa08e1b5cd85cf1bbf874703b1c0ec80783078b367f9a5d054d85db232dd740205da42eca9728740e867c037081ba018bc862e4653a19510cd805fd05efa9bb865ba1b501bac06634336845f13a6c32dd0da08da6543d819f00d0006d406eb0371d4334a42c20041221196e8a67175307ac82dd38099a1787b09cf691a282a6a14040a041ea61a5c8698434ca19f019fe0682037081b580ddce2c2080284894839a3f990e648e67439aa1bd01bde0df6037f01c180df408ce4467a1174117c4332080290ad176f0bb64311813d809e805e444bb82759222013720cc685e4431281864316415350d440d6e03708e2b826e4197119ae0c36066b218b10c9206200cf30b7f6cfb055d052f014b473580f1e078b01e401e2e8b3e1cd682dfdb234da11773cd7396faa059d02cf02cf80fea396347f321f591f3eb9431ccd027390e2886f4037f0443871b83dda091084e81cc9a122808f205bc02e73797824421535124e8471029c0e5fc72de84bc025e844e009bc910c435121a8d0a8a067c033f049a41a2c0d36565d054d465ba48cd086a0cf7467f219f019fe068a034d035b80dd8044d0250215590b90da260a9a89be4351a1a910d4a867e067f81a001abc06b8034b0a13c50f4e44c725a84e807f321f591f3e840145dbaa30472863954456702b3c0b0486560b0704884244ab244093484a4045f0e4ec124e88ce423881bf90de8070d1c8ca16e86f8ab8b624670d2e434c219f019fe06a2067f06e752466b1ee0910854d42660df450a7005390493a9b990d30867c067f81a8819fc123309bd040145dba1f5972488ace056781fa951820b7f0b05390c47bb215350a7437d105bf83f99723486f4037f35a0838683fb859868576057701f1909b2e2b209128494049b02dfc71c838b503eb23e7d1eec840042a6a29bc097438a01c7d0e2cd713a86a24351ae3c10cf8067e068b834582128116624668435067ba33f90cf80cff034501aa41a9e044c22eb0488435121a950cf80680069701a700d2c09275c5ca11e40baa243a71a038db046723dd90fac8f9f47f3222fc71401f1a176e8dfe46ffa1bd81bde070c0392813250c200bef0b0d05446d0b04500200a2edd119e86fe46ff237fd0de806f606f781cc80e180e2e039701c9422aa8bee04cb2207c0840042202c3296f481ac15350a880479095516b219ef0450085408cf826f226f90974b10a167c38632d7b0556453b38a982830e2992162443a12ee04e908d7062c8244a1c1085bc15357142895f0f07389f0f0738970a9b386c6b9d0470124f054d425d029bc137c86a248bc86a382a1813308c3c1685c49c16f1c07c12210f0685bc1c0781e490a100a5f03cf2453d33fab7e9438821c491c4e8642036821b450de80def06fb019f00cfc07040391037fc1c9c0d2e03600363c0d8611c30467a45490b1005a20222815a452121ee3163f0b3e0f3d06d4436b219f019fe06d0034c01bb1c04c1685c314d4a862f410050a9a8bb75bd9a2b18159c0acf02b401d580ee80f3707db81fb00fe23806078b216f070368b3e02c0a1c8d0e488726437a01bd80df20e7e039701cf4216a381c07af214080a52383748ba21b511b5e867c03410349c0d021233706d382c6a2d065c4487a243911be047c05a7a1f550c7a052d1be98cd682a6a19710aba05060507832d90cb487c543dd219000c7a0f9e466b229bc0c9237d10fab0508703138151ae0227fc0b02b7f3425928c182c0a1c8d0de8070408e18dfd50a9a917442948bf1d1b5e913124670488465ba9eb93c641535095a055508d1234b90d308699433e033fc0d0406e1036b01bb86fec37f0459f07e888ba03d790a10058243922a7d9afb45af518bcb52a0fd105d942e6b532837f2425dbe749f50b5cc12211a4e8695433e033fc1a5c06d213d5892787afa1eb00f620f57459f27a5859f818300f580f6703c881ec575642cfc0872bdee0cf406490cb5054d42660150c88642edd0dfc8dff4380a1bd01bde0df6073f01cf11dac2ed90fac875803fb01e741ebe8f9f423e024391a4e8696433e01a0019ee06d4035286e7537505c5a6bb08723439321bd00df20704073f01cf4238610b51aed215746d9032da0910854d5bce22a380a8c0927434c2a54519fe0cfe2467372d57550dce81b3c06d25d91040042a6addf46f12867c035e0363c1b2c05a21b56a15d16e6884290547b75a8244215350d9a06d01b96a2ebd151e054604a7817256ea20c4e6ead040042a6a2ed9196e85e102ee0dd010cf8068a03480349c1a7c06a9035701b340da0372d448721219175e854e02a301510105e05c94336819b8089804745bab2dd1d0bfa05fe033f0365da9cc1a701b1e0d9606e72084865ba1b400dc20baf4337062c86df236fd0dc0867e067f81a000d9006cc06e781a79042419f41a9c06ad0919813980a1404ec5d570bb646c7836580b4436ad45ff8b6782a6a32dd0d7006d202ab2337c5d7c10016e5a867c034e01af00ae884292d89054d465ba35b80d9a06d04f791ebd196f054d43c52257c16fe36af1b8a227fc0a04050303150dafd0f5cb1ee443b21a2119fe06d202ed22e3da59c15356e1485240294814a0149c07ae43e721f510a10b97e6e063707032733578369233fc1b6c064e0c1b048844db0dba910de31ee43148a058091090054493a19f01a5eaeb6434681a401a4e06d0033f01189121e92630346022d909ea2ee208e936e20802a19f00da005da42eca17342a583f3e6dbe05da45c78fcf836821b450cf8067e0362836581bac0d1603618db0d0e468725439321bd01bde06f90382037fc0e7a11c31b63a157453f2863d696935105b55a2e3c112c2c7e6bb007e947e7adab10854153513fe050102810140c18ac062a03d72c7b910ec8d0f433f034580d86089702c834b393ea27ad40b9cda520c34da3a6d4c0b1e458fa18a46d48c0da63be0b8f6d2b048942228469844bc30dc2dbc86d04368a19f00cfc0d96036181641163c889618ef8401508f42d9a1adc86ba433e01a081b4e9dde196e9ebe4331a18a4173c2cbe0a8a198e0974287a186c0a7609d91eb10a9b0cfe4340a9ad419fe06826b89078903c701e401e3c3672455f8470d0e0c8def073383c5d3d1410356ba30f175a9407a280f1885a10244a32dd0cb886281b14a1840206a87324733a1cd50de80def06fb01bf81cde0742038301d000df410b51b1681e15187c10325af921b85094805ce033e012690bb08dd602e302e380cc68ce6066b218f40a8219ca0a48055d02968297c14bc0f0f43c223c395c96b62e03c2a3c5d3d14078c42d08b2446c529035439921cd50de80df6037f01be9ae6cd8ac78bc283dae6c14188874d795133ed7a26bae0783074701e240f20d88618bca6a14adc86e18200212210a9a8bb6478b01e116ba2ae4b4507814180f0a87864930040c9186e35f242a301b850dc4848a033e019f80d380d56036001b500d860ddf02c40bbb8103c8425021201098095484fa58ef848b50c460b1e453b017910be419c20912903b5460a12848b0c1221233c1032461b8249d0dc28b8f044b019f0572a9a8e572804ba10d8b5e395ca012e826e410010a9a9032461b812e814de11294371220b88ae410050b42d35a0b42d0be0f120783074701e400a100f160200a1d9068681e320b78d702091288cf5468969f83990389c08028bb744e3aa23427241bb01b5e0c5e5a95062e9adead4a04e82c8026a5835a549300d6a80fea358644db0d6c40a10075903cf01fa1ad84d6a4244c1fd01f7c0a5f061303fb816fed2be520e9c9e125c092f146935418ceda7a285db21e746ac485dc1acf8f17888707c69acead474931cd5e06b0ca74e031723179185e35944368219f13ac432dd0bb485d959ee219d8501a8dd74376219f819fe0dbe067f03139184cd00a1ebe854d5a0ca14a46978867c067f835b80da006e10376017690c5cb4164ce70cb75393aa41d19ee867d467f21a056418867c033f033fc0d0406d00370836f80dd80daf02eca31795bac96da0da0a16166ab355b1aaea19f019ee33e91e2f06d00370b55a87df35599aac05da9aaa353f865ba31790c5c866e6a7d0bb6436821b491b4c867c067f81a0019ee06d406bf0371c0bc8862e42ff01fd40fe80f175aa00309816fed2e6520e2bfa4bee176a4d228cb7432e819d84bec1766091084a9025305b58370a371d0cf806804da90bb6462f218b924e62dd613b68c4e82a6a2959a70c2ed94d7032de176c8cb74368236990cf80680036a037581b8e0c5e535c062e8368236990cf80680036a037581b8e49ce0eb20fee077781fa1a8841a6149e045d20a9a875803fb03f3c0f3a0f5f43ef03bb81fce05021a740d3f90b3a059e1a6d23f99096428c1685f34e9078bad2f119fe06d203760d3b119ae126307f321684685e872343932d2d00de806f9039ea9f9865ba198d0b9a6a3669c615360a9a852402af0d36869c4895f1e2f34de1e2f2e51572b29b5cab7414b414bc07d65a678f9f8200a16740b3c0fe65a17a9ae80e4687255460a1bd01bdebed26832867c0693835b869788cff034c01bb0698a85bc5d8b048842a6a32dd124e854402ab214e40cc685cd2e1d0cfe036b3417853b277984db014200eb2079e0777b4b3863f17a387f70193814be07e802a6ad06d3d44075803fb03f3c0f3a07de077703f9c0b3c0f1744af816f00a9ab4271a4aa14000a0207c647bb27a25688085a24931a438c6c7c2ed9196eb46a5a3d219740cdc0c5e54100d094352487c645ef0498d0da0b481033e03dd91b1e1e8942d13440836821b450cf8067e035301aa809ccc85609108bb659ee212280b98126353c601b413d7c867c03600375824d28b0f0939a1890bdc432dd0bb486d04368a19f00cfc06a606ab01b001b1e06d406eb0377c161e05a20939ad10009c889c744cb8d12d689e06634f5f218900b9a061929d1054d453b030d82dc277120802854d47bb213943d1204c403e32105520ee8543026b07d683882389933cc86f4037c819081cfc073d02e60ba6c4774847c0fad05a11a17a1c8d0e4aafb85183040145dba16190b0a8adf056f015d815dc426e1b8e915a2e3306260316a1b850cf806c00362849a5161e0b9f0457059a87f32c03d9cf433dc0da8117467d1054d42948bf1d4dae92334899117485db232dd0da08da6433e01a000da80dd613732371c0cc685fc031289f542f2416f0196e85d942e68198d1bac867c0370818b918bc862608d72186067d289b603fa816a40eb207f407f703ef8631c079e052f81fa19d0c3d7d2466b92a0b7833cc19eb85ba8196e85d9436829d380cf8062d46eb15ba99e6817250bb286ce433f06d1824422ed9127e093e13a709df809da862d48d922f788d7496d4916c12210a9a8cb7430c830dc235c31ee59ce22a780a8c05430547049a50cc6a4f24b7e019f00ddc91b2435701b400d04060802eca1a64124e85a9093181d640fe833a903fa8cea8639ace960f02ce9e0a5a0a5f1eaf31cd07f733a383fa8c6380f3c280905bf83d7d0a102ed5145f8fe685db2cdec672405d953c601b41241e85e4433e0a1f59c74ce3c0c5c85cd2df905cd020022ed9196e866352792375d0dda8bf702fe019f80d00068c06ab81b180de406c1027d2c3ec0848116209108bb6465ba122866d2867c036801b840bb291b24254017400cc6a4f246eba17f00cfc0d5709f50bb6465ba1b501bac06f10916817910cc685d953c3120f865ba1b411b4c867c0340037581b8e32910cc7060d58c586d9836821b491b4c867c067f81a0019ee0695068f0489188141001176c840e04b3812d0096a04b603a483d38080a040805df01784184c32b2599d01421999415350a48052c029703cb90f2ca083429c20e382a6a32dd0cb8b2da432e8335c642a0f265989a14000f2897670bb607a2523860710438921bd01bde0e7e039003359216a25fc02a6056213368046442b12135013bc421a0a9ab2f7454f014a0149c07964797214f40986048942300c9d44744329308e181e5120ee09ee4229011610948049a42280b085139e8714437a01bf82324118065ccb2f30aa5879d83148cbbc189ca10a0f3b062602c401e7509108b8e08b722c79112e8af74eeb087618f72243d0c52079d45c70cb6d0c4c058808b72bbc444bc84a8627432dd0cc68ce6195d8153565a08500028081e51651a3c9a65860f265965818b5186e1e760a9a8cb74673833b80c4a0a3702ab2ca703ca48e88238632bf4312b2be995e8ca2c3ca41535151c27be0a9a8aa7054f014a0149c079647972ca4c2b761e520a9a8cb7590f0c9956504066346730ca440f28a893194b81535196eb28e0793214042064062e5909833b8146e05564797229bc0a9209a718ab07968294029380f2c8f2e42a48269d8ab415350a0006250c5d079451d10470c3d128710438929d810de80def02ac839f80e40c7fa0a9a8cb7432e8118064ec850002a901e75171c16c846272168993749d043cec1c591c5c86f4037b0379c0e6407115123048842b882d9915fc857c423d0c138090432210add048942a6a32dd6468862019180198d19ae321507932c92114ac0ca7432a219100c70066c0797231790a580500028181e5110ec09a70487a5d355dd616fd08e9054d54498c9050a500a4e03cb2ba38797412210a9a879d430d09d05171c050302a9021d80ce0890f4487283a979cc153563dc862e42818876865ba339c0c480625079f215d00f28a89302daa11f01e5c85a1045f8b9d84ed4c2d2124e859842c504a0865ba27fc0a0a0a0e0317231790f288f26461b15ba82a6a14053b5c1535196e865d0673818b918ae85010c390cb7467ba33f90cf80cff036801b840dd805da42eca315d0cdca22e0bb4a6b60bb30489465ba19711a5c06b006eb0198d19cc0cd642a001589152e0549024d23cb9126c820e0a9ab0f7429202a9c153c05510294829580a500a4e18c4817690bb2b1de4303318a85c716c998ed29f500b9a152c0feb31d613ea017342a583d7e63a4a7d402e6854b03cf4c7394fa805cd0a96075998e529f500b9a152c1f7d05080200a2edd0af0318e18dca2b38159e07ed13a70498c0c5a87ea551421684126c28c10b0731b443ed21f4950bc0b7f510331b247ebb1b1984681221176c8cb753a709ddd4fa805cd0317218b50cf8152c0337017b054508d2706bb01b640c1a849d02b6017840bf20485447b89cd109720b7f08a7a1c411c4c86f4037c81cc81cfc073d504727d402e6854b0777c19f13bbc9cf031742ed90da086d14369236990cf8067e067f81a001a5c06a606ab01b000d8a0d8f06cb01b501bac06f1069b035f81b6c0dc70317218b50c0c05ec18b5a17805e30183608008bb658a4a2598096804b503a483b380f320f3703d081e901e9c0791479721e5913de079442a48269c0a0a065c57342b9d80e20871248e181bd01bde071e073f01c80216a292d5d2b040145db22edd0bc88bf605fb817f061f6312b188fa25b80e940ecf079b01e8c0f248f3f48a7a14200b420710438921bd01bde070406ff8470c221c08ce48e6079585dba19710c28061607b3248700fb087f5461b81868261826e60f930488465ba16a461f806634aa5819b8186c04e517360c410124e85a202da2120c09408445077789e8462148b7f3bff0f5f428403ef8620a07f45f930b7f5069047a02e705b58200212214f9427cd4231a9f14493c17353c341730165ea7860b568b0f97690beac602c30f144b301e7182d415356156860603172315d13fe050002810140c153e30e54613301d98688c38824c6c036158c0eae03ba81f701fae07ee03f801eb90f88907347e7a1cc91cce9bc1037a037bc60101fa608008bb6436821b490cf80cff068b81b000d8a06d4037881a54121cb04e1859a2b180ac80565075701dd40fb80fd703f701fc00f5c87c442cc841cd60181fa62386233a0800b00d582902c3c0b32859a442b02e7d7efc1938614e879903ee305a820022ed960ba89b602840c22d158c0ac702b282f1c1d5c077507eb81fb80fe004060204817780bc00a5f1846a1b4919fe0db603068c0c862bcc1f424c61fa6176cb05a43a483b381e6e07a103d203d38177c05e114498c1f024c60f3e5807a90d8244a15350da086d2433e033fc1a5c069506db024390c1a062e462ba14000a02079447932676c2ece1e8948e1844380f3a8f3e57e2abce919cc0936084aa760823c823d97efcc074608007ae1806a498d0da48cff034a8243908f408f75fbf0bb6430c0bf152d8617920800884f5e4f040045db218b90c5a85ec0d49230dc0c3412e042fe0213c4dccbc9e0800854d45db214085f8e862d456381594080c0409606507e942e60498d4d182cbe0910a6e1423d0c0850da086d14369219f00cfc0cff0802a1b0c0d2a090f424e824dc163e3f3e4eeeaa28433e0349c936c10010a9a8bb644b3812d00f228502136f06a2435221a950cf80cff0340034b9779c297c0a10a46e5f8ec0120e648e67437a037bc0dfc070608e1910e861b862d82a6a16a44f4a26e1423d023dc5fbe05da42eca9ddd0b9a067c0a960349c24da2a28062ba18b50c0c09ff028003ef80fe8bfb233b6119a1dde075903cf01fa01ebe8bb7432e2bf550c280616144901f6126181f2608008488436821b490cf80cff067b834b80d2a11d2103d05da42eca9ddd0b9a067c0a960349c24da2a28062ba18181fdc0fe6452fa90d97d7abf093c6432dd3782861a53b7054d42810bebd242806d4436b219f019fe0d27034c2e4c825901bd01bde26ba06f3837fc082a889e119f1053194f054d44db0140822e8b92a0800af8d469721a610cf80cff0693835d80d7c06d014c2033f8121e890e578c017690bb2af9413dc82bfd15fc841d042b081e820022ed9080a0bbe17bc015f52d6e15ba08008bb6577b8bc605e40896603a483b380f320f3703d081e901e9c040505df0bd715ef2bb1247e81b420a9a85025da72f7745afa6e18244232dd0afaaf6417262243d0da086d1449b812740cf8067e06eb035dc0adc85cd02e60198d0c3445ba0d288695433f033fc1aee06d202ed22e3c2b74176549d686d04368a1b490cf8067e067f81b001b1e0d9606eb01bc41aee06c3034a8243d5e5a8606030601e4551262f3802840bce908e2079642d1019004f4a05b24797219085076b9a20910847a124f048842bc815c40b1005b105af0a424124e8937024e82c7c3cec153515fe8afe43172315d153ebc96091084a5115f0cb742d8819e00cc6861a0add0bb6578a09ee40bb28aff457f2315d0be0bc1208008bb64563815902bec1535176c8cb753dc82bfd15fc862e462ba14040be02f0402ed2b9310b1a066e12fa0694820021b410da286d2433e019f819fe0cf706bb81a54121ea8e2020e856e86bf235fd19fe0680036901a59764c1221171e09370b2304004417010642c841c192ece8def0733907392f32ed48388037b81cce10733e69048842a6a79c914de06a94355219f00cfc0d2e034a035bc124ea77f121d0b7f3d970b3f03062e4b8370a37191b8e867c067f81a001a5c069506d30b9302ecc17245d7c271d528e139208e2839a22b012220800848845db2205c10fc087f02f229a4c230c2ed91fac104f48b285e4831c0ca68697219f00d14068d03680118d0bb285da422722e38b75416f53dcc8e78200419f019fe0cf70919a98c82a6a1e2112be105a1746a1c411c4c86f4037c839f80e7a10b505bf844f8196c99e6431eab38832e2a0ed0c7c0cd6454b01589144e148a16feb97e0a9a84e44eb00271d5cd004b903e12265c09ac09ae03e621400213e05280ecaa3dbd1adc8d6f433e019f85cd886aa030c89d68200a2edd0e088706437a037bc0e200dee07338a18427242ed90da810c9083f85e485dba1391138e920644c7026b884d49e5438241535149c1e2254ca1206542f01c4133cc86f4032483258582aa7e6196eae51432e89d354be45b42196ea6f1491f0974d50f6982a4f501222136c04885540a16e85c88892603cc2a7792b78a928583c2e3743c7212210a9a8529092a048505852092756e4adad82a6ab0805ba0852402a8814a4149e0526078ba7a281e3c076403c803c580f120e8e0787a3c390f1885a90200a19000b422a651707223b808ec04154577011745986aceb055f8283c08ca8451437e21bf50de806f6073ba9f996fb8a7e5566486f4064b01bf80e380e3f03918b805157e11c348592cd696ff0af190a7aad8a0a7c0a2f425c8b79c0f0a8450050788cf85dba39d91cee873d437a01bd80df2072a039901cb80e4c05a3081a82d3d0b0a8ade4773040055ca040c9186e108b426ea1b850dc4867c033f033dc0d4c06aa0273213b5099a044a103d0bb649190cb785dba1971184e061622ab0488490a0b1bc5852092742520b6c9631c1535176c8cb74ec20b70847de865d5907040045db217704c9a867c067b81b000b102d8d42a6a17505aa6285b45478b5dc0c4218ba5a9887e85364876105b043c5a0800848845db2b6640bb085d004a7012a450b6ac50161f8901d137c84de4242233fc08380cfe034901b5925c41535176c85d416a98a16d2e180a8f03172317958a0261142f889be82ec248b55508861a067f89a8d0d4809be426f220d809a0207a0a9a8bb656b6217505aa6285b4547890d45aee062e4310ac8085db21b851b8ca43f433e033fc0c4206f10352019e10c00137a0800848842ec21740129c04a9142da8fbd587e061a1203a993509088c5e467f819f00dc486a40360019f8137c8588068b01070112e9a8e0a9a8cb7432e819b819be2995085d0c5e8200a12250cb88a0f16382b4990a6a053603aa03b981f8e0fce1693a2c980b422c6203e1a22fc5a5a8e2f438c21bd00dec06fe039181bd41ccc0466444f8105515dc96de09fca85c43100265c0c5c918c09bd1f5d0fc11ae01691a16856914b4803eba05bc0f190bb7432e22c9858c42cd41672a15d45a248614030a81f25117e0b374932072885dba197159de2cf24633818d80bcc066407cb222fc0912862816488233909348dfe46ffa114014fe06f606f781c300e3a07380392818780b04ac78456f8265914bc0476145d2cc342280b3ac467c1e040ed888bf046721bf91bfe86f406f781cc80e4a96de598c2c7d0244ab244093484500467a1bf91bfe86f406f78379c0e640725163e040d4517616160912856102ac0157809642cc1163e0b1f40934870646f7837b81cce2cc542de0f1e9661a40d545dca3045196161609128bb7432e215d45950049a546081c110e0a8582437a01bd815be0e76038c0b24d08ba2cac1625a319c0c681962176e865c430a01858935410050912846c0236823780efc0781164a240d50e648e66437a01bd80e5a0e5e02dca16e10caa0b9708d18b4e93e985858200a4088244c1c11591886f4044f81bf8467c10050e088706437a037bc0dfc0dee04672117420ac2a3c0ba0243502f22917423141b520b781d920b781e4209bc84bd025e11388244a1bf91bfc86f4037b01c101c5c1096093505bc1e2f0cb755ca047a9137c867c04bb81b844c9a062e462f240c8186cb1120b781e160a9a8546162b8a16d486a0625031721b85487e867c026726e6865ba1974480ea3ef467f813380d48137a0d4486a4433e033fc55089a0e0abc11c3425901c191bde0e67081aa0d39279233b91fb43e5d12ee09762271054d4693a1a510d2a8696433e019f819fe0680067b81b501a7e06b4035c03718480e06a502ab218b9137c9eb30dd0904b869721a650cf80682037081bb80c5caac118bd0a0f583f05bc0f07045013bf048842a6a1228126c2b2d4292014a4149e0526581f0bb7432e21cc81cfc0bd643208cd695c6a13a0241e2b9403c701e0c0ec80f1603c803c390c8007890200a12251e3c0e8e078723c3d578e88ee02d48a994082aabed437a01c10093491c302a501200116e284d45cb8a7e82ec4385c0e3807360737839d85664864915ac812250cb88ba715e5a40d520800e664733a1bd81bde0df7038481cc40e0c0740024d233590a940480045b829f80958851642e8a148015dc217a0c500cb65512233d861fc16a4176e865c55d421bd01c2e071c03968397c1cec2b32464b0192457660bd655d68399d145e8def053f26ca85d38184015bc0cb642d4233d85cb42edd17ac84ca439a22b7d5a342e9c0e54073214fca168c206a0e774eb921bd80e18071d039701cc0169e8ade056f82e5909940a7e145f06c00b1106a24352219f019fe06d406eb037188ca41e380ec80f0f43c181e241e2c048943c803c781d1c07854787219000a7a2b57464b81924192c2b44437a038fc0e5a0e5f039b039d856b22b6f46f781c180e80ad2a176e865c45d38395c1cce05a305eb240d409900ade0d3ca17e10ce22e5a176e8a2f55388132017ac8e6746f781d00216aad1e0ac22479196d2b5342b081961244a39da0912ab32473b21cf10de80def0382039f80e40049a485a81528141e158a0df22778169f0bb7432e21cc81cfc29f945eb240d419ac8e7742640187415bc5c46176e865c4399039f817ac864c19ad0658432ca42d54dea40d6089a12820910854d465ba48504b662b1a02ec224fc0b900b8f15630a16d0c5c8cee03108155947ec8d6f52f2a65b82ea017340800854d45db232dd50b68a771324217e44c9a867c067b81a141a2e0d2e035601ac00d6a0dd608f5016a80b980b5605ab8ab540c5c8c5e431002ff80c460c2e030d019b009bc86a34352219f819fe0d3606af01ae0480e854202a4214600a3a8509533482899094084b9025e01114103c842302162114855bc0eef55b104014244a104808880e9e52d1874d83cf096a00fe8aad20dc48dc646e3a19f819fe0680069b01a900d7209be426f21535196e8663453ba612824421750127e05c805c7a87c85db232dd0d44264d04df217c4556c865d0677019d848ba9846196ea62a0cc7040045db232dd19ee0685035601ac00da81273154381761172e06760331a98a90b5205bc02d502d5816ae0cde03360901d0bf20bfe0311815080a9084de428c014750d468509433f099a41abc04a0451321114106c04b9040f2108c085884524b33048842a6a9f8465bc1221245a84a9480f040045db2a9e112ce04b403cc01e8009baa9da54df2a0854ab054d465ba32f80cc007884294aa638557028fc517432dd0d4486a4433e033fc0da40dc602ed217654f96317a0df491474f2f0bb64ecaa35b90d7086b9433e033fc0d0006d4120081a901b8e264a0bc906220c5d054d55250a9190f1085290ecaa35b90d70867c067f833dd4c6415350f1a904f4294921482a6a32dd547c8529090a017690bb2a6d75363054d45db29d380c5c8c5e551421b410da49214433e033fc0a4c0d8f06cb01b501bac06a414f00a7d50b4405e442e7270a865ba17690bb2866e2dd504014244a2edd4f2e0659465b21055192c055902ae01580216a970403a021d051bde0df607338383817ac849a456f017e1090004b9028a01375132e14860910854d42450245c091829b642948149853b4274e03172317953ea05da45c78f178399039f8206a43360dec1cba08008bb6436821b4523b6067c033f034981b1e0d96036a037581a7e05a214f001791209685fd02ff0100811fe16d2176c8cb742ee030bc53a4198e4c141b420d4486a4433e033fc1bac06d206e30a034317432dd4e9c286f020022ed94e9c05cd0317231790bb2862502f881b410da4867c067f81a801b1e06a402d1013754774842a134d0bb65368817910c5c910f0da90cb7490a017690bb285c813792a16d0cf8067620b70bb6465ba1788178c0c5f0318018c40c640c660330819880ec40efe03c003d3c0fcc07f103ff03ffc0bba0bbf032f032fc5320a5260a9a854e1274818b94adc317a5294294c078faa4254c0c10010d2a06a40487a2439137c84de420e225782442349c0da048220a9aa95c14b8041111a5ca951033e0349c0d440d6706b701b844786890f44df21559206489ae0800a966467f833f80d2a06a40487a243909bc847044af048842a6a1ae00da40dc602ed218b918bc893f12b705568244248cd19ee8cfe433e033fc0da0069802ed2249d171e1fda1a5c867c0351026f949fe137a0a9a85291e3f05bc1e3f0f6754a28f1f8200a43705dbc1535524285240527014a00fb287d142de0a424526c8c2602e601fe90b520508521b05d94368219f01a5c0d960822224d80c800508525505624324829f866b4309816fe05b251dd29e5c240c857004778a124d414a41814be05080613016f05212a45616fc05a102ba855dc50dca86d515b04884493a34b90cf806d002ecaa4290b520b7f0f5128bf8427057482e607fa82e7011e91dd4430c200412210a9a848a0284016a40b7828f442af0470d0e088706437a037bc0e200dee0733841cc5122a37a184c0a5f05bf87a880feca8bf05c781fe92da005cc11cda816d0c5ca3ba433e0189808f806b50a910400448722bfd10ac857e3e6809c7543283df90f94899703eca14e808f8051d42a1843782ab430983b4c1005141e08cf44672227c116e10560912903543992399d0de80def037f01c1848f688be0935288a091304232d7f05a1145d8a2b550da16160802857605770105515be05864391a1c910de806f6038201cb82386103e4b3f040145dba16150e4687254393239390de80def037c837d80e08070d0399039f81bfe073d07138470c3e6810b504672271d0cb4842d030204da852f8791829687d88200a2edd229e89c742628131086d41734331c1c8d0e4a86f406f781c101bfe049a48e1a6968ec2079d85dba197118ce06340cb306f14f0d24e94d050cb7436821b491b4c867c067f81a000da806e906e38414c194e8ce70c5d05a14f470723472721bd01bec0de703990389d432c9d34331c1005176e850808a7a271d135c04d62aa50e7653b8873d828309f7865ba198d1bac86ec433e033fc0dc206d608ba0993418bca57549e50484428c85568244a1c100e1004ac09350c9604d70a1010de80e760657a15640ab805614f990489438201c780934854a0a470710471321bd00df20e7e039e842d4657c2edd0cb885ea0633818d0199e0ec603c081ed11efe87d2432ca28380a7a04c30ce0a279d3e142edd17ac87f422990bb64316a17e862f41c410e2286f4037b038d80e3a0a174f5527df43692369919fe0680034a83478121e893708c70cb742ed217650b90487608028bb7456702b3c0fba07ed07ef01fc808220bce07af230980a9a865c45bf8297c0b0887234393239390de806f906fb01c341cfc073d0713842d4196c865a4637019000c7a0f9e466b211c40a700a264324812e48b9424fc244249a6091085da4936a24f80d2a8463467f868e82a6a29380a503e5e0bd818b60b9c6a360e468726437a01be41cfc073d4db705a008c517040a47066e245b048842312118d4e3a893e421d04a5045309b54242c39d91cee86f4037b01c501c5c9b2e175e8556466f85c98244232dd425686d4436b29e310cf80cff036801a600dd805da42e701734932c2e3c2ed414f40986145a121c926d04a7092782de011f1370c15d42c2c22fc2334100509128442022203a5d0ea0874d45070130c0a7a69d61bdc91304f2906f434ed0bb746f3a1be90de80df6073b01cd44de832da0da886d6433e033fc0da006982da50bb642fd1319820022ed912ce04b502029091825305568354a1aa90cf8067e0368a777861b0670839605a382eca17393ba424dc487c17650bb485cd24d306f4037c8379c1c4c481a0bfa05fe0b690c363d0f06fe46ffa1bd01bde0de7039901c48f9a448585db4188815cc2cbe0cb88710438921bd01bde0e7e0390042d51dc432dd0d780d8f06cb01b501bac05a209398198d0b9a9c224e785b42176c8cb7462f218b90cdc0c2f0336017690bc886d242fe833fd39ec32dd0cba061a0b6c0c5e837486528370a371d0cf8068006d3017650b9a05ce24d304004244232dd0b9a16ea4331a49a5127c06ec433e033fc0d060cfe24c5271702ed25b400da086d24317219f019fe06d406bf270b820021221088c0937040f2213c242c9c080bb286d04369236990cf80cff034001b501afc0dc70317246cc838417f80bfa16ca196e8ce70310816c916ce88f70ae90bb6465ba17340b9c25b00b7e02bf915fe8c5e4317217f80be0066e4da310a90e81063e063fa3b186eb25e485db2976d0cf806e10374031790c5c86544653a2f7c0bfa9b460a9a8cb746eb05705151c198e121ca4eb4693a1a550b9c05cd4b5d10b5032d232d918fc9b4e196e865d4be5041a103d0da624ab0bb74f9697b185db232dd0bc8a4f2436a219d8b574273c4efc1d0066b432dd4b72269e52d9819f04d1604635326831790c5c8618030d0163849e486760bb10aee022e9039830c018688c742e3cb7541001176c86e146e3219f019fe0cf7036a01a901afc25e6026f299880bc884d00300820790ad440c23d18317a0c8a19e218bc9de60b2105ca094704004244233dc1a5c122812d98118d4d2a118a117c233a3d94088f22cf06d4433e068d865ba198d0c388dd6433e0db7887186c58370a37190cf80cff067b81a90137ca49609bd24074cf5048842a6a371d2e188680035c836984cd4155a0910854d435c036780da40556520d05d8865ba198d0910854d465ba33b80cec05564b87224fc2ec410010910893704730118c103c845a085906e146e3219f019fe0cf70352035f9304c12210a9a8bb6465ba31790c5c85f112baa26f90cec0cee03522176119fe9072176c86a203708137917fc18ba0a9a8cb7432e832f84c540c5e4370a1b891b8c867c033f033fc19ee0d2e035001ad40d8006c506c7836580da80dce06eb034d80d4811a204df213794832854e496b054d45db232dd185e0cde0337017910da886d5436b236bd0cf8067e067f81a080d3406a206b701ad80d30068104df213792344249f0aad0cb751a50981d0c389d950310836dd47e8198e375aa60109bd0bb642f2290fc0da88c5e433e25b1820022ed9097c0be608c4081e8244a11780a98049a453f856292e285d98368a8d206d3419f80db818720910854d465ba19b819be0c5e46e3a5bf10d0006b906d308f102ab48e8c200419f8367412210a9a8cb74331a48b50cec0cef049f842e83174375809108cb742ed217654b94066352e7126985db236dc0dc206e80b7f0c5e8254819b4480e91620ca90cb7433b019d00c5c917b194f0cb742e68173824d296fc033e031791b6e5e0e176e865c4633818d45a7c1b414b544852206a16160cec313a0b92867c0d9b068d484911f886db861c835f235f90cf80cff093481b482ed419f019ee48a20912865c429b01f0d0f7091bc4282095e10de81c5a176e8e5607330168c17ac8c7e169f048943c321e150a082578437a01c5813cc8ab712c2027f909b2870e470f2387d0dec0def037c81c140e1407034af50489438c21c650e3486f606f781be40e0a0702070b01269090212b20e1a0e2f026c89fe85db217c4185e09be5200a19f0351416f03c141001176c8cb743370959112ce07a604df2198d47e81a8a176c8cb752a0013790d4486a3435221a950cf8067e067f81a0019ee0d2e035301b781bac06aa036e01b480d2c066342ee82efc1e3e91ce020021535103ca54308222151824c6313a171e252044bb061c8200212210a9a8bb6465ba2ff809ec251c04df21a890d46867c033f034b80d4006a6036001b140dbc0dd6035501b70189c866342ee894802088854402548253c134c88574a31048845c7824f8479a1872176c85f112792945878fc1661162c2c3e080084885277893fc124e8b8f024e894080c3889761283a10a83d2084844b5986b582002207919ee867c069391d0836e219f80d2892fa08008d2e4697a1a610cf8067e067f8349c0d6c0cfe0f480207908384742176c91aa196f0cff0dad04884254812980b78090e508685d9820021535176c86e14371237191b8e867c033f033fc0d000cf70693034b80d4006b5036001b141b1e0d96036a037381bac0691069b01a540d480da604df21379209e096712428924848e6249f525da2efc1e3ea4be42a301510239c269a09108927424e91d08244249a5095292ce08e8881e425e91dc924fa17500800848842a6a2ed9196e86634934a2e380a8c054404a781298161e05a2125021770134c885702cc246490aa0bb68200212210bb084a90493a7a40103c841c041b04a082002118d08c4883647610400424422ed908140760020182458091c1d8902f2212f408e811d00e8d054d465ba32fc0cea0cef054782a380a8a05d95239a4788467216152290470e176ca46d02f22180409a091ba080084884234811a809083b1e0b78919a08008bb642ee02699101e085702152465847f816882db412210a9084a911e32168816ee0c8e0b6d0400424421535176c8967090a017910bb086d4436aa1b591b5e8b8f033e019f819fe068203510359c1adc069d034c01a0409bc85564493a7acc103c8428021504aa820022ed90dc28dc6433e033fc0da806a402f22259c4df412210a9a8bb6430c031790dc286e246e32371d0cf8067e067f81a000d8006b4036181a900d72058804df2155917cc04bd02c82127829e41ae00aac893f0b93048842a6a2ed9196e85e4490a030bc18bc86e146e3a19f00d000d2e035c8155919be0a7708ac05d882a6a32dd0d700dc602ab2337862f42ed9196e86d406eb0198d3b2a9f5f435c217c419fe06a4137d0bb64849a3c3833e0dd6830d02e3818bc9de63b330bb6465ba4850209e23d702f22186018bc9f5f0370a1b891b8c867c033f033fc0d800dd6036181a900b10066344df22e3817cc2c7a196e86d4436b219f019fe0d6e037081bb03b2a12a218bd09be427521a9109cc8cff027a0371831741221475e04a90bb3054d4351035b81b6e06e104df2155918bc84e90c391f180bb3057617ad056242a00cd686fb23b1885a832d918fc063d0f670bd68214081e836821b491b4c867c067f81a000dbc06a406e3813790c5c84f6189d08663753070646f78399c3d225d9e143e8510420e04c082002153512be234d51b7a86c1186e0a5f052f014b41ece87d143eca7d2446f810444697234bd0d30867c033f033fc0d440d6706b701ac419fc1b9d42ab27bdc3d66207a0a9a8b9f0f7aa1ac10d62867c033f01a881adc067d02ab248cc44ea8a3e46ac867c067b834b80d6023674f7a814b43ecc15352088a36111a5015590a708d3a0a9a853a02ab21ae119fe06a4052f829781ece87d1425d1b9d82a6a35b81b6e06e102ab231790c388a6f052f07d1916a88cc84686498e1ade86b9433f01a000db80dc7030e0c5e82a6a1b410da28da646d3a19f00cfc06800341034b80db80dc7035d0411118bc8556429d061c82442129009140b9f1184a8c790da086d146d3219f00cfc0680067b81b701b8e0c5e430e230981ece923345db054d42ec217252e18170e43672367d18bc867c0613019f80d000cf707b3a1a8c1ade06dd0919815590c3884e9137d12634368236990cf80680067b81a700d600dc70f7a818b90fb2862603e52498d0da28da6433f01a000db80dc7062f2187109d00506117008bb445ba3d9e0a9a86d246d32369d19fe0680034101a901b8e06ba04df2317909d2155a24660f675156818800c4c07ca50b2a4c310e2089ce437a071490d8230b8186e0f7e4f5d08894454e0f67450708ac40b98048942a6a816d0cf80d2e035804111126c0b8f02ec236991b4e868003410371c0d74176703172155909348626053701f2942ca8a97218304a405cf881700d3804894bb605d9c093499b4422916f28244289a909140b9f1150248cd40b833de0a9aa0624200289d4451e86a24351a1a910cf8067e067f833dc1abc06b4035c020793d666f4a080084de44df28a110cf80cf7040f27acd0d68867e0368926382002349c1ace06e1029e27acc0c5c850d040f218980908867d423c819f80d42269a08f00455025521a710cf80d2703510359c090889be4286853c82002889944ac1044469721a610cf80cff069381a881ace0cfe029e248cc09bc89be428687acc0908842a103d048842a6a2e3c09380538024f0892c447e86a4467f81b48931c10d424668cf7433e035d80d8406d00370815b4163e85d842ca062e826f226f9445e867c111b088a90c4c062e42de16d0820021008085404c24242234fd0cfc1a5208008d3e036101b400dc2875a0d4006b004d3211f028e481882a6c1225184c060e081aa3d9d0e648e664733a1cd10e6a86f4037b037bc0df20df6037f01c580e380e3f06fb81c380e300706038a81d001c6e06fa085a8874514dc21fe425201269141e19b442280158909e289f6139f04014244a1535141e056250f304111126c0538024d21f450a940956054b8255c0c800a17026c0273c119c8a2e48df8160010bc105609128d2e434c219f019fe06a20370833f80c5c92330313026f90f9484b9054b85a7c4f3417610c5c84c242ca0107858fc12250a9a85564886235b90d7086b944cb819f019fe0680067b834b80d480dc70919818b9137c86200313012e40f94850410da04111126c049a454b811784ff41225094810aa093511570801054d5095212b812bc095f025802a9843280c5e4370a19f01a5c21a243b01d9a820028679102c081742c1219a43b281e600f40468a0800a160477383ed8080c0409200b0788020022ed942ea840e04b3812d41d1e076503d001e98080a0bbe08d1234b90cf8068a0354835d80d8406d00370827580c5a88970312054b00b22859242ca0856c5d74100142cc8755077383f581fbe04060204840150cf806c20370876650c5a86242a590f1f42c109c74eb00265c146e1f660cf834ba0f10857a0ad4207a429885d603c6a15a857b056d90a8831790dc4867e03618763509cc17910c0006010b6d213942002122110fe044142872144424422ed9196e85c102e10170c417a2eba0e8c84e6176c9d8d436121b113b4e867c0340017b4401a86f00ce10ec702442249d1a5c8698434ca72ed0cf80cff034101b841bbc06d6037716078bc28bb68200212213dc49f58108521030081a046902350247c0920054d5088a15440b78210c05db217690da29dc44f5f245910cfc05ed06ef86709086016f0090c85da48ac869585c707af8931c10010910854d45db28329122c0917024602e3c41c4840e04b3812d8080a0bbe02f0876110da286d246d327af90cfc0cff0340029dc1b6c0dc710768c5e843b090f8327083a40af0183608e231de0a9a852903061d7e823e048686fb0383824d411c450f483183b08a0de4303116482a6a2ed93b089e8e0ee227af922c885ee02f68305814ee76f60e089aa6437a02b780e46072d072f839d835121612400420c547db03f583ef2498e09108bb6465ba82dd0b8205c303d00413d22c886d14ee2219f80bdc06c3163d0400424422ed9196ea07844b3812d0096a0e8f03cc01014177c05e10ec221b410da286d246d327af90cf8067e067f81a000cba0b8e069701a701b1e0d9606e7034580d540d77036181a901b6c0d1e06e38552d124e9e87062f22e7c40fc064e0306a16f441021e8502c8a16580b445be20a9a8a4e3f970438057b8225c2c9415350a5209b74306021bc112e7a1a0910854d465ba80c50a60053102990299c0ea40ea703b901f841f8c07e5103281eb10a521f5f48491f5c82a6a8179149c0556435d21a081b4e498e1f4ca05a40b1067c03681263830304590931c81540f84862640a5054902828269d027418b51b8e868006d3126382a6a2ed924c686d146d3a771122c8867e034102f780d5406ba04eb076551ede852803e62130c0a7a04e1438821c490de80def0382039f80e4010b508e18562824421535176c8cb7500907a383b0886d04368a771122c89ebe433e019f80bb805ee02f681818182c065d05c7034b80d3806c30edea552d124e8b1e42a704afc0b2c5bca08008488443f01104400e498e196e86c506eb0198d0c480b9e0b350bb64ee227af90bb80b8e2b4904004244214903fde8816040b821fc08820491024907fd814be3a5a3fe28b8e0ec6a1b0d3b0e769e3dac11743d9f1fc00fe607d710cf80d2e034e01a800d6006d406e707f7c3fbc879807d327d7c0a581eb20a5a3eba0910892745cf876111b4c868006e3831790c5a86260312018883fa0852d1e5d105308ba0323814be6a720a5a1f520800848842a6a2ed9096804b603cc01e80124e8544023c8a368200212210a9a8a5f052f07eb1081c079803d001e593eb89d84433e0369d3d7c8d2e0341014e4124e86ba3ce71fa20fae27dd10cf80606067b81b503ec207b103d61e8a820021535176c8cb74563815900aca0fb607eb01018081207ce4fbc86f053efc8b8e02ea07b610c48152c4331a151008f20dd646eba19f00cfc068a06b701b080d3a055642c8212a914de0454112f1d9942ec21b09173e067c200b06d14f5f219f8171c06c33b33054d45db27d710cf80cf7036a07d840f6207ac07ab276113d1c1ebe4ee224591171c0539031c817b8edec48cc3eba9d9548ba10d8890a1f5986b701b403b2a104f3b090bb6465ba1788178c06300318818c80cc2066203b003bf80bba0bbf065f87bc4f9cc10010a9a8b8f029c011c40a2086ae46afa19f019fe0cf70358034dc3dee04a04224881e8f5d012213e00848a05c79f298200a2edd0a0a04e444e3a135409a8554a0e649777437a033d8d3bc15350b9805bc0931a5b400da086d2462f219f019fe0d9606db02d9d0c1a847c029487c583ecc1b413d682d9e0a30048842a6a16f024c696d0036821b491b4e862d433e033fc0d040626067b81ad40d2a06ba02a4048cc0aac849c121f12634368219f01a5c0d96082222e7c0b78047a16cf099e047b051d823c851c871b01c78142c148a0910854d42df02958194c86e84374a19f019fe0d2e0369017650bb48b9f05c789278244232dd3d2485c105c703c7c1d8e074603c401e28f5fc18b525382cbe196e86d4436b219f019fe06e103761daa8f548c5e832e21cf80e825e623d922ede111c118e1bce86fa4eb5a43550de80df6033d0323c1cec07352eaf1d844f578cb7836283758375c2cbe0b980b7602b887a8d0b6486d0433e0d9684bb012f029e4149414de155a0da08da6433e01a001bac0dc73b5506e14ddfa19f00c480b9e0362859a85bb123f85dba379d1bdc86fa437a037bc1bec0e7603a001cd4216a1e91032d275ad196c8c8f2ead05783d11102e176f099e026685488f4587710ec2477982c8c182822c8761220a8562e0f047a0a252815360ada164a0910848a0eba08978ecf218183be81e7443c5079ec14be1e12182c0f1f0ee20413c1d8e074603c41b9c878f9e7082a2055682a6a12e8d7147961181c0c1703048771508008bb6456381d541dce0fb607eb076650d8486c3433e019f80da206e202ec217690c5a8b9e032898a58988210010910854d45db232dd0da086d14369236991b4e867c033f033fc0d000682067b81a141a5c069c035001a981b1e0d9606e7037581a2c06aa03618377c0d100d1e06e381ae83b1a1d990316a76543b88862603120188817ae0c1602f702f7809cc0b1e42c922c380b2c059405938198d2dc2854e053b829d83c2a84040f082249d0b7404aa42d1016c908fc323a080088974ca0a1189101e21de08008488420202238124e84a402d101e0c0f1c0790074703c781e2c076403c2a1e11141c6b6208028bb7456702b3c1ebc87c543eaa16113ac08e4e46fb0e27820021535176c85510ef2a100c08080406078f8771515ae0c1602f681e20edec45bc371476a10cfc0d16035501b0c1bae0ddf0ec6876641e3e048845db232dd3b8a85ee02f682f780b248b1e433802c3826208da643400371c0c5a86240331a299c122e09d602300897898822ed90da08da6433e01a000da80dc73b411db7058f21b0d0cfc06d108279b74865ba2c382c529b9c433e01b451b4c8dd6033f01a001bbe0dc7033806eb8316c4248829c1b4498842ed90d8486c3433e019f80da806e202f221888316c31791b8e868006d31310877f1044820022ed9158e0565163d048842a6a32dd0a6205320aad0400458f220dc2c8c10010910887e0220859184cf813382a4430580cfc06e218bd1bc142dd07579373892630f0506b0146d048846af035dc0d8606e606ef815b40ce0859248ca8c77822a0462821d09b78395039f80b4610b505a7232d92a9c1cba0cb88de746f721bd01bde0e7603a003359216a69ce3abe1c4633cc050535d106f60e3b040045db270ac38ce1cbb0ea58717512cc0967025a012d4096c0799079b81e840f480f4e020282ef8e5cc1535196e8524054f015443a3c11450e13a41e10a540a4f0370a1b890cf8067e034e01b141bac06f1036c01b983a68171a0cc70400424422ed9196e865d031202e780cf085d845c7831d8124e9bc4040f219140b5c05ac02f2212a929100ad7025f0be7820022ed912ce04b4025a812d80f3207a103d203d38080a040805df02ddc24c61c4c0244232dd124e8b9f02ec22e3816ec1cda0797273ad09ba9cf80331a37590cf80d0e034681b8408748c5e422a01638230c18900c5c86e146e3219f019fe069c037881a200cf0843a42d701150255432dd0f229cc24613019f01aac0dd60378841dc0cc68794431201414134e067844e3a1908cf341535196e85260292811f80f2287964613073380cc6862403231bba86eb2375d0cf8067e037081ac420640a3e479321908098619e6229f0690035701ac80dca08e7052ba18e8289434b9385272d609b807914b8d02ddce57432dd1a5c8699433e01a080dc206ee375f048842a6a297c392a862405cf018b90bb086e145c7819f01a5c0d5603788249d151e067844f7819080f2885050613067980c8c1ae81e5d0cb74331a37591bae867c033f01a400d5c0d6706b701b840dca06c60317240c818bc8626079321e512a9a05cc02ec22e3c2a588b16031d0309838ec853c4288a498c473c12210a9a8556450f8253c0a88079642cc23cb90986057004d38138533cc8c9635050cb7435121a910cf80cff06eb037180c5c8c5e431212a2824422ed9228a1c27483c21b850cf80d2e034e01a800d8a06f10e20817910c441c4b0493a2e3c98841535176c8b9f02ec22e38377e8a8f0de2019e10c0043fe0910854d45db21770385c092745cf81761171c1bbf431202a3c37880678487fa19180b5c09a6445704aa85c781761173c709a0da89bb6433e01868858470942e346efe0800848842a6a2ed9196e865d031202e78376c062e42ec21b850dc48dc646e3a2e3c0cf8067e067f81a001a5c069c036281bc40d0806b4036c01b980d100d66035c8249d151e06784de20207937f88618058b0179117fe2cbe37f4126337ed0bb643218179115ae6f2e0800854d45db26fad083c064603228179112fe0a570de7055682a6a6f840aac864505db2179115ae0be74de721438ded42ed90c8a05e4456b82f9d18ec850c05bb016b80b5804aa4597a1150162e043c107d054d42ab214f108e4144618ec053c44bf0be782a6a1940193c055645f3a25fc12fc14f2080084550b828b3682eca2e78b56432dd376c0663483c2443c6eb418b90cf086e1433e06f1865ba1b510dac867c067f81b840dd8062e431206638200226f909b884260437081e8200226f909bc84d004cf8207909783e5e246609be492a012f429e448cc4df41001196e86060a2d86dd122e88608060b01b510dac867c067f81aa41aec06c203708353c0dd81b810c34a18900c52066345c7058a4274094c60b23054d465ba30dc0c5a86260312013980cc68b8e053b0176109d88896257f0bb6465ba6a310c4006260312018880c5219410b56216e836881a9242f7017b4314a867c036104e81171c152c42ea0198d1bae867e034e81a840d6218a9452f81005176e9b3544b7025bc09700f3603d181e940f50079544e3267990a100642098603cbd35cc1e0e08008cb74829a1b510dac867c067f81b080dd8066345c704fb52c5213a0441b95808200a2ed9176e8cb7432706a4917ae05ee05ef017b4314a867c068701aa40d8413a045c7054b10ba8066342520375d0dd886ed433f033fc0d000686034e81a840d620d97067f01b240d5005a20273062a514be1af4456702b3c0fba07ed07ef01fc80f8a8584428401c8d0e4c8e4e437a01be41bec0e7e039e8389c216a09c7432d2269c0c840f164d7307d58d792498c3b242edd0cb89ae74613818580cd00669075f850e108a45512134e271e0a106b860800854d42a202938d4b429bc4eb46b7d0b783a3a35a61263020026ac4103c9aa703c706b2c35aa99c90f7104894cdb8785820022edd0cb886340ce0a16f035621aa7103d04004200a6ac4103c84160d5386afd0f7087c34bc9a117021565c5608029abb020aa11703c342edd1bce86fa486aa1bd01bec0710039a8271d0c082f5a08008402022a82b9c08fa043d0216216d90954851a09a3044a13af0bb7438221c191c1c86f406f7837d81cec0e6703a098a88200215350a48052d07aba151008f2051e4255210a026942ed90bc8860d436a219f036cc16f02ecc69c80bb08b9f2fdd0ba7063f032d90cb28cf605b702e58d3cc2edd0e208e27437a037d80e640e4e05eb22b782c2431f82d2c2a5ccdac18f41cec32da09c8921813bf063d196d0bb6465ba2e38335018690d2e05ab50cc685d406eb2375d0ddc99ac433e019f80d0406e1036301a640c5a85ec094594888200210050a9a8bb6467302e780bb2952842dd01290151e19ac4229022b808aa19b2433e033dc0de2081e433c210580c840bf602f222f5c346607ba03a683b581e4e07be03d4a3dfc0f7a07b803daa553414be10d50cf310558d0803d981d2e076907af01ed00f2407b203d68283c34468abe085aa66010e828df61c1d0489432e26860093499b4437f237fd0de80def073f01cf0d08c19710e088e0e437a037d81cec07410b5a0cae8aa68100509128bb74cfe867cd159c0acf075781dd80fba07ed02c221c8d0e4a86f406f781c101bfe66d608028bb744b7025bc1e6c07a303d281ea009c48a5f33cd04894cf206739125c092f03bf01e040ed88a5f0cf30271d134e06461dbf07104b8f0e268200a122508880ebf076303a7914be19d7080f237fd2eaa8def026a921085dba15840ab0065a473b21bd01c5e0732083c89f7852f86704339019c747e385e3c3e1c16f03c742edd0cb899b84613818500c2c5512176e865c4633855811f2c8659426a01cf52058271e091297670bb6012692386045008c90bb6436c81b840c5a85ec058b14fc8ba124a840dc2867c2611054d465ba30dc0c5a86e14b8ca19f00ba80dd60a942198d151e040045db230dc0c5a86e14371237190cf8067e067f833dc1a5c069c035301b140de206aa06db04ba90cf088ae022a82fd809cc081e4a7b2112817bc275e176c97d70c7da5eb81ebe99410cb2861a432ec867c2fd70488465ba34b80d3806c506eb065a00cc68b8e02ec25358173e13084447892785cf04ba908a854a20800848842a6a2ed90da086d146d32552d0cf8067e034002e7819ee0d2e036281b501bac06f1069b034781b8e062d42f604b810bc894e8445381150250a0bf6058b02079124e8463433c220bc987c10010910854d45db232dd0c48062203148646d0da086d146d3219f00cfc0680067b834b80d3806d406eb01b0c1bbe0d1e06e3817910cc692d845c702238250a088f0b70a207908c48927495f81538084a12aa176c8cb74c83817910bdc05ed0c52a19f00d1a06c2037085cc5171c0b8f0a962198d08a80461494d82238967c1b510daa86d6433e019f819fe069d036301a600dd817990b93172b8244212250a9a8cb74c43218980c48062203148633c1ebe87f407df045d1238606d4436b219f019fe0d6e036801a600dd8066349882172019be09274252012692ddc0a7f023221bf90e008f17437a01be40a520e7e039081559216a05420ac50bb6465ba62ed0da886d6433e033fc1aec06c2036801bb00cc68b8e02ec24e812c5212bf42f701645089215b6176c917402f221ec80f5a07aa42f7017b4238618a00c52a19f00d8406e10b98a2e3c257e05d942de078485eb242d40c94196a196e8dd609cf0198d171c4fb6196e865c436821b451b4c867c033f01a001bac06c306ef8371c0cc692d8466b82e38088a16e14232229b80dfc8700437a01be41cfc07212e29054d45db2615c30b698734368236992a96867c034001a980da80dc70272845d00c5a87aa42f602a38864c122130d2117403d525fb909140b9f045704abc2e8a17620da886d5436b219f00cfc0cff0370860e50d3a06c6037901a600dd818450c5b0f5f48ba21b510cf85dfe13ce1836436a21b550dac867c033f033fc0da006e1034e81b180de406980376018b5307297b0424421535196e861a0331a2e7825d485d845c785221124e8a8f2ef117ba42eca2e78b56c45d00f6407ad07afa470c16fe0401424421535176c97ed433e0345c1a5c069c0362837580de2180446d32552d0d000b9e06e3818b50bd812e042f2217e417ec067844a781514115e8f5742118603008c8889f020aa37b9226044ba176e86fe46ffa1bd01bde0732073f01cf089fc122109128cb74bf721290173e049a42ec25cad08a00b8e04a7811910cc686fe46ffa19e10de80def0321039f80e78433e0b9854a2176c86d0036c81b840c5a85ec030d0179117ee05cc0244232dd0bb0952842eca5d09162c094f0597a53f00d8c96d10cc7054d45db232dd095c05500553046891a5c8d2f434c21a650cf8067e067f81a080dc20dde037901b580ddc117407afa581d0c34061803148198d0bc88b9e263306d00bdb85da82f614e885db232dd1b6e06e10316a17b0bc1c19285eb42ed92ef832de22e89782036a21b591b5e867c067f81a080d1a06980340978085dba19710e468726437a01be40e640e7e039e85e605eb45e5424443359216a0c8f0cb504540940892785dba2f592c5c97590e650489432e214d40a6c07ad4bb605afd09a809c7493c89f783050303c2f2419b830e445d1226448a22eb8118a176c8cb74368036dc0dc2062d42f6177082d60678832e21cc91cce86f406f7839d80e805dbe28821872216a0cd64324065a86ffa5d552c988def04d7921085dba1c110e0c96e8437a037bc0e200e6702722271d098a41d2250a118e0e0896e8437a01350847432d918fc2f5a176e86fe46ffa1bd01bde0732038905c3c5eb41971138e8710437a038bc1cfc09fe42a60cd685c704c21221e054d45db232dd0c5a952842f602c580bc8928c45fb01b191b1c867e03400375c1bcc12930cc70bb64b14818b5163c862202f705e4865ba1761171c0663431212ea834681b080da00461444784abd0c440629257f06f4037c839f80e7a433e171c4c420bb28b9e05cf96fc825e85e4860f158b866b242d40a98158a0bf086f61cdd04c509c906cd0368170683712371d0cfc06800367036980b92176210ac12aa0e3c8e3e437a01bd81c7e0e7f217710870c39045e238106e14b68219f0934c1bd038f4153508f404aa45b3a151064742e78331c11e8255415350c4a0a8e09f30489422801fd01f7c126a09109257196f0401438221c190de80def0388037b8aa9c2ed9185e15ff18bd05da42eca17340a9a952c4257122e865ba1b852da0867c05c703758331c46882ecc19f86ebc1b851b8e867c0340034b81b4c11a20bb50b8f245b0b8e030d0176922b6315e08fa12aa176c8b9e033c22ffc59b45ad916fe55820a9a855508d125abc317417650bb485cd2a59169e05bf95fe831e8cd6833e0d27823e019f01a4e121a221e34ba21c617662a9605d942ed22e7ca9641535176c855508d1218b50c5c869842f6033fc0dac179208a0126a08028489432e217000b8805c5033501d700f4207e107eb81ff80cca06660b35a1c410e228e264b0a21bd00dec06f906f381c501c5e0739039d038b80e7a0415444f8131008cc846442b081560156e09df44e7a1684176e86280b19a17942c8a85f6062782df8195e89fe44d3864d8200a1535176e84e444e3a562c213e84c404cb826b80c06060503e4210551f5e850002a181bd50dec072902ce01fe10b3c062603fa258940c5a86e1433e01a981aac570a080286fe46ffa1bd01bde0de7038915538200a2edd0bca04c5081581391082a8712471325851113e0def037c817d81bfe073d02322158465b418a00e229614437b01ce030f42edd213e0bd642722423039941b400dc205d842ca062d82a6a2ed9185c0618030d0585009c889c74ac58427d132e09ae03e4217e41f5e850002a195ca8200a1c410e228712437a01bd81bde0de70717037fc082a889f0262155085db232dd0c5a862403110198d2a5805e442f686708200a12250a9a8bb7432e25658082a8de7437aa37b90de806f606f781bf80e200723073b01ca41cbc0731072781391138e958b084fa130c132e09ae03020180c0c0a10d5432d219650a6007e203f301254199c07c343e6a3e9d0ac2050002a181494119c859d07df216242b4e159b2b6f05e448d701b550dac867e067f8355c1a9e04e513df0cb74353035581bac04e50331a18944f7c1894331c16210cf81b020a9a8ba702e9016700f1287e044af816f008f8062602eca1b412a96867c032301ac028f42e5c0b3805cc0fc10bb6436821b450cf8067e036a01b0c0bc886180b230ba702d081611174c05a416df0489432e2227c098804e44388a56210dec0534029b038b84efc1391138e84d5213f0401438821c490de80def06f381c101bfe558e20a68609036a219f01aec06c202b68b1e82c8a45bc368c379d1bdc86fa437a037bc1bec0e7603a001cd4ab641b5121c6176a176e865c486aa42d40c940648065b22f590c78335a082a91c3044f84648200a2edd0cb88c67031a03dfd0cb28e76439ea1bd00df20de70713046d020ac1055131e2f5a13cc8ab708c906f61cef0505050707b5865ba1b411b4c867c0340037581b8e4a8e080094830a89a229c08a8152845cf016542a5814d646eb21bb10ddc867c067f81a080d1a06c2067f01a64103c9285058fa1064231c1221196e8b8e05c79237824422ed90bb08b8f0493a34b91a5e8698433e019f819fe06d9037081b180dac062d4829817b0162c060d45fb8b2f82a6a2ed9196e85080a6285359171c0b8f0331a2e780bb294e442f602c5829d0867c036c853f1151c054503e4a1f610a584c32176c94f645fb853bd165e92c01a5f0bb642f2218350daa8c9f033f01bc833c42ed917ee0bf60a44219e11b1c86801bcd0bb6436281b5025162cbe0910862d4370a19f01a5c06f10493a22b8129e07c9433c2297c261806460fb1040045db232dd0bb08b9e02ca8198d0c34062d4371219f81aee06c3058f216450bdc08370adb04004200a1221176c8dd646eba1bb10dda86ee433e019f819fe0680034101a681aec06c2037081a301aae06c6067f01b580d5006990316a17b0186e05e443df2139414be05fc05fb852200bb08b9f02ca8249d292284230201011580f929492422285100082a84c408a7a48608de415b458fc10010a9a881e4457a112413de8b1f42a70107425041221171e0b160493a12a0597c10010802848845db232dd0c4c06220312018a4165c059603e4a17610a0a0b8e05c78198d1bac86ec4377219f019fe06820361033f80dac069902f22249d0bdc0455052f81641103c8445020b011280f7c9440093e041585db2303c0c1405e4436a21b550dac867c033f033fc0da006e1036301bb028948624031493dd865ba18b50c34066345cf01761162c05d942bd0b2f8337131086f3a1bd50de806f6038b01c6009e28aae09fd0460028401fd5281886d04368a36990cf8067e0340034b80d3806c5036a037580d860ddf06e38297c284612e00c5b048842a6a2ed9196e86260311018900c5207c942f22198d0bdc05ed05c7019c1163c854e053b81650124e930c0255211f83ec412210a9a8cb749c7a18980c440624031481f2527ba13cf09f6a2e38171e066346eb2375d0ddc867c033f01a080d84069d034c84afc124e8a5f098601f610a88047e09550cb742ec22e7c0b280591436121b0d0d88867c033f01a001a5c0dd6036d01bc02524198e176c8cb74305017910da886d6433e033fc0d8406ec0331a2e380bb48af627410488465ba4ef90da886d6433e033fc0d8406d906ef01bb00cc68b8e02ec21769257e849e2515048842a6a2ed9196e85e442f7017b414be130c03ec24e790cf806c209d022e38171e0b170331a4afc1bae86ee42eca19f80d04069d036301a640b30892742a212e182ec2165058f41221196e8d2e06eb0198d171c05d845cf81650124e8b1e424f01b110ce086800de1048845db232dd266884450957a4a85093c0896049b024f808920b9e03df217690b7413710331a18680c5a86e14371219f00cfc06d406ef819c10bda05e44607936686eb2375d0dd8867c033f033fc0dc206c6036b018b50b184a320800848942a6a2ed90c34062d4370a1b891b8c867c033f033fc19ee06850353035580d6006d406ef81a201b6c081e42728414c0ce08c6e02f68297c0c1a85fc05fb82fd809f007c9498601f61261c843d4212829380a3c8542099ba1bd00e080e2f08a9849a838b039d822a813c60910854d45db232dd2610867c0370818b50bd8061a098c0198d173c05d845c782c580b3486c646c7219f80d000d2f036a83798124e85e4454782fd833c4375d0dd8867e067f81b180dac128c458b017302ec41538250410b111ec3c7a134e054904e3a49e427e410010910854d45db232dd1a5c069c036281b501bac12e00316a1b890cfc0d3606bb81b0c25d4066345c7017610bb4859245cf82bd80bdc0927453b81281083a15b60910854d45cf017650bb08b3645c78249d151e05ad09550bb6465ba17b00c3405e44331a2fdc173c2cda176c8cb74311018900c5205e44331a17b8171c164a08008cb7468701a340d840462443ba2138257e05d845c702c5c0cc6859846eba19f836341221176c8cb745cf81650124e8698434ca33fc0d0406d60377017910cc685ee05c70b1e8244232dd25428b9e05cf8249d1a5c8699433e01a080dc206ee0316a1868331c17610b1c0b170316a166924c21b861bac86ec433e033fc0d1a0cfe09120462853b09d685478678824421535124e9269053b84a282ed449e05db42fdc2f242ed90c5206704328817b4306c1001091088a7022a1201865ba1890165c066342e405d8826a013f5138e908c1c5f05994316a2fdc0bd817920d1a1186176c8cb74317231790c4406242461048842ed21274487c13f83e4c1221196e8d2e06eb0473c493c42c4467416f091fc20f840f419f0362c33dd19fc8681433e033fc0d0406e10376036bc8ca417380b9a48de245a17660a9a8bb6465ba14a423d4867c0351035b80dc209be426f231790c5c85f105ff030d809d205e442ab21b5919dc487e0b9817660da08da6433e01a000da80dd606e392208493a198d0d3286820ddd110108010623031281791185e198e0b9c176609108cb746970375823d6249e08008430021a081e883d11c382002219c10be207a19dc155a20a6465219fe06ec0cc706760cc70a0f028401ef923a83d9a1c5c86f60e230bf705fb05b58368219f00da8117423ff0712138f06d046d3219f00d0006d406eb0371c8ca42439129c1766080284e444e3a131809ac1056124e8446103d0bb643692369919fe068003520371c8f8c2ed90d1c8d1f467f81a080d4806e4026f226f918bc862e45ff017c42f241740331c1001176c8cf7036a0375823288dc6467f81a90137c84de44bb025dc103c84d00bc906d046d3219f00d0006d406eb0371c22e84652167c1fd6124e8470121f05bc121f05c80cc708f702de090e8244212250a9a8452045f013e909348546049b09278244a12c40964126a126c126a0802883f0210013c9156c13c20a9a89ff0280814080f7c8f66426204e482b90afe862f218b90c320c3605db232dd0c46062502f22198d0dac8cff0dd90936024d222f8232417182ec412210a9a84ae04af0927869721a610d32867c067f81a080dc206d603771194849b8a1e85db232dd18bc862e430c830d80bc886210cc70dc6467f86a4833e01a884df4215c8184153514de04ba02ab235b90d70867c067f81b500d48117409b9065448b10dc6833e0d6e833e019f80d4c06aa027304ea85db21820888c1391138c850509b5067e0d8706d04368a19f00cfc06c00361816202c8c249d114c207a21c61b520da090e21b4d0cff0dd304a20b4d0c370819211200dc490ae09db0dc743400da6867f86d282e70927826e210984df429fc278c157065b4117827f416110b0c85a115df050809c9067c06ab04fa889f042d4196c8c7f1f2f10b2206b0df6039a9035867ba1a050cf806820370836bc83c42f590cb890b5065b219690c78064919ad040045db2267c133c05e4440f236bd0d041a061bde0740216b0bb7437d244701bec073517ad040045db2207919ee8681433e01a081a1c06a206d7810e80bc88977137d065c46f3a37b921aa86f406f7819241cec0740066b218f065b430582f2442b8351c19f0370c1684117e233a0800854d44af815591adc86b8433e033fc19ee06a4026f210c4086a207a21ee04dc435121a910cf80cff036a0371883c4100121dc1078436a236bd0cf80682035101a04873c10010dc28dc6433e033fc19ee06a4040f2106026f430dc215e40ca0cf81b420cf80680036a0371c83c442006b7419f86abc2638098c0bd644d78415835ca31790d00371e1bce8dee437a037bc1cec0740085a865a84af8788885a8cb6820aa227824d4227c4efc2ed91aac06d402f2217e80bf827be08640436103d0710438921bd01bde0e7e0390042d42b14371d0aac86800d73049a422f1086832e233d80cf4335a203e399e0de81bfa0dc2317a211213b20cfc1aaa098c098e2137108d082b0450212d0def1ccf0489437f237f90de806f60382038b809348a7f13bf040145dba1310098a041545eb21be91bec1cd60de81cca14fe279a152e126a080411320bc8867c0da904ea44eb230dc22641c404e3c379d0de81c4213ac8c5e4355219f837142f7c32a412250e080e2f024d22a5c4fbc14710cf81ac20c46062e44f7a1b850cf8355a0de81c1209aa2f5a20b22eda0a9a8500031309ef84d78bd685dba1848183e2f5a08008bb6457fa2bf920d005fe040f22b582f242ed919ee8681433e01a080d7c06e106d782bf90c5c8c5e42ff017c02f241b8431742cf83ef418b918bc8622030c05e4820aa13504e3c2ed9181c06090bc9045e09350488465ba17040b8417620a9a8bb642f222ff809ba84de452784c28244232dd0cc20662124f0bb742fa84ca8200a20fc084208cf481b85868467216151bfe8def0e4b0bb74308018385eb42cf8186e317a167e060c0afd0611060f0bd6837c8e2685dba379d0df486f406fb01c400e6a04e443088bd6820aa12691bdc8def0e0d04014244a110808861192176e8a2f428aa17d0142e8bd6471ba1be439a42edd1bce86f8437d21bd00df20df6038e038dc0e6a0a1705eb217d028b4100109108cf70697020791fac249e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13964 18059 == pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13964 18059 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124)) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 87, 97, 106, 113, 128, 136, 145, 152, 193, 201, 204, 213, 249] := by
    by_contra hno
    have : (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b42 b43 b48 b53 b56 b64 b68 b72 b76 b96 b100 b102 b106 b124

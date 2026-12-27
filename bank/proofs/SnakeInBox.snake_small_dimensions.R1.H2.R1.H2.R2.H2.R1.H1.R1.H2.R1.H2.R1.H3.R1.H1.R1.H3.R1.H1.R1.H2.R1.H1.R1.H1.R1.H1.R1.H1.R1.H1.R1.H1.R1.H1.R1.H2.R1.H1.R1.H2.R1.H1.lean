import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007061)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189)))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 136616439954784637960077444)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57729259986953) (leaf 57729796874309)) (.fork (leaf 57729259970569) (.fork (leaf 57729796874249) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128107668906181)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 44535523139599) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (leaf 64327672045589)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 65427317907539)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345441489)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 136905775440055) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 70926621139049) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216))) (.fork (leaf 136905775554777) (.fork (leaf 136905641107641) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261)))) (.fork (.fork (leaf 68727732084845) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4309257)))) (.fork (.fork (leaf 4342025) (leaf 4243725)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4260135)) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4309321) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4555175)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759)))) (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4522463) (leaf 4538847)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (leaf 14227767307) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 131952938975276))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 13825171534) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x803068e820742cfa0a5d0ef48586410b2092f1474c2964165216b9067982bcc3d260d93065987ecc2dd2089891b4c582416120be10f968ca443cf633710f384c5a63d1a16950bed820ec11561eab04f58a9a63cf63e409934c588c3f2a2da904f5857ac11560aab043587dac16b617bb05b8830b42c1208130509828443ffa0b1905d24b6a63fe226a91f20496a67b6232a90bd2833dc11be1edf18b887e7a6d53172d1354c79ec3d560ceb14f04caa651523d709154c32b42fba0a3d040e4d2a61a820ae49254c32b458e216229454c2004195a2229052482d242e920af70f0787c3c3dee1fd50f728a8a45ce23bf10455827ac3fe209dd053b85da43c361eab0f3d88dc254531ff91914c277414ed22298bae8300c100615bd1eb0879f4115609eb049d82dec190e1ff10f9a8d824789235c899e4c298c4793087d040e4f72614c62dc9860982e926b9332c90fea827744392274904a7487262c2234f10b6a87fe418ee0b8f0ba78b9c265930cad0bcf85bdc107e163f0eef820347692081d144489d2411ba1f8e9ba4c364c3f6527498ffc8d3c276931623047e85df4125e0a63053e8573c18b234f104f0827e417f21ff905b7826bc3f1e0c3104a185a1415923dd09e24c22b4195a1623043287b943bca16f7041f858fc3bbe2889040e823f42efa092f053187d1414fa15cf062c8d3c413c2097904fc82fe43ff20b6f04d787e3c186209430b4282b2416520a190b5c8cc843d65288984568288c2c460c1d043e831f412da0a630ae78592c12961ee305498364c3c560c2b065185d341106091305c282d8a6c130cad0b118b384111a16cd0468832742e5a081d0b3d85df415560a630b9d85d8c2ee92ff185498dfc619260b0093f8ccec419593bf19eb08ef0257e30a9306c54cfc6195a16231a78822ac16b60a7b1eb082cb43ffa0b091c9082b8c18ba1ff1055182e942bd61f99055582fec3df934f1840087cac13d61ff10b0482f8416121f810596828843cf6167119b8c7aac19d52371858482cb27ae317ff05bf823fc181e0b5f0fef8c5c63faa1ee51be08b9c6115a090b1338c7a4c3c962a718fae82b7412d922718bb1822742cf92c719038820742cba177d041185d8c14c5207186568588c113a087d041182f8c14c52bb18510859c26763083d0eee820727b630801065685ffc50220a0f0baf8fe44151a29d11c98822ac2fb62f310ff8857ac3bd60aab0f558576c3ef6204104018c2c63d2a20b18f2e878842c292f3185f085d744e63080106568200c3d2a1e5d0f1087e042c2a246106554e4c6100217ff0f95827ac16f61ff110208300c100615bd0f3e8278417c21fe10b0487e04179e161105108788416221e950597830ec3e8a0c5906d582bac6ca13dd18bfa828646ba3236106c54974618e21e0905d24a746195a16230bff83254180608030ade832743cfa2051045587cac13d60b7b064387fc4103a177d047e8298c165e0a7d048887d14179e0c59040085ffc13c20d411788858243f0216db0555823ac144236518b38827e417f21ff9067785ebc3c9e1685056482ca4143228518f4c8c1465b821eb29028c2b6c5e213f9184008f44411561f6b056d85f6c71220d4117888c78413f232910f38823443fe21deb0f5585aac3ef61f8110208aa463c4209949948c200414421e310fc085dac15560caa9c48c20041b2a1695102082f7478c12f118400832b43f2a0d410b728cc46193a171d06014f446195a1f2b04f582dec3fe2204106018200c54222e1186ca82654193a1e5d040e4a84610020c3b06d582bac17c216090fc0828843ce12811840087a342e5a0a7b0f3d822ac3d560b6b04f5833ac3fe2160905b8879c413f20a210f184a7862c120b7098f0c20043ed60b7106b8823443c820a211570c7fc43f021deb0f5585aaa59c3088d0b96829ec2cf608ab0555827ac1276173b0ff887cd411a216cd05ba4cd863d56083a91b0c2a4c3d653d618b1187e543d760a7b059685cb4161208e31f30c223413992e6185bd87dec11561eab053d8f08416592261845082c0278c3177b0f108585448c30aab0aed4e1862cfa28618ff087fc260c31ffd0401834742cf92fa1902082a341b2927a1845682f943bca33a18580825b47b431f93042982d2a6b4316231b208e482734308ab06434a6861b26178a98d0c5a8454421f2b065585aac11560aab0f5582d6c3d76166b059685cb4111a0a711e108588c3f2a0aa304e685c24174a1ec506484ac8618b216989990c2a4c11e5232186568588c3d7a09bd0ffe4948616122ac09c90c7e543d760b0904e6484862ee20bff054f831fc2de126218b6687fc2744308ab04f54a886100216a10fd087e02784316230ef585a1c448124218f968300c1006302184718204c14c53fc18f258bf063d26090a9be0caf047d8127c1850982e9277831ffd15e0c79f42c2216d491e0c2ba47b831eab0f0d4b70615260bb29ae0c7a0c195d25c185438e706155617bb06164c70611c60a6290e0c204c7d83175d04014bb063bd61ff09b60c2d2c160208530fc94ab062ff632c1845588b0613d61ff09e60c5dc42d2e0b570b78493062ee21fff053387d9c2de120c1840087ffc2ff60807045587aac3e56083b06ca83584174216610b5385e1c3f0129418fbd87aac3bd63e418f968b90616121ff09b20c22ac4c830c8705314e906115a171f0f4f825b244830a631e20c7b343fe12c418bb8834dc2d6e16f09c20c5dc42bde165f0b7848106195a0c3d05ee820726f0308010b888ee063f022b8185f087fc267032e81040048e0610020cad0bf585fec18060941054e834642c512181840087cac5d03268104a087e024d03162104004ea063baa2a818409830b265030801065687ea410d21f81040e8e206175617ab047d4c20610020b5b045587cac162227018bf087e0276030b010b788cc0613260d930ae94f4062ee217ff068f856fc2de139018b1182ffc2ffe22010bbf87dfc19fe0b1f0edf8344c2e260a629100c588c17fe0b130f898224c3bfe169f053f85bfc14c5) (ReplayFast.packedGroup 6 0x350d86568588c1806320d04014c4362c461f950b968a0341659360d8f4c82c042f661e930b494c83619c60a630f2285df418fa081c9206c2d2c12d9380d8b348ffd2501b0ae31f304c036558223209006c273416593ff584008ead46aea389517ba887d41156096b0fb589954678a167106b88790463eb088d0f68487d617fe09eb06438e4046d2a1ff50f46883d4121e0cdf063f85bfc147e36a51a5a87b942e7d20f591908da9455292f7585ff85ffc2efe1f7f1f9a87fc44caa08ab1d42888526aeb0cad05ff85ffc676a39011bda85dfc3efe3f350ff8893543e560bab045585eac143608fb115482ba419d20c03040182a7412ba081c9bdac2ffc6d6a16ff0bae8a452676b1e871faa85eac17d61ff09adac200413d61deb045587aac3ed616ab145282dc26d6b089311908dc52756b17fb1142822ac3e5609eb126a87fc2696b2b551b8a8ecd2716b08ab0f5582dec3c3622149f9ac77ac48ca1eab0fbd88aa2766b080106568588c17fe0aff136a827ac2bd61deb05f58919411560aab0f5585eac3ed60a1b04cd8316c16b60a7b0b7d85dac2d561e87126a8e40414421f810f18825043c8217e10bb482dc4177217b9052e82634174a0b3d058e8d0543c7215cd0f2282b8c165926d58ff88fd54720238d5045587cac49a92cd585b88d35612121f2c926aced54100138d5853d82c24165a15cd1a0a4fd56100216870f5585aac76ab0a211c8a4ad5617fe22851b5289894712a2a950aff8349c13ae0a9f057f831bc2e7e175d1d2a499563ed62b049d2ac2ffc48ca32c50ff885bbc10120d791fca835c46d2a1f6b1cd08e4027f2b0a2305ff822342d7e341504a187a0c3b9a0bcd109087b4c17a60a9304298272c2c563e958ee18ba5612260ca29b4ac35c419d61eab15344aa56112622a919628f7e418063d61045589d22712b0b7b0fbd822ac3d561f6b0ef58ec126e2b080105108a45445521f7b047d87aac2f561deb05d58ee02722b0be10fc04a45648ca32c50ff882f8465212e158fbd823ec3d5617ab0ef582eac6f0122159154833a443020ae89a0ac2ffc2ffe15ff0eff8349c164e09d70aeb8343c2d3e0adf053f85bfc3efe3b6505a74b796115a169305c987e4c3d261793042982e2c19160b4b0b9a825b43c8609f49972c22ac3d561f2b05bd8786c49cb08010656833a415d208690fd48207418521f8093b2c20c446493b65845682ffc474a17b7057c82b743eba096d0b258252c16960a9306c98214c3ea615d30fc989e9442420d891e32c2c0458cb1f211a32c7f441b61246584f5877ac11561eab050d85aac5f4b0ce919c082ba24f4b0bd104c4836c4674b1f21058048e963ff23d249ed2c290c3c860ca304b6830ac534b0d9304a54c6963e5609eb1bc04fa9619d209210f184da9610021711185287fc413d61deb045587aac3ed616ab0b388a2963c821f809852c200417c216090fc0859c43e563b25845587daa564b17110fc04cc96175209c49192c250c74893d2585ff85d7415ba1f5d196285bbc12863b850bfa8cc1414620b009312c588c678a08ab0f95827ac17760c870ff88e4043f0a1f510b38833ac3d561f5b1bc08d3c4778b0ba515e2c284c185933c5840087e5410d61f6b050d859c42c121e410ff8828443bd61dc90f5585da42d562ac58b1087e02658b24c51bc28a9141156088d18f049316100216311ba2822ac3e5609eb1dc04bd1610d2081c9ba2c20043f2a086b050d82d6c15d20ce904a08ca04670217b90be485aac14221eab068485a1c72020ba49d22cee142fe92a4584008de141156096b0fb58286c2ce20ae90674858243c821ed104148ca026f0b09eb15c08a612770b327904564ae1617fe2d8505ac87d64169d2d8585ff87ffc3dce175905d34a61610021f2b04f587e043fe21fa906748ea1612360dab05758ac12450b0801040387aac19d616710fc887b84610b17fb0403822ac3d5609eb06758ec163fe22b058b04859c2660b08ad051185a4c3f261e93042982e2c169609f50481825b27c0b08010b118300c10060813061689704177617bb043d8298c11560aab06d58338c3ed60b5b0af5879ac174a1ff10fcc8582457620c909efcc588c180608030409830b44b820bbb063d8298c115617ab067182d6c1ab60ba50fcc8271279f3097904fc82fe43ff20c0505928d66443b21e8d17dc87f543dca3d7904ee831dc129e21789ebcc22b43f4a0b8f06b78250c18620b451e3c485e6115a09dd0ba787a3c12860c310bfa8c9e64ce20b8a913cc5d3419453c798bfa8362c10960a93042982fcc2de61f1504b485ae25f73179f0b7b820fc3dee163f05b7826bc3f1e0c3105a28250c195a16230fca827844bb208ab0b7d87bec2c223d590bfa877946a721ff10af582aac153617bb061682a8c10261ffd0401834742e7a167d052e877a42c3208591bcc4d4e6100216230ff082f842b9e16850564859645fb20d290594824bc16221f81065585aac15561eab054d85eec2e360c2d04f48ed625fb308ad0b5c823cc19e60a930f4987acc3c960a19050e825b24bb3162305dd8be6253b309b318ecc7a4c2b9521d98400832b42c462e19122c85d243e9216810f76829dc2c2a09dd0f7b8c5a456b208ab05358326c17760c9106168ed661026085895acc29ec40a223191f204f566115a0d8b05c585e2c10960a930f498364c10a609cb0f25828cc2de616890b5c8789411521dc30b41825b248b3162311b487fc42bd60aab0bdd8be6643820c2c9bccc5bdc107e0b6f0fc7824bc12860c3105a28a3a26b331ff50b088b8646d323f91050685bdc107e22189b4cc2004195a16810f7685854141a080d0f7b877dc62d223190ff88f90441331609053d879ec11561eab05b5833ac66331e310f3848c6613d615eb045582aac3ed60a7b0bb587cb43c6209750f384b86613b615db045582aac14f615eb1f2048866195a16230fca8fe4446d20b6f0fc787fc4101a0943061882d1413d615eb0ef58777c11560aab0f55829ec3df60a9b0bdd87dec3e5a0c2d05668204c3ffa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16610b338ab825d272a430b554da4e100208ad0b1182ffc2ffe1fff10b185ddc17de0b1f044f85a7c1b3e0ba30b338363c155e096f14b185d7413ba08dd0b6e8207c12da164b0f2582a4c3d261eb30bd98804c2c220b110f10858bc132a0a590594835143d32083b0f3e87aac100e08029009c200413c235e30fc087cac115617db053d826542e5a09d51a714d78e10020d410bf0883042d9e0c030b4285964159215bd050c4eb8e2fb60a7b0bfd85a543e5a097510284d38e73820caa9271c23cc2d7138e38400832b446c60d410fba82274163a0c0293b1c32b418fa0c030f8e85c6246c708010fca8210c69521f7492b1ccc0c3e553963847e8207252c71e8d18b1c2774103d216385ff8d98c601a16fe9b31c2ffc2ffe3ba30fbf82d3c68c63c638f468b18e13ba0a3e9a31c2ffc2eba09dd051f87fc440c7080104f58c30c115617db15484ee8e195a16230bff87ffc58460b030b8185db415da16a306d1833fc2bce27230f468f48c10021ff11408827ac2bd61deb045582aac3d561f6b0bdd85aac3ce20c2d0f208ac924e471ff104f5822ac2df6173d16814f48e10021f950fd887fc413d61deb045587aac16761ebb053d85aac3e5a0a2104e687e041a821f749611c5ffc3ffe2443067382e9c593a1e8d1fe1ccb044f852fc38f1087e026f87336104ca49f0e14f617fb18e185cb2678716230ef582fac3d5617ab0fbd87a1c408238c298e1c588c3fe215eb0ef582fac15561eab0bd585eec3ef61e8710208200c663a2a809c61cc704180528c38ba087e026187080104f5877ac11561eab0bed85aac1b2a0d410fc048d0e131608530fb94b50e1446169304c987a4c1b26172b06158328c2e8a1e130b218778a74871f7b1521c7aac5d81324386568200c180608fd11e44d10e408209949221c5ffc56061e4f04ee85ffc3fbe1ff11ac1877ac40822b838f5587dea67070a7d063e8f60e14c6177d040e4d60e10020cad0ff8827ac2bd61deb05f5822ac15561eab0bd582b6c2fb61f3b0bfd8576c3ef61e8704018cc747f223c5d10288aa343d2a17010f2e858525607175d1e814cc0e11560a7a9181c7a4c19e53d0399608b40e2c4617fb04018300c7ac208130eea87fc4185a15eb055585eea740715e10b784a80e3d1a172d0b3d879ec12f60aab0f55836ac2db6083b06038bc441b292ffd8b0a87974100527fd8fa68cff277fb09dd063b4aff63c262e9499fec7a0c1aa20a749efec588c2e0a1f0505cf8363c3ff231fd85d2887f616b638b50fad4bbf6195216b89b7ecf70419d126fd8ef582fac3d5617ab0fbd87a1c59fb22a9198e4d3f62ef22f7d06334e3f613d61deb045587aac1436237c97bec8b0411560a1b0ff8877ac3d56237d8b5587dec5afb22a912724d5f616b61ebb053d8c4341749317d8eea8200a42fb36bd04004f9f63ff2380c973ec20042c461f9505fc87fc4756a36a504f5857ac17d608ab055585eac10d61f6b05ad87aec14f617bb0f43859c43c820a110bc282e94537a0aa3050988032537b16230531830b414fa33f106014daf63fe209eb0455825ac3ed616710f2087b42597b080105888ab82497b09f104048807412f209f905fc87fe4180a16a51a0e8ea743fc2349d0b088278417c20b090bff8d8f47bba17af0f4682774135d363d8bb8822b42ffe174f0f238305c131e0a4f063b82e3c129e1e4f042787a343f1e1ee511ee85bc42ba60d9304a58a9c247bb0bcd10bc4f776100217710456827742dba08dd1a2e87e041622391d106e87a342b8e1f970bcf82f7c3fde163f05b78573c107e395d04974c3761b26225c906ec5dc4115a17ff05bf823fc104e1f57068f82d7c2b7e0bcf0597833bc72bb096d0b428596415920d4505948250c12962fd906c9830c444bb15d30b784f1762ffe088d1cce4d1762ffe1f2b065582eac11560aab0bd582b6c2fb61f3b053d87bec2ff617bb047d8a674165a2a8d1ccec2a343fbd299d86568588c3f2a0c2d05518204c60c1269d854987b4a753b17ff0fff8339c174e3c9d8f468b27613ba0d669a4ec20042e222e1505f087e043e5616ab045587aac2ff616870bae8cc76195a162306018200c3efa0cfd19e44e476115a16490f248252418ee097706bb859dc3cee16590b428351417d23051044c4d0762ffe0cff0fa787a3413ba1e3e900ec588c3ffe324d04c687a34112629ed06d18579c6d4a26551d26822ac17760c2c94f6c2004195a1fff0fca8fcb46d4a0d6715d68f93411561f2b053585a6c2f36165b04ed858ec3c761e0706438361c2f2a256d067e82f543c420891050a87b141aba161292b6c20042c460a630b2287b34165a1e7b06bd87aac2f560ceb066d859c4174a17510fa887e0415b2206d0f1082f5240db08010b7e87df4138a08c30b10829e2575b082d16d68a93416f53dad85498272a5b5b34ad1e56896b6195a162311548300c10061f7d040e821f4153a0a6305748321c455b08ab050d4f2b63ffe39cc9656cc76416e534ad840387aac19d62b049456c8aa419d224e519924fcb62c462e2d141685fec100e0c07045587aac1b560bbb06758236c12f61671048489744578a0b2c9716c588c16f6177b045582aac3ed60b5b1f2685eec2ce20c2d050989742505b162314e6899542c120d090455859c417760ceb061687aac14261f5b05d24d7363ffe25cd86b38e73613ba0ba694e6c588c3ffe3a4d06b382774174e22a904018f93411561f2b0b2d8dd342ce20ceb0f5587d6c3cf60b2d1e1085c245b91374d8b1182424165a1e7b06bd87aac2f561e1b066d833a449ca25d105cc8304c13893e4d8fb5829ec2ce2090905964e93669e22a4d845589952649b17ff0fff833fc19ce380d1d5a8da944caa38950f2782f842c1208ab0b388321c11d60aeb0b7587bac72020aab06d585eac3f5616db061d8221c2d763c8d154682a3441192a8d978883634408227309e46c9fc4180624a90401492362ffe3f0d1b528fe44411b09dd0fef4fc3649aa16090f958ec9416e13b0d8400827ac11561f6b06b8828846b69) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b830b434a7ee3ffe0b01068885a4c3d260b529b7dc7c3458f6172c9d7dc20043f2a1f810f95822ac10d60b5b11dd8284271f70ae90674820a43f9232809fbdc321c2d0e08ab0f558286c2d561f7b127248dee174a08ab05ad4b5ee12fa1dcd0ef1495ee16f6091b12724a5ee73d60ba498bdc236c1b560c069f3dc7d8c18452e7b99608286a6cf7169305c987a4c2f260b8b06458d3aa78f732bb06b84b1ee14f61e7b04bd8e1ee11561eab06d582dec190e170706038f2324f770b791d754eeee14f632e50f3d4ceee3fa20b0091ddc5e1417493dbb8f4987a2c14e935bb85bd888544552221b060e8572243771f6b0575822ac1b561f2b05bd8246c5af932bb996087daa45771f6b0575822ac1b560b7b048d88aa415d20ce905e485f245c35373b8fb5833ac11561eab05bd8201c455217fc969dc588c1b520ce9050d8786c11561eab0b4d85e6c190e1f5b043c8298c174a0845056c4f0ee195a162305f1859743df9383b86148a0ee2f52081c981dcab041805203b98cd85fea7fb70b6306514bf6e144617c504898f66a77b716230fca8338c2cf923db8456825b42b92164b0549878ca73b7215b04004a76e3fe20be114754876e10020b7b0fbd823ec11561eab0bd582d6c3bd6168705d58e404162229b31dc04a36e16f61f7b045587aac14f616871c808a50276b71eb316e082a6266b72361050c48d6e195a0bff040e88aa43fba0a3e9cadc588c3c9a094d05964856e2c420c909f2dc2ffc166a0935051f4996e10020be11c8d4a96e3c261de2992dc34cc2f6609a90f4c4b16e2ee20a2304268593412ae165517f88282a7f371771051187814160a0c9705678306447372ff10f594f66e3d320ca31e2985eca4b370a0b06258333412a9319b84558c69243370bff0bff85dfc45521f7e934dc30b416593a9b86c9830aa5537080106568588c17fe09bd04318318c2dfe0b350ffe87fec15561feb04a089c6e50c209289d8dc20043f2a09410f0c828427a3716c505314b46e15560a869a8dca46c1001251b8f18859c272371621148dc7e0419220cab0555859aa5c370801065687cac16f61f8106348207244370cad0fca8286c2c361e1b045582aac3d560b7b04fd8201c53d537eb8bc287724174a0b5b0fad822ac3d561f2b0f0d8c32c15d139eb9ee087d6a53d7167d040e85df42ff93eeb850c8306418b21ee89375c2a4c3ea53aeb86c4836c42fa20b009175cc1ac1b12165105d84d3ae2e6a0bf49275c2dc411a21ff09475c2c443f0130eb8f55877aa41d70ca30580830ac1b26099293b5c22ac16f53b6b8f1485c6256d71ed105b84cdae3d8a0a6291b5c20042c120be11bf9859c24ad70871125e4e5ae195a16231a868300c4ec60a7d1ec14d9ae72021ff11d35c7a1c2f560bea9935c20043e5639149e35c200411f617ab05d58e45270d708c506514a1ae4e0208009835c5dc4129636ab1b604beae7486080106568207440820c7d0bf087e043e5616ab045587aac2ff616871c808300a7d57098905e8836c26d572aab06c98262444b92aab8b258252c15260d930fa98574c1b6215d11e804a2ae2d0a20aa9855c24443d3120ab8564828627e570cad1d158300a6e570801065685f6c3fb60a3b045582aac2f560a6b064387fac1a36322b198e87f8417c20c910b108e8ae11d20a9d04944c8ae2c463243057e8298a58572e1106564d0ae10020b7b047d822ac2f5617db05d58bf2e132a0be117e149f2e1002093d04028bd2c10060c0305f087e042c420ce9050d8246c11560dab05bd8321c3e0e24a89d65cd64c3f8208009965c2104100122cb84008268418c21f809a65c574413120db09c65c234c51971e9305b94c32e10021ea1043087e025e971f2b0b5582eac11561eab0bd58341c2d0e08fb1e464d52e3fc2167c92a5c364c1a55394b8b1185d744f1617f10b8287c143d2e0c9f04f888fcc6896096106b08c58c1b1d344b84008f7f42cd22f8b05d282d6c7d661f5a97c5c27e4180a369293c5c588c5a161e4d04a6835342eae087f0af887a8c3e5a23f3053d859ec3cf6097b1879822ac15561eab06d587c943ff20c050f9582c6c16f60c6b044d85b6c2e760a07041d8301c2c9e09dd151085f7c45662a029685c588c641627f3151087cac2d5608ab0f55829ec2ff6172d0f9688c8454a5320b840087e4410a21ed71ab987b644a662ff30f38835847fe709dd042b4bfce4ba616229bf9c58c43f0127f39f3e8894c46e60c0510b148fce2c461f9505fc8c3cc2e5a1f2d04a68cdcc13e209a314d982d6c2eb61f5b045582aac3d561f2b04dd833ac544209cd056882dc261e70801053d879ec11561eab0f95833ac54423ab299b9c894c46e72e9315108b5ce761a1ff09ab9c20042c461f910428831443be20bf10f6b85c5c17f209710fb5823ac19d608ab055587aac17760c8706cd827ec3eb61e7b040385cb43e5a35b305318284c105a0ba50bc28a6726b671623057187d8c2c7129b38b1185c143e0a0ba49f59c22ac3d561f2b06758eace16e20d710f208b4ca456708011459881045f4209951c59c35045f8528b3840087e547a661e410fc089b4c14220b1106ba857a44ec608429e99ce38c65a52d33851087e026a6709611efe494ce10021f910428877c43dae0a810f788285c3ff20961114282dc43ed608eb067582bac11560aab0f55836ac14d60b7b06438296c3eb6091b11548d434663a0ba5067483664192125d38fb5833ac11561eab0643879ec100e24210b9649b4e195a1f95198882b9265a70cad0fca87cb42cf60aab0b6d85cec2eea0b750b4e82b927ea71eab1e104bd4e4a4223211ad049d4e17ca0b009da9c7ca416012b53840082e842cc21f809ea9c588c3e5616ab05d5822ac3d5617ab053d85fec11f6172d0f968810454a73c2104098200a44a7285316294f14e3d26082a9629c2c243e59345384ca85a542e3a16e49429c29ec3cf608ab0f5587cac19d62a21126a858243ce133939b498964c152235cc96c9c7a4c13a53593842087e024b2708010fff835841742) (ReplayFast.packedGroup 6 0x341f8ae98364c132633ba940fc5c841601301f8fdb87a344f153fef95f787edc77de09dd0ba74efbe12c23e7c95f7c2be46edd33ef986585aac17561eab0bd5897be2d0e36869cf7c274c2ba61e9306c985ecc13260b010ee0827043d312aef8bb8893bc17620db10b288d3be3ba216f09277ca89c2ee138ef84028f65c510e2ec7186589f2c3fe1376f84ee85d3c6a9e232f0537877e47b2e3f970401856f45e5e37af0fa98234c2da60a930f498214c192608b30499826cc2f9615c90ee18309460de27af18654c1be7e6a09e114308fbac105d37af92d78f1924f5f16ab05d587aac2f561687047d8cc74731e1f3e92d7c5dc413260d930ae989cbc619616ab05d587aac2f561687047d8cc74515e082f1e8788e3c69963a029457c588c6fd60a7d06098298a5e5f0b2119d289cbe7e6a09e1143088e3c105d232f95178cd3c122a33a5064985a4c15261e9306b98c13c171616850bec834c417e92a2f840085dc43ea608d30b698a53c15261e93042987bbc19261ed305d982dcc2f961ef905808770c7b2e08c10be2830942c4a08030bec82f643cfa1651066485bc4459e30cb0fc08e3f4570122cf8f9585aac175608ab0f5585eac14361687047d87da46456331d069487cbc61561f3e99a7c5dc41762165116328b29a6a9f177104c483624489d294f8fa985b4c152608530649823cc2f960b010ee185f442f8a0cb89e27cf65c10060cfd12d64913e3c4a16f117fd8d85a609f1e3306b98272c139225570ee149e3e2ee234cb05d8859442de1238f86498da3c15260c2504e58d85a731f0b0104f28b1943fa21f5315f882fd26d1f0c9304c982a4c1b261e330f5982acc2b923eea9a47cf65c7f2e08030ade879f42c2209550b6a82d342b9a0b2d053d8e2d43cf5230f94ce82cb27a1f08ad051182ffc3ffe32b71cfb832f4157a1f23045182bfc15ce0b3f0be787d643faa240f155b82774129d240f8bb88578416020c930b498264c15261e9306c987d4c121615d30b78826241b6208890f8482b5273ef177104568288c17fe17ff0fff8979c14060b230b918229c2fae1f0f06cf87b7c12fe09ff0f5685eb42bfe08ff04f3820bc11260b350fac85d7413ba3de7139b8578416020c930b498264c3f260a930f498364c10a61f530f598272c2ba60ab305a58d85c2de217c50612858943c4a0db104e8877443e121eef0f7c8e55c7b2e15bd0401879f464b61ee90f9785fa41b5208fd0562833243ed222ad19734aade2cd23f36995bc5dc413220d91066b8775c13621f5305498592c416f2a7104564fcde4e6e082f0be78979a4e6f08ad05118ea5c117a15bd05de8f35c199208ad051182ffc2ffe1fff136b8780c1a0608a70beb87c3c3dbe15ff047f8279c11260b350bae8300c7f2e17fb040387be411561eab0f7787cac3c3630cb0580823a419261693069482a4c3d2609cb06798d85c2f8a08b8936bc2c04115a1f93042987d7448193cd784568288c16020c930fc982a4c10a60d7304e582d2c44ae39570efc87d7412da160306818d85c14de2557861282f6272af08ad170b82ffc2ffe08a70beb87c3c3dbe15ff047f8224c58ad22578fff8279c73cd2c57845682ffc2eba1f5d04b6857fc166a3f97860185fec100e08ab0f5587cac3c3630cb17d24f65e2ff608071acbc22ac3d561f2b05bd8786c619622149f4bc2ffc3ffe1787059a82c9a752f32171fcd822b4144637170b5e88e6c492f0c190fe287fa2512f17ff12cd4c25e3bd63f351f8bc7aac2d5630ca9b8bc22b416020c9304c987e4c15260d93042987acc13960ab305a58fbac184a361715384b85e3eba096c9b0bc22b4144616030f018770a642f2fe706c48b05a782f1ee50f8a4b05e16020c93054982b743ea61e3305d8859442b912fe79df385c7c3d3e25e69df3cbb9c5fe217710fa98b29a7bcf0c1704a785d3c4bcf0b011cf3c22b43f2608530fae82b7448192ee7849f87f5458b526e786568297412ba08029973c32b42c4609eb058d8326c2d36179b05bd8321c3fe209e9042c821e4103a0afd056c8298c3f0a0b83043e8c91a6acf0aab06cd4959e3b9a0ca29cb3c5dc42bc20d8905d8830243ca21765062a4999e10020cad0b1187ffc3f2a1757043f857c43d4608e70bef8e56c14f6167b0f3d825ec11560aab0f55836ac3e5609db05bd831ac13f6083b060388b2c40823d470601828442cfa170106a0835b4454f1e950aea85852594f3eab1d804d29e3e221f2e9253c7c34638d38a7853d825ec11560dab05bd8321c180e3a269393c324c1b160b010fe8857942be93d27841687b345ea535278f958de024a4f319b053d4e49e17fe1fff0bb38e52c2d7d3e2785ff87ffc14fe394b04734e89e4fe2331c9513c26241b1216f09113c7e5410d61f6b053d8b354142138278b11829ec2cf6097b06bd822ac15560dab0bd5827ac190e09fb06038336c3fe20a631ea387e145b9131c7963d8bb1c7d8f26210f964bb1e13d61deb05f5822ac3d5617ab0bfd8341c3ef61e871e464931e17fe17ff0fff82f3c2f4e0b350fe74bd1e16b61f5b1c3d8236a768f34d504b84ad1e1156179a99a3cf46c1749234784bd82cb27a8f2321065687e5460c125478b11830b414c62d1b0bdd4851e2c4617fb0603822ac1b560bbb046d8ef12648f0ba505ad85d6c11560aab04f58261c3fe21ecd0b714811e195a16230fca889c26f0f3987040049e1e17fe1fff1c808224c2d0e1ee70bdb87aac2d562a209cc3c368414c21f8098c3c27e4180a0bf90ffc8ce4a6d0f08fb198e49a1e2c461f9505ad87aec2ff60ba504e68338c1805248798658e204455128878f95822ac2ff6232117a54bc1e3df21df9045749c1e17fe1fff1e8387b9c186a0b669e83c2ffc166a0a350b9f4941e17fe1fff05d382cd4169d210785ff87ffc18fe0b350fb34981e12ca09510f41831d2640f27bb0b784881e2ee20c9304c982a4c1b261f530ae985bc41b123ffb8b2887ac25ff73dad0f694dfee14f6097b0455836ac16f60c8706038b3f25bf716230531896b473f7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8190b128770ae72338cb0bec54e4611ba098f0efc87be4195e1e6f04a8832e4136226eb04795164616c27991846e8263ab323170d31d085b34d5c171918456932441b621f53046982a4c3d26164b04d98e904143a091d0b0e9ef84195e16dd04c782d843bf23f3504f08a18418320acea648c22b417fe1e2505129304412da164b0f258252c16960a930f498364c10a61f530b9987acc14160d0b0ba582b2c13960a530bd982e2c10161f9304d88577412a20caf058090444922209b506da82ed43d867dc113d082fd292231dc304a1879bc2df27610a088c2ffc3f7a09e13308879a417d17611b908879a4cc2316110be08226417ca0a2f0f888307ae42317e905b482b3c2e521785051782b14f8414c118456832b4183a0a1d048e8587497c20a9305d99ef84195e16dd04c7877e47b2e08030f3e858442d3267e185178876c72c57be184a882f64719609b0a5f0c7acc1ae609cb0bf482f64159e0caf0b118770c2dba094304c78bc1c3cde0b611bf58fe5c7ef616c5053e8298a83c369a13d5096b82bdc3170b38d08222a9dc3168b0f4582a4c3d261ed304699fa82b5c35ea129705ab867aa61ff111658818aa5c3177104569e5841b621f5304698334c2da60a930f498364c10a60c930f6987fcc2e160d8b0fe58582c1496092b058585f2c2de2173522b0825b43c3a0a1d3eb0857d4c3820a230bff9558419997d61851182f342f9a7dc10651955861ac61e632a305158698c208acbcb0c22b43c4a0825127787b4c13a615d30ee982f4c15261e9306c985e4c10a60a0b06858312c13961e2b05c58264c11160c0b0b1585cd4a8c2096d2630c5e743f3a0bf4aa30c22b42c4617ff0f0e828742c3a75a105a6833342cc663a10b8685b743b860943062787dbc16c21ef91ecb8fdec7776080305318204c165963a18f96829ec11561f2b05bd88b2c4e3d75a185119f70416c60ca30ee689d4c2be969a18b258252ce3430a9306c987d4c2ba67ea19277836c2bd4315f70b868f54c459628db103189c7c7d8d7aa1845682ffcb64267210b24879241a920dad043690c041b621f53046982b4c15261e930bc9823cc16e61f3304658577416d21dc50fe287ce41aee16f904bb825443bb1672184568288ca6426400ad90c22b4144676812e2094c8685820aad0f0e828742c3a5c2106d8826c43c4a0825127782ad43da609d30ae98774c17a60a930f498364c2f26085305058342c3c560b8b04c98302c2c5661c13ee082d8c19461dcd052185fd2f843308105d2570862ee20a230fa98234c19a60a930f498364c19261ed30419857cc3fe60d8b0fe582cac2c16092b0585893bc2de256c13ae09370416027dc10f0885a242b8a17c506628ff6afb830bff0bff87ffc9d814dc195bf8288aeb830a230bfa987042e9a0ca3066285a242b8217e50faa8a96ac3830bff0bff87ffc16020be52760c20d4172a0854ab60c288c17fe17ff0fff82f342f9a083505ca8328c2e9a0854a160c5dc4115a0a2305ff85ffc3ffe6d41065a826d42d6a09b10fa98234c19a60a930f498364c3da61ff306c58592c3f96160b058585bc412da179d0fce85fd4179a17cd041a82e5419460963042a5b506115a7e4106d88789449de1ed30ae982a4c1b2609cb04a5825b42f3a1dc2a0a0c5ef416c57e418bb8822b43ea60a9306498314c3da60d8b0b2585bc412da179d042e87e742fea0c890be082c02b8831771045682ffc3ffe16490f24836b410da430106d887d4c11a60ad30b6982a4c3d261793042987b4c10661ff30fe58354c2c1616cb0f998232c2f9616f10aee82da42cb216250ee287784f3021dc3067a858442d117981851182ffc196a08830b5a8328c3f7a17cd0f2a825542d12175505ca5da062ee208ad051182ffcc80216490f248352414020dad043690c041b621f53056985b4c15261793042987b4c11e615f306c587f2c3e6608cb0be585bc42bba0b690b12877143e720d77298087b0c11060bf50efa8328c3f9a17e4a980d140414861dc2a180c2ffc144a24ef0f6982a4c2e66174b05b4857728a030a2305ff87d4c11a60ad3054987a4c2f261fcb0f45824ac3e6608cb0651857742e9a0b69043a859643f8a0a5904a8859dc16c61e7704bb85e142b7a0ac506018c5ec174964018bb8822b41446237f0bce8ebfc3ea608d3054987a4c19261ed304198362c2c961fcb0f45893bc2de2096d0f0e858742f6a174d05808328c2bc609e30b44857042be93aff84568288c1b6224ef0f698574c17a60a9306c98214c2d16094b0b15825b43c3a161d0bda8adfe2e9a0a43065148dfe115a2c7f06d88789449de1ed304e98574c15261e9306c98272c1716094b05fa87e7412da161d0ee14b1fe2ee208ad051187d4c11a60a930f4987b4c1b16164b0fe587a2c2de20bf50efa87e742f9a096d0651878742c3a174d0bda486fe2ee208ad051182ffc2ffe1fff0b368280c2c061e0304818340c164617230b938229c2fae1f0f06cf87b7c12fe09ff0f5685eb4124615ff047f8279c11260c490fac82cd47fde163f180f82be46a9e3a9f0b8687afc6dbe21df16cf8a77c1b621f530b6982a4c10a61ed305d9857cc1b161ecb0be585bc417ea361705e682a242c4a2e1f0bf24a77e2ee21fd11ecf4877e3ca21f4d1e2f82ec26dbf2cdf0560834c4673e1f4d043a8f37e5fe2168a966fc5dc417fe2a5f122f8a57c1526174b0aee85c841602169304c987a4c1b261df305c58574c17ea16f105e685f9252bf17710f69857cc1b1616f105fa82f343d8217e4952fc79443e9a1eb11e2fc21d411a61e930f454917e17fe2d9f19cf877d41b160b8b054987a4c2e961693140f85772673f177105608f67e17a23b0096cfc5dc47d3e16f10f6982a4c3ea6341f06d84fa7e7d560bd10fa98afc43be93a9f8b118f54c459628db138f85cb43e5a252106018200c11c6081316158298c734217da938fc2004195a0a7b0f3d825ec4a4e08ab0f55836ac13b6083b06038d10c41620802970fc2ffc3fa20bf505f28570417821f3f05be87a64694d) (ReplayFast.packedGroup 6 0x6969054985f4c2d16796905808264c1b2615d305e8955a62ee216f1303898022f2d308ad06328981ad2d308ad0649831cc674a0c650418833644c0e23432d04539a6115a752904a8971a4d1520c6505638981c2d161e8b054987a4c3da608d325d4571a6a5526c69845682ffcaf521e8339d482a4c3da60c73127787ac411a61e9305b99682410720cd9048e9e6a4ef53085d0aee55ea62e9608cb054985e4c3da60ad325d4c93bc3d6173a9845682ffc3ea60d730ba58272c3d6208390f12824743b86179d0aee5e6a6115a0bff0fa98234c15a616d3054987a4c2f260853047982dcc119617cb0f41820e4123a15dd0bce85ae42f8a1dc2a954c7ffc180215c705509c7c43d061e5304a185e4c15a60bcb0f58878943b8568a9b1948289c416e1e830b258792c1a960a930f4985e4c3ea60d7304e5833cc3ce61eb10bec87894178a4bf1066c58ca6674a0c93110382a4c13121f530f585d4a68f92542934948253c3c8e0b8f20945a4a6bc521df90b5787ebc2e8e4129905b8f68467495e299f9a887f47f2e3d970ade8200c13c216110ff8879f41a120ba504a287e64d6621e2f05a385cbc15ba368f19d2550a6135e1f8f0efc8fcd443fa3f971ecb856f4100609e10b0887fc43cfa1f8505d2825143f326b31049751f26115a0bff0fff878548792160129e4c26b43f5a79f0a1e4d4b248392094f0f2385a3c8b9216f9276487a3a8b9361c92004920243d621ec10fa982a4cb11161c9bf4487a3a839370c90efc8bc1c2e8e4ec9a0048250c90121eb10b6087d4c15260c73047982364157152c98bb88288c3ca208b139a49c3243bf22f070fd785d1c12864cf1066085b043d825948b864d61c47e6a45091ecb82b143fe20b391ddd8200c16120be138f882cb499e21dd504608d46ae693177105118253c3c8e168f267882304198216c10f60991243d1e09432ca4d09243d2609d30539820ac2de208d905a282ae411e60af30b7982a4c1b26085304e5828cc1096168905fa85f34136a3e94a124c33cc171615cb0b5c82fd42f8a09b50ee1591262ee216f904f09562415261ed30b7894e24180608030ade879f4e7120a8f10ed9ad4464860afd0f888d684704e25c105965ce263e8a6b30a9c4c5fece8e208ab056287cac14d609eb1bc083242ab131e330f599062418320be90ade8316418060a8f05629d1c28313788904565fa26115a4cf1066085b043d825889054987d4c3c661eb30f5882f14144a24ef04e987a4c2f660899054782b14e8e20c030ade85fa4f113091d0ae4562263da60d8b0b2587f2c49de1eb1046987a4c3fa609e13b8453c2618b20a98bb84c5dc4115a0a233d1898024143a17bd0b78825b41946179d0be685fd2fa131f530f5987ac4144a0be8ba84c77e48a11550984009a824119d45098b11961c47e6a3d97040187fc43f320c1305f0827142cb61e5b045582aac2fb6205106558de044e615a098f4185f62d4137f710bf087f84180608030fc0858643e5616ab05d5822ac3d5617ab0f8d8316c2d0e08fb1cb55202680121eb117f887d4ac0131f4d0504500263c4a0bc5127787b4c13a615d3054987a4c1b2609cb0679859cc97e309430ee1832e43d0608d8a1f8c2b049be2083138f8933c29be308ad05ff87ffc1b5a086d3cf8c2a842bba095304298332ae3e317710470833843c8e1f470f7c961c47b2e4bb11fcb82514158a08030ade82d1c3cfa6b30b978c21f4165a32810eea9f3c6185a0ce9115682eea99e32ff10fff8594c154164f1845687ac43ea608d3054987a4cf6e20b73048e8587410717f718bfd8e88450c16f718aee82f1449de085d04e991dc6460616b8bdb8c22b42e160d8b0b25825b4a6e3173522b058dc6149e1ef904775f5c62bc25a70aeb8c5dc4144608e106788791c3df21df90fa385d1c3d06083104a18254413621f530b699de44152608530bde87f2c2f960ca30f098770ab4e30d890f289fec294e31e8f0b7c85a3c3d0609512bd882ec419b27390a638cbc444e6174718603836ac11b60ba506848ab02b0e30b611f9a887f4174a0d090ff8581c62ee215e11d805fec63e9a0bb105048234c3d261fd2abd8c31cc2ce647b185498364c3ea615d32b5852ec63c8e0d4729d8cfcd450c163b18bb88288c1926169304c982a4c3d260d9304e582e2c18561dc30f098244c19460c4d0526827d283630bb30bd982a4c3d261f5304e995ac649de0bb0b358c5dc414461623057887814120a0d0505828231c16ee1e23050f82be486621fd10418879bcaa62098f05b087be47ef63d971fcb887f4100615bd0f3e9ad4413c2161105179acc4159e0a7d058c8cd1ad6630c5915908c144103153318ee182bd418e94331b1a882c84fda247d1329885c84aa6316dd3368594c6115a098f1ecb8fe5c7e6a08030ade879f413c2161126188a184159e7a310f499c8c4155a179d2e685e8c6115a09b325a88247418317231865682ffc2f661f4b0aee83074564267e0a618c25442fb20d7305b985dcc15261e9306c982ecc11a60db30f5882894103216990567828bc3fc20b11047e8beaa8fa36dd104c7877e43df20caf0f3782544c7a3094321e8c5f6419725dd19990835cadba3172104b4835a416020c930b4982a4c3d260d73067982f643e720caf0b7c879bafda308ad0b0e92b44f2a2098f0b9099b4616021f93042982d2c11ba3a40a568c22b43d061ec32e68823742e4233a0ae68c22b417fe098f1ecb8fe5c7e6a08030ade879f413c228610b0882b3c96a21e930bd9833cc3e960cb90aee879bc10ba3f7b04cc828bcd6a321db191552d46126609b30ae483062c6a308ad38c885e74173a085d22c895144b2a279513cc851546102635a0bca8c77e46b815951846e8263c7b2e3f971f9a8200c2b7a09e1143085844159e42510fa982a4c176608f304cc832e4145e1e6f10ed8fdec6455425186d8826c4144a09b5040c8d7448ac15451a9c882374131e3f971f9a856f413c2286105679de441b621e2505128770c53b20818bbc8c234c2da61e930429826cc2f96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16af0bfc8bd1c174a45050403983143d561fe30b838208aa38b168b277082a4c17a21ed31c205bb162ff20d38a762c32b4153a1628ab62c5dc4129669a106c982f4444b96ac58afc99c8410620b6ea962c5a343c7a172d0f96966447a4d6cc584f5877ac17d608ab0f5585eac2ff61f7b0f438e89a918b50c5170a89fc2a18b203b3402583162c4617fb0603822ac1b560c8704bd8298c3d9a0b2ca3a2d151414c61ecd053e87cb42dc60bc304c1820743efa55450fc08cb2c17920ae8aaa2c31a4182a0b5ca2a2c200419fa082d0f6296912928b08010fca82e94948a0cfd041687b14100617fb0455829ac2c761e3b0bca9691617aa1e2104485291610020cad35c29181410060c03045585bf43efa17eb050d8266c3df60d0710238208ccd0a0db90fdc833a43ed20a41054e87e04125208c10b1c8294416020c9323d88264ad70b0801065685fec100e08ab0f558596c16f61e1b34c28a2b419d20ae9127287e04707609c4b4c2ceb2c1001498584168298ae30b0cfd101d8200ac30b082d3b4290a14634a08ab0bfd8c5f2ed0b288717638de02cd0b09c505618256c3d560906b542c324c440e0a930fa98faaac50b08ab0bfd50a164fe21fc30fbd8fd4c3e594c8585ff85ffc3ffe1f7f0fac8339af10b0bff0fff85e1c3eb20b26b842cbc1c3d1e16f90b47502162ee20a230fff97414a60a0c4d0b2687d9caff209dd05279ac167b2e7304a582cee1417e97305bbfc98c12a60b430512f358c1667de46d8a182c82dc3fa269a0ae82c7b8410016d058456833743dba096caa82c29ec6b2e1e7aa282c32b42c461f9506019a0148c0a08e304558266c3d761efb04e6859f42e120909054e834e28c0b0b7b06438cc72b40b0c8f054783164416e1e4b05a59a6843d2608530bd987e4c160275f90ee08270493f215c50f4c5a016195a162306018200c14fa0c7d067e87df414c639fb040e5dfe65c2a22a8abfcc24fc3faa39e70580827942eba09dd105b8293c3c963d970f498200c12161e7d046a5d7e62c96094b05498364c3ea615d3127789e3a93f352b920bc82c84f6f242f90f508c32c7b2e0cab0b5582eac10060aab0f5585eac2cd61687047d8cc74c5f3322b064850be6182e094f05278791c91f14cf9846083242e9f309d30ae987a4c1b260cf30b39823643e7148f9857c82c34a1f320b7307cc592c12960b4b05498364c10a61f530ae987e4c49de3c64bdbcc25e496f20a4f353c52de62ee21df9178387ebc175e0b170ba382c34416e69a10b258252c16961dd105498364c10a61f530ae987e4c640d41798bb89eb64e8f2427904bc9a9e43bf22f070fd782c5c2e8e4438b53cc5dc4182e094f0f23950e42d1d4279a2dc92ec4182e094f2a3c85a3ae8f31de9265c551e6191e7f710ff085f842c220803165e879f4151e0af90586882dc2c961e4b04a582d2c15261e9306c98214c3ea617b30ae982acc3f2624ef0b748ce941b620b0104608770475f6094504cc516e68db253b1265c827842c2e17cf06a382be4161a20b70b258252c16960a9306c98214c3ea615d30fc9893bc674a2c651f9b54ae6195a16230f5e8353c10de1df91fcb532e62ee24f39047082b843c8e0a270ba3877e47f2e15bd056e87d74416e23db0b2588d8418314f398bff9e4e4cfb20c170fab82c5c3bf246d9062b82be4161a20b704f087f54656e164b058a8245415262e7105058d23af27308ad0511822f4197a0abd0b5e85ab4129e1faf0efc91b64167e0af90586827842c221fd5311c8f43c122a4b5117e083352c47309e5066a8782c15261e330f5990624183154398b7c87a3c887320b705868592c12960b4b05498364c10a61f530ae987e4c49de33a506d889eec69dd67d98bb8904a415f20add105b82c342c96094b05a582a4c1b2608530fa9878cc3d6615d3055987e4cc3b215c91f75857842de234cb058058766100215bd060185fec11561f2b04f58979c11823b80a36ccb854789d7ad98bb88288c109a164d05df8293c175e1df91fcb882dc2b7a164b04f082a4c14161e55068a85952b1b30a23105b87a0c2c96094b05498364c13961e2b06159cd643b860a43065185d3482817b5985c78efbc2e6d6b598f238efbc108d735995fe8288aa6b37d5904a890d66f2b26c68beacc5dc4115a0a233c0c82b842d7a69192cac9e56615824cf0acacdec643ca24cf10460833042d8256990549878cc3d661ef30ba590624c8b209d30ae98774c17a61e9306c985e4c10a617b304a585acc2c561ee9062c91464a43164598bb88588c2de27d990ee2831643dd20cb30f49830cc2d1215cd25cc87fc413d608ab053d85fec165a0c0304718e4829733080105f082c243f02256305965f666144671990f7485acc2f260a2b04f0828642f7a0ca30f098331412497199845682ffc3e8a09250f098bf6c173a15dd050e9c862ad3317710f69820cc11660bb30b7887ba43e8a1689062c87a642b9a1e7d04018301c4a420dab11a3592662c460a4f05ef82ebc3bf275091f9a8fe5c7b2e58711fbd8eeec100616c50ff88298c16120be139785ec66d2321eb10fa98234c15261e93045982ecc2c961fcb0499826cc3dd20c59390c91466144617bd1c3598862d2330bc50512893bc3da609d30ae98774c15261e9306c985e4c3c661eb30bd98252c2d661ee9310c9c8668312521984f082862c43308ad050e825b4173a085d0b0887a62e83308ad0511829b41a4621bebc0cc5dc4144669e9042683134149a17c70b2f82efc149e65e905ef90fc4f7d20baf0efc9c322f7d308ad04a887a0ce752087505498262c1b16164b0429915843ee6096d048e820e2cbd3692913938981c1526168ab4f4d39a42e620d310560973a4ddd21e473494913a2ddd352e9349482e3c17a233a506498264c15260d930be98574caad152e9a67898ba6115a0bff0fff94f22b9d308ad05ff87ffcb1d244e929e4933c289d3090121f88571ab1d3177104b285c5496d20901047085b843c8e0a27041887d1c416e1ef90b258fe5c152615bd05058295296d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb1bc087a443fce169705cb82d5c2dae17d70f8087bc4d3ea48b4a446d5fd440760c030401856f43cfa0cfd0b7e9a034c41a700d0bb882ffc2ffe1fff2e0692034f41a15cf0fc787e5c2c7e0bdf041f85b74b66a164b04a582d2cd3420a9306c98214c3ea609f305058342c2ba6080b0fc9820d4172a0b011cb3918362ba216f0bd06da83413ba0c16b506c2774e832094f052796812c41b37810eea8cf0c16595c0d8bb88288c3c0a0905058282b3c145e161104f09acc2d01b26fd1bc05203677fa16f6b806c2e3ca01b09dd0bcf580363e5616ab05d5822ac3d5617ab0bfd897baafeb08010fca87a443fce169705cb82d5c2dae17d70f8087bc4ebea5f752bba5b7d62c46082d3d4a5d7d6b2aa46050401822ac14f659f58eea82cb2d3eb37fb247a9a0142ff61ffb0403822ac15561eab064385b6c130e083b065d92bd43e5a41b5397a52bd6169a6774b97ac32b42c461f950f9682cb4105a178d053182d8414fa0a450b7182754b1eb1e950b4e85b9291eb1f95207a822acd2aa4604a07ac7e5410d60a10afbac2b34836a172d2d4a9ced2aeeb6955344a59dd63f2a68050bfd87fec180e08ab0555836ac3e5609eb058d8596c2c761e3b0f038321c1b0e089b06cd826ec11b6097b2e8285e54bd6a16691bc087f9c2d2e080106568588c3d221f91062882e5c16ae16d70beb87bc4d76a0b250f7c877e4112e1717383a82b3414c60cfd04168584c17aa0d5d06615c1d63f2a09cd0f2b825443d0608ad05ff820c49dc265d52bd4829d412ca0b653bd45aed6e76a1f112eda5ced62c460acd20da8298c105a172caedac588c3f2a09cd0f2b9c05415460a7d1ad982e942e2e09510f4195ec49e6a50b4a0dac5c34a60a0856af5ac588cd96a0a63041685cb46f021e910ff385a5c172e0b570fca85b5c3de20a1704e685c34e5a96cb58f6687fc43d221fe70b4b82e5c16ae16d70beb922d6142e70b5b99a96cd2a16b15e904e285c6416720cc9066c87f629e6b0d7305b982a4c3d261ed3046995ac2b66b08ad046e85b7412d97335b4d087f446d81633584008e29cd98a1ee1040087ffcf62a1e910fc88214418a21fe70b4b82e5c16ae16d70beb87c0415021ef10b5391d542eba1623340285fec3ff608070603822ac15561eab06d582c6c2f36165b05bd8321c3fd6089b04dd8261c3c361707046d98b54142e7bd50596820b414c60a45053e87c442dc615e906c18260c76d57bd58b1187e54adaa17f90afc85c5c112e0831276a9975414c609cd041687c342e5965d585118598c159a1e5704a8826c43ea60a93047987f2c19460d430ba285ae29dab0b290f888345aadab16230fca9dd54139a1f63061185a34e5ab0857307c9df12c5ab0805226a8588c3e5a0b2d04168298c148a1f1128aa513562c461f953baa9c054139a0ba5055187d8c10461f1104e287ee415220ce8bbaac588c6df667558566926128eab16230f0b9dc54c32a080517a39165410ae60f92aaa87c346df61f2d041691a52aaab1e572d2a82cb462fa59558fca9a5563ff60aab063582842a2ab0cad05d282714ecaa0bc304c18bd1414f17655865685b8c1046087d0ba182072b4ab08ad06568588c3f2a6895380a85fec3ff6080705d2822ac15561eab04a28596c13b6163b0f1d82dec1b3609bb0b8385e54139a0aa30fb18d6cc2c221f1106118208c2e2e0d1704e2828b412a20c590ba1906c4103a0a15060e82f5412da1e7d042e87a628b2b1f950b4685cb43baa0a11040195f9418d561958b118285c13ba08570b4685cb43e5a082d314a91a56159a7a95853196a56190e08ab0f7d85fec3baa3d46b14ac588c3cae48152f8a9a2542ff60807045587aac190e17071f3d8298ad12b16230fca91814180608ab047187aec13995f158afc99c8410620896bb8ac78f4127a085704ee8285af62b1fff3d3282a9c134e0a670f3387d9c15ce09e7347285e9cd82a0ba70bae87ffcd22a0d67307c9f052d22b0cad0b1187e542d1a172d0f96820b43fe23c210f6687aac14c6083b0643822ac3df617fb1ea38300c3daa167d064e82a52f82b1fff3be28359ad82b1fff0402824f4510e2f47125385d9c902a56c533f2520561b0a7d70b80ac588c3f2a0d25057189a1c139a08ab04dd91814afcb0aab0ffd59f96115a16230fff87fc4928a08090b8487e142c8a0b2d043385734105a09510531906c4190e08ab0f7d85fec1a0e3d470601879f42dfa3bdb102387e9c183a0823062c825b418861f9d042e953943d326ce50fa982a4c19260d8b058087f442fe96ce59f55826c43fa229faaa72c2f143e8a0bb1126089a743ea568e58400832b42c461fff0fca945941ace175d340285fec3ff608070603822ac15561eab06d587cac14d6163b0f1d82dec15f60c8704c38786c11b61795307c9df14174e08050ff8831148e8a0ba4a8b2c588c2d1a1e3d0b9687cb4d00a082d0bfd87fc411561ecd13205e99671de48c50bb8832b43fe20809296298614165a0b4d0b8487b342d9a09092be293c944fe2718530628f0848c0a0c03040187aac11561e7d0b7e87df417361efb040e8811c153a1611376299a94f34a099106c882e44182e1617058b826c41592168504698a32c3bb179a5845695a943c92094905fb857dc18ee1e7704bb859dc2cb2095120d882a62ad4b44a52d9259a962ee20a230f02824141a0a0b05050f8263c159e0caf05178ac841592095105d98776415260d72a252c5dc414460c4d052682f7c175e08bf13938259412a20a930b4587ed29e4b0b7b1730822ac19fa1efb0bfd8f51ab64b08ad06569c6145cc260c51e1091814180608030f55822ac3cfa16fd0fbe82e6c16b61efb040e8811c183a0a9d0b089bb14984a0c8f054785d3c129e0c4f0b4795b1418b209510b42825b48362085d0f4c82514178a0d45253882e92984b08ad2b62827742c7e083f0ae7824bc3bbe09af04b68596412a26ac5042e906c4174a09450f4c5df16e8326d04abe2c22b42c461fa506328265c2bde165f062f85d74a38a1fb50bda825443e06) (ReplayFast.packedGroup 6 0x9cb041c85f643b86091d066c8244ca379487d8b418320ca37a45bd066c82a4c3c660d7304e487762ef7b16853dde55ef63ffe1ea7279e824daf77b1fd1345e9b2f42d060c833e5e916f415261f530580933c413260bb106c98574c49dd45bd84568288c2e160d8b0b2587f2c957951bd84568288c14e616730f39825cc3d260d930bc98214c17160c2b06a582a2c957b0ca304b685cd43b9a1de504fa5f2f6115a3da505115b2f65fe20d73351e820e43dea16f50f648b794160168bd9bf882a4c1ae65a09066c933c4af617f3d8fff82d9c2ede4f3d8f7c9aeb2ee7b1fff059c9ecf48e7b08310f535ecf677de5d3d35d65acf611561eab0bed85fec3ef6433d86018b0ac10055d3dacc898d74106e1de706db8211c2d6e17370fdb834dc196e1e37055b824dc3d06080d04a1963742c6e1685361e830c41462423d17f89a8f61ae608390f6489e84c7620b00a11ec35441602330116205b0f613c217712fee82f142f8a0b450ee18272c2b960a930f4987b4c3fa616f106a898022bfbb71dd06a89fd74ebba0a930f598272c3b86162539ac820ac14561e930bc9833cc2d660cb90f748276417d175dd8bb88324c3da60d8b058085bc417ca0bcd0bfa5c776115a52dd05498324c11e6164b0fe585ae4e6b21dc30ae587a4c16e608390f64825b42d520b00a96ec22b417fe0d730ba58272c10721dc30f649cd642bba082b042e91dc2b1bb7f7106018200c853a08ab05bd8321cacd97f5da5ae82a4c13961dc339ac820ac18561e9306c9833cc1326535ca5aec324c11e6535d977e82c02c6bb4e9d0bfd822ac3e560a6b04f58f904fee21ff53ace9a974abda515d248e9a474b4b9515d8bb882b84144e172706a385d1c3e8e0bc70b42820c412a252a92eb856976e73a545cb52ec5dc414461e05048283414143e0caf0f379e54412a2083131e855176e832505d06b7822bc3ede0ccf0b4294d6485d9505d841890e7418be1dcf06d7834bc1286168506a296e742ca24d9d20f056e76c9e20d89218e90782e73b08ad0511832f48a39439db6ce87b3ccc5a16aeb6ced0bb49b3b4cf926785d67653b60800aacec22b411e6164b04b682d0cc639699d845687d4c3d661eb1050c893bc3d9215d314d2825b29d3b162306018200c2b7a1e7d214e822ac813a1ff50f9685cb411c64550a14ec2004195a0a1b0bed881443d2a273104a0878843cba08e90b0a85e6414d20bdb0bd58306a813b0b7b06438c8acacda761d228e5dc76115a0cad05118588c2c961fcb04b68328c183a16631ec158c76155216b8a18ec262449de220704e987a4c19e60b010b6085ae28a3b55ed248e9c474d23b621d0b2b52476d03a08beb88edf874143e1ebf055f93bb2fc3b7bed0af785c7c3d3e66b0bb0ec5dc411c20ce105708351c2e8e1f4705a385a14a43b0d453598588762ee2099106c882e442c2e0917058b87c5c1a8a09430b4287a0c87a1681d8bb88288c109a0c4d052699264c6e209510f41820c4128608750efa8afc42d157bed845682ffc9bda08313a0c93bb42d5a0bad0fd78577412a257a8a6f6c2bbc3dde4eecaaf6c22b43c920d490afb879dc2cee097706bb820c412a2168506a287ce4bba25a08a776d6db485da0c5f0ee7836bc3ede73350b42820c4a5c20d890b28993c285db78ed04578333c12a21e830b4295ec49e6a0cd90bec5e3b6106209432004836c43ea616d305498214c18e608f30fe585f2ce6b21dc325f887a0c1a8a0c2eadb6d2db42c0262e8a5b6d33c411820ac10b6083304c2da6e6d04a190024f2da55090617831648799796d84a887ac4d8d21f530ae282a4c49c5616d8ee787dbc1a5e0c5931e65b9b6115e0ccf0b4294d62acdb0cad19c18588a8cdb08010656829ec2cf61e7b04bd822ac15561eab06d58276c16f616db041d8301c18060803161585c345e2230b0a436c32b419d20ae9137382a7410397fad8fff825e4cf5a3bbb2a8285de418cd67ad8fff956b4d75a0af90f535aeb62c463d971f9a8200c3fe25871060987e641612265b3e7882cb2ab5b1e8d17f9974b28b5b1fff06aa8dfecc01a738d24e69dab412f26b05057c87a9cdd5b1e8d17f990cb2ed5b1fff0fca9a8b42ff61ffb04038301c407608ab055587aac1b560aa704d38299c3cce1f6705738279c170e17670535827ac2c761e3b05bd8781c190e0d870b6d8261c19d61e1b041d8236c2f2a432d0f5383034da5a633521c69bb342f4d432d8ffc87a34ba5b2cd51fe15b4b610020cad0fca9c4b43f0208150f4a85b943d3a162104745c4b63ffe4cf105609e8b415d208050efc90e3410ce17a73316c5a1412a26c68bd16c20048a9a0cacb516c7ffcd00a460506018200cd01a17a70455879f419fa16fd05538269c14ce1e670fb382b9c13ce0b870bb38286c2fb61fa7040683164cb9a1ea7376693734fe9a4cf10f7c82b042d820cc1063398f36128643cd86a285ae43d32374905795373610021f81040a99132cb9b16230ffc87a345bf608e30f96527362e1a468d0f9685cb4115616cd0bfd8c70add9b1fff38a69ed348c0a0c030401822ac19fa16fd050d85f6c3f4e7f4d0f7c877e418ce086704188250c1a8a6a850580832a42d7208f306799c33615261e930fa98274c55dd7f4d84008588c15d22dfb0fa08238c3d2a1ed505965ed3610020cad0fff85fec100e08ab0f5582dec8d1a1e1b041d85d9c902a494d05749153618521f41040e87f943d29494d8fff93132e29b0801065687ffc3f2a1f81040a9913411564605234687fec100e1767055587aac902a16db0f0d820ec3d2a16e50f4e82ba4989b1ef93390820c418cd644d865687e5415b617db0bfd87a54132a0c03064e85c342dc97f8d86568588c3f2a0a630643822ac2fb61efb0bfd87a5418064b8d864e859f2e71b08010f3085e843f01438d8b1191a343fe20c4528c68298c19fa082d22a282f54174a16130ff287be41985518d8400832b43f2a1ecd053e85b8c10221f81040a85e84b1e9468d8b869ea363e5a16cd11605aa361002488d340285fec1156))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9310b619934ad7a70a230ffc87be43bf20be7044b85c5cc0c6083104a18795c2e1a1f2d0b9682b342b9a6ad33b6987b8c105a0ca3052b8320cb90672830b289c98aeda7162312a38298cdbea0c8731429a012d5a7082b061587a4c1b260b8b044585cd43be95cd3845587aac143617fb0fbd9648ac9a7162331a98795c2e1a1f2d0b9682b34b6a6082d04098200c3ff6080710a382aac3d560c6b0f0d8ec6c15d15b538b118951c5bf60a631cd085feac6a708b53ea950d4e6ff6466cbea9c5dc414466f130f8182a0c11061e833e5e85c5cc3260a930fa985d2c9f265c530f58836c43ca209b5267887b0419820bf505c585e2c3d260d9304e9820ac146616f1065185f34eb855c5384568288c17fe1e2512778274c17a615dd0fce87a4c10a60b8b0b95858ac2fea0ca30ee69124c14ad4f9384568288c17fe0bd1041887f44ac06089728c98f30413a60bd30f498214c2b8615dd05ce85cac2c560ca322498295c3b9a1de304a282314d925519386c496c4ac32708ad05118362c2c961fcb0595825b4e6b20ca322498295c3b9a1de504be85fd43bc6083104a282314112e6c93868b836a419d2087915a38286a89271f11068b823141afa1de30ae682cb4d12a70150ffd8d59c2c716f13b68987f44ac066b1312778bfc43ea65b13a67882ec2d6271ed305e982a4c10a6168b04e5858aca2064082b689c5dc4115a538304a8879442e2e6f6306218250c3c860a43044b9a04c3f96082b0615858ac15261e9306c98214c3ea6168b06198264c12960bd30580825b449de16f105b2836c4198273e30b448573419ea0b2d05a685ed2d027177105119cd641946174d2f719a78cebc60a93064987b4c10660b01127785bc4179a1e110b449cf8e128a1f45063c8345c2f360da904559378e14360ce8baf1c22b417fe174b0f1582d8c143a15dcb4f1c2a14170a1e170ee482ba4187235670b0d57b8e17fe17ff0fff8295cc01a6a8d2678827842c221f110b608345cc9c60a9305058342c2e9608350aee82d943b7a0954b271c5dc417fe1ed3045982ecc3d9616f105be87d143d320999062c85ba2dec70bff0bff87ffcb9067263052b98034d51a4cf104f087b04d2c673590ee18272c2b961dcb054987a4c1b261ff306c58582c16164662b4b1c2ffc2ffe1fff0fe5820ac14560a930f4985e4c14160d0b05c58302c8cc7083505fa82e54156a1eb5062a5c98e2ee275dd05498272c3b861e2539ac836c41056162b267887a4c10a60be505c582f4c2fea0bcd0b785818e3df21df9044b85c5cdf4708310f4182544a70557a3a6d185e24154a1ff104f5877ac11561eab050d85fec2d561f7b06019ce3490d94da38fff916b4a6460b210bb09ce3416c21f2b065585aac17560aa704d38299c3cce1f6705738279c170e1ea7045582aac3d5617ab05ad829ec3df617fb0bdd82fec3bd61687047d8300c1006322b3301959b42ece17a7057c83434902a0cad0b1192534b6460d6d0f7e8204c18260b2d05d285c244d0d5b238b1187e542cfa08e3118754c8e3ffe7fad23369bab4939a5783053387d9c13ce1ea70bb383034d2455923a4368300ad2470a2305ff87ffc8f06578305538269c3cce0ae705c382d9c2ece7f032ae182a0c11067cbd2fe195ea488461eb112778274c17a61e930429857741716162b30115108e14460bff0fa982a4c2bba0d8b0fe59808e3bca0ca30ee685fd2bf870a230f28826d44f420bf505c585e2c3d260d9332008274c10560a330458933c4198224c1065182f34eb870cc50b445570ea0866ac32e4187944ebba0a9304e58770c3c4a735906d8820ac2c564cf10f6087a4c10a60b8b05e985fd4179a24c0b561c22b414460bff0fff8250c3c860a43063387be47ef638fd330185d9c12a21e5104339290c15261f530ba5878acd6860bd304298270c2bba0a1d0b158328cf286174d054282d8ad6871fff1277893041b620bcd2678833043fe21f853ca1820ac3d260c33222185a22f28708ad05118588c17fe1fff39ac8328c2cc6174d0aee8287414c60b630b6282e14174a17a70fad8772447814a438fff8324c3da608330580893bc49820bcd0f0887fc42d121f852221c25143e8a0ba50fd387d6c1b5236fca821c7ffca70672830bb38250c18ce1ef91c7e9980aaf076bad0f7c9ce0a8f071fff0f5395ef4d75a0b3939c1c77e4ba79538384568288caf5272830f218290c83060a930f698592c3f9624ef04b68328c3d620b650ba68f6ec11a5418384568288c17fe1f530b4587ac449de0bd30aee8214c3c3a162b113c829d2e5075c830f588789449de2ffb0ee15720e3ea616d305498214c3f9617cb20415120e2ee216f11bf882f4c1526085304e5858ac810773590ee15fc0e3ffe09d132fe91c0cee7a1df935d691cf28e071fff38429fcf4af7a6bad06338e3f417a21fd1330185d9cac066e031e6f9440c6fe20a930b2987d4c13961dc30f12957f2a2070af5063a821d416ca174d3e5e5b80e150608833e5e9180aac071e5114ef5980e2e1a3ec6a301c5dc4a4060a930f6985bc410121ff0a901c7ffc2ca61f530ba59300c49de55fca601c22b414460bff0fff8274c2ba60bd30f498364c10a60b8b0b958222c2c5673590b0e857743bca0b9d31fe8328c110617350bb3827d42e1a15cd0b9658ff63ffe1ee30ee68778c128a08c5169d87e9aabfb0aa105d8597f63db2773d3f9e95ef42ee20a2305e887f44fafa577d0f218290cd5fa72fd0f42826142de20ca305e98214c2c556afd8b418320cf97972fd8bb8822b4144640fd054987b4c18e6164b0fe585bc419b2096d39ac8328c2fb21dbd046685dcc4a960b62a07ec7ffc2ca60d730bec83364154257b0abbed35f4dafa1e83253e835cc139617d90ee183364e6b23a9b0b395f5f62ee216511d805b5f6ef7a5a7ca6bec5dc414460bff0612857143d0a09850b7887b4c13a60bd3054987a4c10a6174b04e585cac2c561dc3065185a0c5af615dcad3ed21f4d8fa4a7d8549831cc3f960cd939ac85f64595a1dc2b63ec22b41ae6) (ReplayFast.packedGroup 6 0x17fb0ffd8201c180e08ab055587aac1b561f2b04f585a6c2f360b7b057d8321c18d61feb06cd85b6c130e085b041d832ec2e0e08db0fc08230413c228610f1082c441442162105e782844132a1e950597894842cb20d090b0487fd4bc360931047c9246c174a5d1b0f3a87d94103a1629069c85ebcffd61623060987f8c16b95d1b86568588c3f2a0b8d0b72832742d3a16e3041187f8c14c5491b8bff82c94efd617af056485a149c355e1b8bff892f4136d4e1b86568288c2c4617ff0fca824c488360b8d0b7285f0c2bf20c1d064e833bc2dc60d45053190aac3dc617bd10755106e195a16230f3a832343eca74ab0502820743e867feb853185b8cb8d615bd14555dfae2ff20bf905c6879d43eca162932555afae180608030ade879f4e15608c12ab9820242e2208010bff834fcb9d608ab04cd85f6c3df623811398827841a1216090ff0858443c420b11102882f3c408e0995059785964151a09b7057c971ac515617af2435834e2b9d717ff0f9585a6c2f360b7b0efd8321cacda322b05e78f0ec165e1659126a8996c13c20d090b0485844e8d656ab2fd587b64116a736b04db8f1744919736b8b1185ffc11f269ab0677859e4128a0c130f7e8298c1b3a176322d582aac3fb62c2b0ffa971ac84d60a1904129c9acb4d60a930f69820ccee3a3d010ee685a22b4d717530fa982d443d61726b8bb882f4473de16f0a135c22b42d9233a0ae35c7acc1526164b2d9a5d1ae2ffe09790592921ac15b217af0f3c96aaa90d717ff0f6c85be417f20cef34d5826dabf5756ab0f6c99eac491a1ff5125e59eae2c4617ff04db823e4d3560cef0b3c8304c14c6176322d582aac3fb608bb05838b0ac49520b8ca2d5c7fac1b364ec5069c5a6ae16520d45041887a64e9f208731e80893bc2f260bcd0b1985a22ad5717ff056c85ebc14f25aab856485a1419de0a1905948351450a142ab8bff826dc1062559d04f08cd6ae9570a8d064690f2ac95716f90bfc82fe42db20b8d0b68824e2e15762f30400542ae15561eab0bd5859ac2d0e6f2b847d98be29e570801065696644fa561f810f95832acc01a08ab055585fecc89a15db17fe5f4ae100217110f10828842c4255733226834243fc216090584822acc742169b0bcd82eec16f61e8d0b469c8ac3d2a1fdb041d82aac3d5609fb0f3d8201c461d722b8656910ac180608031788832742db6081d055585df42cf6269aa215c32b42c461f950ffd8201c180e0aab0f55836ac1b3616db042d825ec2dca0b2d0b4e87a74185a21470bf18284c879616f90b6c824e287970a05056c879e2bb97080106568588c2ffe1f9504318318c3dae0b6d067685dfc46420c490bfd87fec100e0c07101d822ac15561eab06d587cac13d609db0b6d820ec12f63e410b869332c3f0216e50f1087a52999708010b8083504e66564cb8400832b42c4617ff0fff859a41a7a754b0ef687af4137a0863063187b5c16da177f0b7388c8416c217fb040394ae411561eab0f6c827ac3c362a9b047485884c415754b8b1185ffc3ffe428b2045858142e0a1f05066382a5c3d2e1777047b82fbc123e0b1f044f8367c13e209a305d18599c18920b611efe82cdc63fa09790f7c877e412de0aaf29c587834100217e106a0879042d9e168538058587c2e1a0d950bed87f6c107608ab055587aac1276173b04fd8201c3e6a1f7510238300aa71708012cc5822ac2fb617fb32268200c2baa1e21139887e04112a5c72acc5c20043e560bbb0fc0820043f2a17110f10919b4185a172d059685c34139a09bb06dd82aac3d561fdb0ffd87b6c5e221e94a145c20042ffe1fff0bab8203c3b7e08e7062482d8472b62667053d822ac3e56466d0b8889c02811717ff0fff94ccc16fe08ff041387d5c11ae0c0f05078347c16be15bf067382d84ea160aa505c487fc413d65cd30ef55d42e100217ff1df78e3bc136e0af93c3987be43bf20cef0bd787834ece67ff30b8085f84179e16853805832fc11ca620b260587a542fb666f319605882e100617fb0455827ac64d61ff0a605c32b43cba440aaa05c22ac13b61614a205c2f842baa1ff10b0a891842bd5700b84a887a0c9fe643593eb85ffceaae6080933799cfca9fe716853634877442fa237f1224182a4c2e720d732d045cfce2ffe083126f987f84179e168504f09ebca9be708010bfd87fec100e08ab055587aac3e561feb0f0d832ec3f020b8d0f10858843fc21e95047487d94125166f38bed89dace4e57af384008300c100615bd0f3e913ccc5e71f810b5582eacc01a6cf38f5585eac6a361687047d8c8aa89e70801065685ffc11821e210b1085c4416221e95069f82cbc193a0c5926b9822ac16f6081d06ce85df4ff1a166321b982f345a860b00a1b9cf404fafa1ed305499a6729ae717eb050d8fcaaaae71f950ff8827ac3bd60beb045587aac2f56086b0bfd87dec3d0e0c030401959b4142176739031971ccb4e61ff0a339c93bc7ff57a7386908df0ab4e708011a158bf2ce4e7083b0f558201c1806372b0401571ce3e560bab045585eac2fb617fb047d90cf2f0e717ff1fcb94ec48db23d9710fe8fcd42b7a0bcf069f8200c13c216110f3e98ecc3fea6bb31a1587fc2d767486d16158346c2f560a3ab1d9c2004195a0a230b1185ffc3fe20809068482f84174a0945060987e64165e265b1a8d8316419d208c10f108286c2c360d1b3fc6822ac155617ab0b31821f42cb60b7b0b6d828ec103a09c50f4a8367416721e6517888c96c116a1e9304e98582c3e160a4b04158f40449de173506668328c17a217cd0f2a825541486168905aa827d453420a32b999c58543d2953338400832b43ffe4a3305a485d24102e16810f768369c18920b6104748286c2c361e1b068d822ac15561eab0bd5827ac13b616db0f3d8201c1476660304018bc44454d4a33840087ffcaf461e910fc88214418a21f870ff385a5c172e0b570b6b85f5c3de216a7062482d84dfa60af90fbc82f9c3d1a3572b7e9d0d4ccfa61e0d35e99ef4acfa70be70f468e52af7a7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b34a933d56b4b38d6267a0139671a84cf094b34d08364cc88d6c67859082034e74e49c734039219a88cf16230f6685c244f822546a433c7ffc3d4e1fff2ad6827e417f20c6704338250c3d065b350b258252c15260d9304e5830ac810573a78fff8359cf82a3da111305f69eec4e1ff5375387ffccb4e69c73cd35969e3ffe59a73cd3c28341acd59a78fff87834c04d49a78b2582d2c152608530b9987e4c76a60b68b753c20043ffe1725045282a94109217890f5387fc413d615eb0ef582fac11560aab0f5585eac2fd6099b0bed87bec2ff61f9b05fd85aac3d361f7b0f4382c3418060803198e8c8ac1ace15bd10238b0ac3f4e3c3b05909389cea4e0867265d828e4188216d90fc08208418424f3aba93c2b242d0a5b350b258252c15260d930b9987acc3de60c2b05b485fa4e6b21f1904925389ef38e0800bb13c7ffc795a5b3506b38592c1696170d05498214c3ea61f93361382c84ed8e69c6b613c7ffc904e0aa504249ff1c3d4e086706d89931c176148278fff9a71ce66a60278f539009e7aa62b52bfe3c20043ffe08a5042485e243d4e1ff105d8827ac3bd60a51045587aac2fd6099b0bed87bec2ff61f7b06018200c408e2c2b069c9e71e14824ec4ace3c7ffc593969c7a4e69271e14f61e7b04bd822ac3d560dab05bd820ec180e433cbb63c7ffc109217890f5387fc4194209eb0ef59acf41acd52c7862497414be8e1e910b4b82d5c2dae48c7047c9601ac98f0b3120035131e1b1670cd05c55631e3fea68c7b4039c2d2918f0be71ca587a347fe560c78b1187cb46042172cafa3d151c19f209dd39a35dd1e14161654aba3c2fcc2fe60a930bc98324c3da60ad3215d5cd1e3fde1f9705ef820fcf28d7d47853d825ec11560dab0603981eaaa8f1f2b31429641a8a8f77bb27fd5e51ed10e17fb0ffd8201c180e08ab055587aac1b561f2b04f585a6c2f36093b05dd82dec15f61feb06cd85b6c2e760cfb042d832ec12f652870498880ec888e25210f965911e2ba67ffaa223c2a4490f64ffb04f0820043fe22521126a8342417c21609059687e042c421e210588827742b9e092f0b2c832b42c461f950f9a8851c185a0b25040985f8c16ba081d060e91a1c3e1a17c30afc85fe419ca0b6f04d7828a41a8a0831056485a14133a559d0ade8cd6a8d0f0cad0bc690f2c2f064cbb0f4e823d2a50f748727fd8f9043fea4e071d5a895ac3fe17487951088b2c9c0d64878b1187cb42e5a082d11205a21e100679071ca587a34d60e2a210f95832acc01a5907045582aac14f61efb0bdd8a67463416b078bb8952ec9376080904ee8577caa0e16f13683c574c1b26094b2d9a5541e179a25a91e7c8f812f20f580720835641e2d560bab0f5585eac2d0e08fb235d5041ea9766e0727fd9381adc0f76072703c2774116d7607916583184134216ab367982eaab40f164b04a582a4c1b261f530ae9893bc2d617c0784718204c4a8d6c078b1187e543e5a08e304e688b0411561ebaac03d801cd00f281f0fc98214c16965b34b003c7834e1694007bafc82c02fff71771240a918346d814ffb840093cacaff717013b9d59fee17fe17ff0fff82dfc2efe1f7f047f8209c184e1f57046b8303c1a3e0b5f0adf8339cd2f61e890b9282294154a1f8905c4826dc3fe209eb0af5877ac17d661bb045582aac3d5617ab05e78286c133617db0f7d85fec3f360bfb0b5587a6c3ef61e87057c8300c1006331d19158811c165e3c3b062c965ec3c9e09dd0fef88b2c58561ff52d9a8592c16960a93042987d4c2e661f93140f836c4176222eb04e8829442f5e0d390b1c833242db20b690694859e2b2f730cb24365a5ee2ffe49bb373d905ec15f209b6a0bdc5ffc77de0cf90f275b9ee2ffe787b04db8efbc3c9e6a7b04ee9e6ec3fbd6a7b8b508a88478d61f2b065585aacc01a08ab055587aac2ff6166b0b4398be41005787ba6dd9c1ecff75687b901d952ea90f717e121cd5c1ee2c1a5304a83ddccd4da09607b85bd8321c8d757fbb8bff87f7cb37679bb3bddc3184134222cb0f9585aac1756600d045587aac2f5617fb0b43823ec1006322b1a8d536ee2ffe0b21209487f7cb37679bb85f09b16ab37717ff326587f7a937708012d5d85c04aae561bb84f5877ac17d608ab0f5585eac2ff61f7b0f4391aee1806566d040156aeec4161ff104f5822ac2ff654bb2c5d50aee160224ef1a32572ee2c1a60f93682532ee1272743b069c552eec01a2e151bc08e9ac663958bb8ff8857ac3bd60beb055587aac2f56166b0fbd87a1cc5f14f3b8b7c859e2ee770cad261d9a4ec10061e5d2605827c4ba76170d0472836542fb615d52a05574ee2baa161504ed8776c11561eab0f5d829ec3f76723ab49dc20042ff61ffb04038301c11560aab0f55836ac177609bb041d825ec17c20d4106ca85c345582723b8b1187e5413460ba304e682cb413aa0c2ca61dd8f6ca875743b8b7c85b62a877080105f0835042fc21e950bed87f6c107608ab055587aac13d60bbb04dd827ec3cf60807040187fc42c461f9504d182734165a1dd514ce58f6e2c46170d04ca85f6c107608ab0f5582eec3cf608070b968ea04100569db84008588c2ffe6c5b0b8287c14110a0c85066382a5c2eee0bef058f827c41b1e495b226d85c34b8e61f81326d8265410761eab04038200c2c221e7d3bad5936e3c420800a26dd956c10061e7d040085844eeb61f810f95822ac2fb620513226857544e61775b8400823043c4217110588828842c42644d0b17822ac14b2179b0efd8f0ec3cf2096f0594835146c19655b840085feca0b608ab0f958bf0a92b70801065687e54180617fb0ffd8201c11560aab0f5587cac18d6089b0b6d820ec3f021e210508826543d2a17190b869716e3d3a16e4b62dc5ffc9e560b7f047f8209c3eae0c0f068f82d7c2b7e7d9b0f275416e195a1f950ffd96e6c100d5f9b86568588c408e1763044e857ec3f061eab0b0356e6e15561eab0b6d820ec3d2a0c9d0b7250e6e3fc25572becdc2004195a16230bff87e54d7d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4f2d279e93ea09e730ead27c2ffca6ee0b4ea527c358462d1724f98b49493e13ba1f9eb127cdaa453c20ceb3f4787aac3eb61e7b223387cb2c89f08d105ba5113e2c46504f0bd187e8c194e1fd73d475413eba0a0bff0fff9f63c2d4a390104498321c3d0e15d70b4f829fc3dce08ab0bd589e1c676a0beb132a87fc2fb1f0bff0fff9163cd31e169f0b338a58c7295458f9f1387a3413ba17deb4c7c7ffc8d1e16a73d475463ed62e1622b0c7c7e5465960c10bf47c7dac19d608ab0f55827ac190e1e7b324351a3ed61e7a8f84ee9643ab51f628f19f887fc413d64c8f0af558a3e756a5af719f887cac19564c8f845582aac3df617bb14ce5123e3fc23187040087fc43bd61eab0b558a1ac1442217cbf87c200447e6088d0ff087fc43bd61eab0b558a1ac14422e7cb587c2ffc918e15d6b987c2ffc3ffe17b70f5b82cdc3e6e08770f538224c166a6716b287c7ffc10920c490f535643e17fe1fff370785edc10ee08b70f538224c3c6a6296b707c2ffc3ffe6a0f0f738579c1ace08930f1a99c5ad41f0bff1f2d957dc2bfe1dff048782a7c19be0c7f057f828fc1ac21e8d280785a947202366b06438ced45499500fbffb9803e61e63b0d1f205ffde17fe097904fc82fe4630e16ef06378a14c3e5a5b350b668592c1296392705498364c3d0609cb06158250c101a4082aafbc224ca2ae7ef734fb8894c630d69f7987987cb4c3ee3b0d1720587de1ac21e3f1ca55fbde3d1a15c70b1f85e7c3c7e0cf90bae9cd1a8def0ba504dc830e2b5ef7b770455827ac6a4e24d51f9658bde17fe17ff0fff87dfc19fe0c27046b82c7c2ebe1dbf0673826dc3f126b770b528e404190e16870f43822ac3d5617ab0b5582fac54421ff13dbbc93544ca95b778ba88b4cad6ef17ff2b3b834d44119537785ff85ffc3ffe08f92fdb836943d4a467705bf87dfc11fe0cff041387d5c181e0a0f068f82c7c16be175f0adf876fc19ce66772b3bc5d74cff566778bff906da8cef0bff0fff83124154e09a706d38299c2cce1e6704b387d9c11ce0ae70b7387b9c13ce15e705c399c5c3c6a0d67065090b5aa0ef17ff0fff85e1c18920c26afdbd741417fe17ff0fff996dc3c02090105c38311c198e16c70fe38209c2c4e0d270f9387d6411260b350bae9b85aab6f42971020596de2ffe52b705bf823fc3eae0c0f068f82d7c2b7e5806a0dbc34d4b9761fdeaf5bc2004190e1687045587aac2fb616ab0fbd88b2c408234431c5983652a56f080105ff87ffcfc6e1f8d06ab85d5c2fee080f0f0f8797c1abe1fbf043f829fc12fe0d7f04738224c166a1f591cad829ec2cf61e7b04bd822ac15561eab06d587cac16f616db041d8301c926e0b21065085f7c4cce17e11020984dc3f02170d0b88931c2926f7a37309b9c1ec2fbd6137916588104938d7e37bc1b85e941b2e0cf70ef78257c11be1edf2c035e8de3fea70b4ad1bc588c152a17db041d822ac3d5609eb0643879ec100e1f2d0b969921c10067c0706015e0dedfae1605054b85ddc17de091f044f8367cb00d7fd7840095fecd3b56fd7b8eb829242fce1f77057b87fdc3c1e1f0f2c035af5e3f2a1ebb053d827343e5963d7853d87f84d80d7dd78b119975c13fa0afd0b8c8291414c565d78b1187ff410b20a7d19b55a75e180660c704015c75e17fe1fff336b87b5c2bae1fd70b538224c166a1f59338b59b5e3ffe6cd705538269c14ce1e670fb382b9c13ce5806a16bc7ffc3c6a6d1706b35b35e17fe50d71f2d8841c166a0ca10aff8275c121e0a9f066f96c5aa1af0bff34ab8e40411260b13064385a1c3d0e15ff04eb8243c153e0cdf063f82bfc11561eab0bd5829ec2d560beb2c638de048aae25c11310824b28aaf0bff0b5f83434d18d695784ee9455c3c1a6e56a8abc2ffc2c1e090f0b879fe5c2ded6e57a3cb9c95c14060bd70b6f87bfcd00d7a5784008e76c19220a21053c5c95e17fe74570fcb82b5cff2e09d6ae2bc7d1417a209110b445d15e17fe4457202b85bfa88af0bff242b8337cff2e179ea42bca07c3f26085305a597e5a80af175d33cb5fe5e3eb26296afcbc2ffc2eba741933cb82bfcb66967978fac99a5a8f2f0bff0bae94e5c3eb215ff04eb9765aa72f0bff354b9d064bd2e5d97854f8337c18fe0aff385a5565ea32e1f810400879ec3d56083b06a083652e32f0a7b1f205465e10021e7b0f55820ec55215e97b34b8267c2dbe1e7f0f7f9c2d2cd2f4d17061f9772cc12e22cab54bc2ffc15ae09d705eb9345ac52f5717214bc2dec2ef61f7b170a9325e11560aab0f55829ec3df617fb0bdd877ac3fe21fe1058488c3ac12f1f2b05d5822ac2f5617fb047d88c84ae2f2041268b59c5e2eba4d16a38bc20c412860cb8ad8bc2bfcda2d6b1784f582fac115617ab053d87a1c3e5a67550b965b45e2c1a507aa68bc7ffce22e6e17052387f9c134e0c4922a3827742ded71178fff87b1c172e1e6706249151ca0196e178fff9285c3ec20b870fc3831248a8e09dd0ae35a85e3faa3c16a50bc7ffcb02e08a70eeb85f5c13ce0c4922a3858fcc82e1ff53a0c5905ef02e160d3a0c5e05e72961fb6ac0bc7ffca58e0aa70b538299c3ece0ae70bc3833e43ffe69e70bd3986ecfa8e5be70bc487fc2b7cf1fff29f387fd4cece35cca9f3c7ffc3e5a5de72c0387a9abbcf09312cf3898843ffe17673cf3897328bcf2cd50ff85e79e804e4866acf3c7ffc9dcd69e78fff877a42cb240e70f449739c3fea72e70f5393b9ef9ce1fff25739e69acdcf0801065687e54193a1641057252b9e804e69c6b973c2ac43e620cb12d0396cd2f9cf080d0bb35739eeece1fff2ce39a39c2ece60e70f539009c938e4866b473c7ffcd38e40270f539839eda0e24eea073c7ffcfb4e17673db387fd4eecf1fff2ce399d9e3d1a68c70f535ed9e3ffe5167042485e24dd4e1ea70ff8827ac3bd608ab0f5585f6c2ff61f7b06018200c13ba0d67161582c8484ce5b34a8b3db19c101a1fff385a87a9cc4ce666729339271cb38d66678fff827e417f20c67043382b24934e) (ReplayFast.packedGroup 6 0x831055c823cc19e616f3054987a4c10a67d090f858212c12a234eaadbfcf65c7f2e7aaf10fe8200c2b7a1e7d124b87acc15260bb33257822ac3e56759d2784879dab2ff0a0d3f3f9e9fc3d2e091f1a999cafc166d7e7f8fc685d5c3f7e395b2a82825e43ff266af0f5b5e9fe2ee20a23303f831342c9a0b5705df859fc8e5e093f0fea941fc4bce787f0460879f4c415787f92f3827945ce208d4a43fc7a4c3c9620b6a83fd32bc4551607fa25f8e3bc77de77bf37dfc8aa4eff24caebbdfd21eccd7e09790efc87be4b6de1fb706db858dc126e1e370b429ecbc196e0a230f728250c770a20b72c6c8592c12960d4b05498364c2f2609cb06158322ce6b217350ee1827d419062566b35fcf65caa0a73051fcb9eabca57e0802b95fc2be4f2dd52bfb8cf9e6bc43fa685ebe5fc2eec2f7608ab055582d6cc95e0cab1865512fe10021f91042885b5cf67e0be70ffc82584450a16710fb582bac11560dab05bd8246c45525922bd9fc2be4ad5d5b3f865682ffc2ffe1fff229f857b4124e16ff0bbf85b9c11260b353da79bdbc187d453f840082ffc2ffe1fff2e82958fc170208d70aeb85a9c11260b353da7963bc10ad563f8bff968fcb1de0b7f2b57568fe2ffe1fff2c1f8283c2ebe0ce7317785a9472020c870b43822ac3d560a1b0b5587dec9d5d583f85ff87ffca7be16a51c808224c190e1687068782b7c15fe1ee7051f822ac3d5671cf050d85aac3ef644cf17d254f7e17fe1fff2eef82b7cfddd5ddf8fff9c07c8dde76ef3cef8f96c8bbf1e3506b35e77e195a16230fff9ed3c3dee083f06b394bbc1892472f0aef93c7caa0a3d97258f8573cf53e09af38cf822d4e8be08310fe882f4416de607126af8921c61963f970401913bc3e560cab05d5856f411560aab0bd582d6c3df617bb05fd823ecb646322b06b683074125e1efd062c8304c174a0a851bf882a4c3c661eb30ae4828629abf0cad0b11887f47e6a3e410bae8fe5c100638fb2277856f4c95e161b35a8822ac1556092f05dd9c0bc1b3609fb062c82cb46fe25b231023859d4159a0a93054e834e414c60a85302f5d17ebf3e21fd1f9a85d747f2e0803342fd92bc1156702f131082cb2c0bf1e330f598d6ec14315f9f845682c84490e30cb399a97b847f2e1f2b065585cd411560aab0f7d85eecb6460c1d04b68790c3bca367b05fa8362c17160a930f4987d4c13a642bab8cfd067c490e79af04015067e7e6a3e410bc687cec157608ab06d582dec12362214bd4fc7b64be3e0b6f0bae8fe5c100644ef224f8c32c3d420cab05d582aac2f56166b37955127e43fa64af35a8822ac14d6169b0bcd877ec15b23c3b3d2b57c7e10620943398f53c7e3bf21ef904d782dbc10620943398f8573c963f175d243d5cc7e9dde1685370f9aa14bdc21735388f85944160275dd05f282a4c17ea1f5305c58b64c55dd711fb941826c4190616830fa982a4c8b796e1f845682ffcb43e57a93941993c42d066f70ad0fc2ffc2ca24cf13aee85b0415261f530ba59c98c2d0615d90aee82ae419e616f30f498214c3e16084b29b85c07e10020cad0fff829942cca17ef06af832043eda09670fcf82cd418920d3d05b087a542fb61fdb041d822ac15561eab04f582eec18d609fb0f3d8201cf3df0c03040187e5450c20a11355796c8ac3df0d3d2d1b507be61d61f7abf77c7b9c18923e5b359753bbe2d0a700abb77c7ffc11ce72ef0bef51bbe17fe1fff0b4f8599c103e72ef9f2d9ed3aa5df3e5b1c7758bbe17fe17ff0fff87dfc19ce1fdf069a966eaa9df0bcd05e8857d289df16871f8b8fdeab1df0bff387782bfc8e9d70ef8fff96dbc15ce474ea077c7ffca6ee0ba6afb7d4ddc4a0d6f6f85ff85ffc3ffe16ff0bbf96dbc2dcd7b6f8bff9babab6df0c49059a9e5ba96df17ff05bf882daa6df08ab06d5895ea86df1fff0efc87be410ce78cf06335d5be2ffe1fff05bf82cd415cd796f84568288c17fe17ff0fff95abc18da1f3d045e832f4157a1e270b6b8783c113e08df0fdf82bfc3dfe0b7f057387d64112651af058691cbc167e1fd52bd7877e43df21faf0577820c412861ee537d799cbcbdc209650b9a9131c17e96faf99d298ca412a2367aabd7d54147b2e1ee50bae8fe5cf55e08033cd7887f4c95e09e10b08976be11560cd538178782c165a0a9305a69dd1af35f30cb0f50832ac2d5650ab05d5546bea6ee094eb0d7c2ffc2ffe1dff0449833fadd5f53770f2753abe6196219b17d255abe161a66afa87c85d74e8317aaf8ef58fc5c48c96aaf8584967d2955f1f950ff8827ac1156086b050d82ba41a320a10a657c2dec2ef64c970fbd592be195a1623050d87bec15d2486d054e85dec3ef60aab0f5585eec2d0e5b23053e824647b91672faba39a85a8e5f77f93d97d80344076680cb597c2ffc3ffe15ff069382c9c13ae15d704878343c153e169f066f831fc14fe0aff0f739593c2cd23bef0bdb9473c3fea7a2f04bc9fb3c17fe0a3f0b869733c2d7d462f8b8482e92f45f0af938e7943e4195a0bff0fca828fc2e1a175d1232900bc3fe20be13817822ac14360adb0bed98f3cb39e0ae8b817c7cac1776378133e7500beef9e1f2b0455829ec939e0b2cbbe7d5b3c5c820b2cb3e7c588ceb3a1ff106168996c1a120a1314bd833a2c79f0801050d82d6c15d20ce90b10825043fe2351b068483664174959cf84ea9716c3d2949cf9e208e482e39f0bff2f275473e17fe7acf247c828fafd9f0bff0efc87be418de78cf0b7755b3e3cf61eab0f0d8be92f59f1e1505b08a36c899e72cf90319c65c11561f2b32678f902b99f0bff0efc87be418de6fa30b775933eab2e0800a267c58f446b578cf8586882dc2c96094b05a582a4c1b2608530fa98574c3f2633a515775dd3e3e9e574fa9bb9113ce61d474f857c943e2f69f1e15326556d3e3ffe0a7b0f3d825ec11561eab06d587cac16f61e1b060388aa41806486d05908de1ce71a1ea706b382be4161a4084b0a7c7ffc174e53773d275793e16420b612982828faec9f730f051b5593e17fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16fd1ded82e943fe209c50bdc8807304c30bbb05bd91814c0f6486d0b0d82aacb69e09fb2d917d186195a0d6d45d0822ac16f61dfb0643ae184b69edfa0dc30c20043ff60807055587aac1ad60ceb0f0d833a415d20c29041487e0412420d710b38892f463e9dfa18b1187e541806080323029a75c90da087d191587bf4111a161b0f0d8204c18260aab0f5582cb413761f5b23178273317430cad050d85fec15d20a9d060178e86195a16230f95832ac2d560bab045582aac3d5617ab05ad829ec3df617fb0bdd82fec2d0e08fb115498034aa8e0c0304018c8acb6460d6d0f7e8204c18260b2d05d285c246af9e1a18fff9ecfc3d4dc1a18fff825e43ff256af0f5377a86195a162305ffa82842fda0a030bd187e8c3e4e0bd70feb85c3c133e16df0f3f87bfc2eda16a30effa228569421e3f05b0834f43d1a170d043b826fc15f2eca10efc87be42cde6fa304f77b286f55e3f976c5087e543df63860da50decfc10ee1ff904b0822342eba7aaf1fcbba285b14308ab3817900bbd1431f950f7d8d52c5a0588a1fbe0821dcf67e1e3f05b0834f4e59da0a1b5979ed3dfe820bdf0ae385bdc3fde1f970b1f85e7c10ae17df040f87bdc77de8121045b69c862ffe1fff047f833fc104e1f57046b8303c141e0d1f058f82d7c2b7e1dbf06738efbd024209b6e190c5ffc3ffe16a51c80986bc190e1687045587aac143616ab0fbdb148411ae0a0f27578339b8a430bff0fff8224c2bfe0d2704eb8575c121e0d0f054f85a7c19be0c7f053f87b9c77de17b74090c2be4ac7dfe21840082ffc3ffe1ff576e0a5f054c4217810b238343c111e0da70449b5f034c430bff0fffac8843bfe0b270aeb85a7c15be0a7f0f738efbc3c1a17b6d910c2004195a1fff0449b808414ca166504e385e5c2fde0d5f04ef8320412ceb42130f787e7b684394210b0687cdb28431ff904b09893c3fe209eb05f5822ac2f560b5b053d85fec444e1e870b96b7a043ffa1dd5193478086ba0a1fff5fe08579cf69e79a6dfe0c588daf8217a30fd187f5def821e0d043b7df063ff20961300775f07fe82b0c0cbe0c2ffc2ffe1fff0fbf833fc104e0c270fab8235c181e0a0f068f82c7c16be175f0adf876fc19ce3bef04dba770472025eb7395f87f7b3b83160d31777b7062ffeeec15ae09edbdeb8362f70f276d7063ffec9c10449b6704138e17970bf78357d63820966ece0c7ffcae9e0ba704a3b7b0393830bff0eff82b7cac9db1c18400832b5bd820a650b3285e3ca6ee1f375f60d293ca49ddec1aba787d3d9181eec18400832b417fe17ff0fff85e04169217490fa48591c102e08f704078283c1a1e088f044085a041b4e0a770449bfd04a6ee1ef7061b83585a982624f0ff8827ac11561f6b053d8889c16e2172d6cc08275475c5d4c184fc820343beea8c13f479463ce32e1ff104558234416d63318d460cb8646d31c8c1aba78e52c3c1a0a36d860ded3c8dde76ef042b87bdc77de1e0d045b7fd062ee20a230f0ab4d042c0a0905068285a5c16ee1f770af78787c2e3e1e9f7da095d3c131dfb419df78e3bc1a6e0af92397b69043df21e6f238b921fc19e5d3418456a910410ca0c650f3682b1c132e0b97057b82fbc2cbe1e5f0b0087eb5c88216691df78e3bcf6b20af9058691cbc10beda410efc87be42d5e0d6f7b2087744168a098904a182f34a9de178b0fc58212c1b2617930429828cc166616f32e2b87aa42d71f64184188250c17ea0d8b05c582a4c3d261f5304e9919cc7081da419ecb95414963e3097692087fc4e33e16cd0596749062c469c4114ce830b43df6081304558200c16f622a8ce20c2eec2f7608ab0555832ac2bd6177b186588aa4c79de441aba782e3b488317710b11bb6041a021e9106c885e4411e217e7054b8355c19ae1dd70fb8a760477de38ef0ef382c3415f2472f062b8cadc3faa0b2141c08fcd4aa0a4b1f0b0b827843fe20b09068482cb463fa15cd05099067c116a25470f72857d42cc63a4506c59f2f415260bbd06b28a25b07031ef90f8b87b9412864b04cec0d5d3c182ded818400832b5f9020a4905a485d24188e0817047b87fdc101e1e0f0440823b56d01d9818ff087fc413d615eb05f5822ac155617ab0f8d829ec2ff6166b054d87a1cd3ae7dd7064877a062c460a7d058c89f0414c5ce818b1182a8c19fa3d46db40f1a046451d6818bc285c6418720ad131eb71a0705021ff904b085da41436161b0f0d822ac15561eab04f582eec18d609fb0f3d8201c2eba79eec140decfc186dfc818bb8a8c043c0208e1067085b843f0e0cc70fe38289c2e4ee3010b349ad64161a8f010efc87be43e8e6fbf243d9a1ec3b8e80810603836ac12f61ee513b2857344a420b2cc040c300c100615bd0f3e9d87493760be105889c2ab1e036b051ecb954143b8e1fd565808fcd443fa175d06018200c2b7a1e7d325787b94bb5dcb0192438200c3cfa1ee5105b8ff0419a9e301aba78791b4603fa012ba78253c18ee0a4f0b278363c142eb5010ffa8e52c2c1a764eda80e18058a0231871ca5829c44ad5c501fc8085d74d0f5f901f0808ead52202088d58808f81418063d6104558d3c362035a8f3f879123b2203624f16b97840654421f2b065585aac11560aab0f5582d6c14f61efb0bfd85eec3bd631a10ff88588c533a0c2d062289f030c037b3f3b277e806115a16692cbf859243c92094906a487f9c2eee0bf70bfb82c3c77de0837058682be48e5e09f70bae832b42c46487b0b3b96ffc7b2e55051fcb8200c99fe15bd0f3e9f2fc61961f2b065585aac175608ab055587aac2f560b5b0f7d82fec2d0e08fb2d918c8ac1ada1e770f7e8316418260ba505428584476b617e8adffc77e43df2097706bb85a1493fe30cb0f9585aac175608ab0f5585eac2ff61687047d8300c95fe0802a4ffd33fc13c21611053d825ec11560dab0f95827ac180e759d06018200c3cee15bd0f3e9487295ff15bd0f3e8c8ac3cee0c5906a285fa460a20c98a67fc27842c225b7f0efc87be412ee0d770b4287b941286) (ReplayFast.packedGroup 6 0x90f054f8337c18fe0a7f41e885afdd7a2aa3115c28796591a2d33106b08b18ba663f1311e3dbb4c43e5616ab045587aac3ed60a7b0ef59179bda6308010ff8827ac2bd608ab055587dac2fb60a7b0b3582dc42e5a2d33040082ffc2e0217410648827542d2a2c62f898c200417fe9a31045587cac14d6a63106b8823ac15d67e8f0555836ac2db60c3b0648878842e022c63065687e5468a5a6318400ae8c4fd1e0a2106486e8c610025b7705b8668c63ed60a7b166a6a8c617febd91051a8f96d2462d23184ee82d3b2463080104b0b3f45c8621f2b045587dac14360b5b05b8835c43c12175105d2828846a360d997768790c610020cad4fe887dac15d608ab06d5829ac16f6091b0bae833a415d226817fe8740c62eba08010656833a415d209217fe8c7e041852283b064867f4610020b712dbb835c39fa32e930ff8827ac11561f6b050d82dc41ae2c7d18baea1f4610020ce905748248416821f80f5e8c2ffc2f6e5a4f057c834342cd20b592b1f64f4617fe1fff0aebb3e442d4d83d185ffac3459f2215ff06938275c121e0a9f066f831fdb3a217b72d2782be42cd20b592d9faf644161a3e5aece8ff34416b209611df7828d55da22e9304008caec49d60b7106b8827ac19a208ab0fc08286c1242eed18bae833a35da30cad0b1185b3411a20b710fb5823ac19d608ab055587aac12760bbb0b9d8281c3eb61e7b0696830b415460a1305d287cd43f0a644f0bba85a741085fcd185ff82d3d69a21f6b0675822ac3d561e7b64689ea3369a3080142688a88416e20d7106688b4cb09a31f2b0b55822ac3d560a7b0ef5a234591a309dd1f2d6234617fe660316316c34617fe1fff05538269c14ce1e670fb387b9c13ce0b875ea8b5545d6a20ba76428b5a441ab290510b668caec5d261fff1e568359c56a6204120f7893abd6a317591154af6443ef608fb0afe877f43d5617ab1b9d877ac1756378712756f5463ffe1ea7207782be42cd217592d9faf644161a45deeaa8e71442eb2bd91061a878d582a21f6b047582bac11560aab06d587cac18d6091b1bc382ba44576e151840087e55a721c1518400ad9446f0e0b7106b8893ac19a209eb0fc0822ac12424de2db28c7cac195616ab04d5822ac15561eab06d582b6c16760a7b0bfd85eec3bd60d3b0ff88588c2d9a08d1069682dc4185a08130f9a85ff4cdce644ece28c7ffc174ec8516b488356520a216cd195d8ba4c3ffe3cad06b38ad4c16e224eb04ba827ac1b2a08ab0bed721463ffe1e35164e7c14610d61f6b30c782dc320a31f2d053d859ec3cf608ab055587aac13d60c6b06759863c49d5cf918fac82cd57b21f791bc428fa5d7b21d7918b0696cfb2f230c2d12a382eec3d9a08ab053d87cb3772317ff1f4b8309b3723162305b882424578a0d2cc5c8c7b94179a0c310bfa74e4612820c10c9c8c2ffc2ffe1fff0b7f85dfc166a16e6dec8c32b42c460bff0bff87ffdad2209ed0af6877b43e7a086306318589c124e0ad70f6b8583c3e3e1f5f0bdf85bfc2efe16e7044983124464217fb045587cad9d220d4f29bb82edc544227f30f4682774187dce919df79ed3c176e7b3f061f75a462ffe1fff624883694a0ee9291067f8235c141e0b1f0baf876fc19ce9e1133fd8866c17123a42c948c2ffc3ffe0c49328782a9c134e0a670f338259c3ece1ee704f38579c170e40ef3da78359c161a0af9387771247fc42b7e14f08a00452422fa110449abc45a12208f70bf795d3c1b1dd0918fffa0245be2217977b888259b01231fff040bbdc441b4ddf11aba79853c142ef710d788c203c1abe574f0b277dc4610020cad4488b14442f020b490ba487d24110216817fa0a80443d1a0d615d0887c9413f2a5110ff8b178413d615eb05f5822ac155617ab0f8d829ec2ff6166b054d87a1c2e3269d736039f75ca31e0c90d288c826458a5c5118400832b5d2220a650b32afb042f1de911ffa08e52c3d1aa010c488e9844ec9e53770bc7bfd05402245471020823ec2f560bab1165bb8433c237b6f44087b847002292117d089d93c112653770bc7bfd050c22a010d308c29dca6ee0c36c308d56dcffadfa11f90882003742308010498a2045002292110449b8845e423098106c095d3c128d921185ffac043c42308010656b404410020cad3597bfd0540221e8d3127a44043fe20b490ba487d241102168104f5b1785b30208ab3f479463c12d61f1b04cdb7f8456d588118bff8283deb81b0118687b2703a0230a650b329c93c2f1da0118f7b95d3c3f1d8011865682fb42fda774eeff0c2004195a0b490fa4823243dee1e8d6b406df8610020cad05ff85ffc3ffe166965b085e9414ca16650ff685b1c138e0d970bcb833dc3bde17ef04af8357c2ebe08df056f87b7c13be0c810f4087db42dda09670449a6d85b6c20961252787e7c2ebab9e0e2f0c7e54142232c104356e787f6c2088d04c68297d6dc21eaf0fbca07841806c2e10574b07841a3209cee0f0c5a14b1b181e18bfd87fec100e08ab055587aac13d61feb0f0d89c6c15d1b6e1c970a1b842ff608ab05b5878c4610986e186018200d85c20ce95970822ac14f62d031eb09aabc7c09b2e1840d85e6414d192e1c0708300d69c2c2e1850d8586c3c3608ab055587aac13d60bbb0635827ec3cf679eeda70c33a415d21dc92fcd8f40c3f0a1f51687082e942eb61f5b055587aac1b360ceb0b1c82ee42ce1d0e18bdc87ae42ce216391ab3823ab01c31f950ffd8201c180e0aab0f55836ac18d61e1b046d833a415d21dc9050887e14610a17b905d27ed86c49e4aaf181d76d8702421f36cdb0c25e43ff25b3f0f9b72d86ba0a0bff0fffb0c854e42dea1055385a9c134e0da705338599c3cce1f67047382b9c3dce09e70af382e1cf69e0d6760d0b8685c74237870bae82004195af461773085fec100e08ab0f5582dac16f60ceb0f0d8207449ca0ce90574831a45c360b41128d7b986180608034130822ac14360b5b053d87bec19d2486d0bbd87dec15561eab0f2d877ac2d0e69d732579a0159d02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81493ab782cd4154e09a705338599c3cce08e704f382e1c1ace176704b2b8f24164290b0f1e4c7ffd8612fb490404a3b243e560bab045585eac143608fb115482ba419d20cc97ce485de43ef20c671c7d8219bf3930cad0fffb0c24416e164b0f258252c1a960a930f498364c2f260d7305c58574c3ce624c16f448319c19b238fb0434ac62410cd8ec98fffb0c259192175d056e882dc2c961e4b04a58352c15261e9306c985e4c3c660d7304e5878ac19e60b8b0ae9830ac3ce624c139acb7a2418ce0cd910dda932410ce1e830ee19f2f42e9a098520a08272417b1a4c98400b0c243ea21f855ca4859c42c62d7490fe487e03919308010fffb0c242ef21f7906338219c43761f510fc2859c42c621f810fe4b5d2415d21769115485ee446f60b7aeba4c586c3c360aab0f558366c3eb646f6fda4c7ffd86122e931a7e85d743ffec3090ff8827ac71fa08ab06338286c128620b71dc28592c3c96094b06a5a2e4415261e9306c985e4c2d160cf30ae9879cc498227fd043382365729308010fffb0c2415d20ce91c7d87f241a520c670fc08250c175208b906a287e9b02930bff0fff857fc1a4e09d7048782a7c2d3e0cdf053f82bfc3dce0a3f0b5f825843dca09651738a01251092175d105b8592c3c96094b06a582a4c3d260d930bc98272c19e60c2b0f399cd645d2632c1051182ffd86120a1b0674834a43fe21deb0f5587dec49ca16ef04a18770c3d060883046c8328c2e8a08b8c424c2ffd861217790fbc85bbc18de175d173d8e3eb00930bff618482025f71217790fbc85bbc18deb7890bae8e3eb6f13c309050d8246c11560dab0f9582bac46d5fb898bb8832b417fec3090bae82b74416e164b0f258252c1a960a930f498364c2f260d730b458272c171615d30615879cc2de2735905e6b7a242dde0cd960c487cac175608ab0bd58286c11f60ae906748e3ec199208690637ac626103a1e8305ec85f242d0a24c6e0c4f0c253d121f6b29b782babbd13094345c867a2617fed28904558321c1b0e868904e8859c414a21f51299887a0c18dd86898b1182ffc748a232506219f2f42dde1663053185b1457821612e944c200417fec309050d82ba419d20cc94204859c413a209211d2288c943f021ec3066c87f2417920c6f126385a1417b1848985ff87ffd8612d1090b5282694720208935ec88321c150e16870aff8349c13ae090f068782a7c19be0c7f0b7f87b9c11560aab0f558f96c146a1f6b050d859ac2d561f7b75848a8841ae209dd681882d3bd6130bff0bdb97dbc15f20b0d0b3496cfba613c30906d287a95fa12bd90e184c5ffd6be2175efe84c2ffc3ffe95097778831241092210705538269c14ce1e677d78654262ffe1fff047f833fc104e1f5706078347c16be15bf0673a7844c5de1f890b34b2023a2130bff0bff87ffd7fe20b7f0bbf87dfc11fe0cff04138309c3eae08d706078283c1a3e0b1f05af85d7c2b7e1dbf0673932153c2262ef5ec8859a42c6a0d3f5804b202412c2cfd1040485d742ffeb809045587cadd8120cef0506ad023d813080110dd82dc41ae217511bf96d0262ee2094325b78ee1412968b91186e610261002175115626e0263ed60b7106b885d443c1292f0e404c5ffc136e0af96bc86c0262ffe09790ffc87be43bf209b706779e33c2f5dbff1fbc8a4f45dde2b5f152f8825e4194abd911083a4fc417fe1fff05538269c14ce1e67057387b9c13ce0b870f1a8359da7e21ea721b797dbba7e309316e7864fc617fecf911f2d857fc1a4e09d7048782a7c19be0aff7af885edc3ff2d230faf8dfb3cb49db5f185ff87ffc15becf9104b3697c617fe1fff60f882a9c134e0da705338599c3cce1f67047382b9c2dce1ee704f382e1d51e2bd50e0f8c2ffd9f220d0f0b4f85bfd35e2f6f0f778c2ffc3ffe1dff67c88579bede30bff0fffb4bc4154e09a705338799c3ecefaf18f738279c170ebd50cd78c2ffc1262dcf167c8877fc1a1e0adf6978c5b0d1e6192f184008286c16b60ce905d2828841b32351aee78c2ffc3ffe09a706d38599c3cce0967047382b9c2dce1ee704f38579c1126a8f1065287fe57b227a8f12836a3c63ffe16c341e885d9d7f62d69115c285d6412b20d5978b8ab5c478f6080106568588c3f2aaf310f95832ac2d560bab045582aac3d5617ab0fb582b6c2fb60a7b0bfd9af5c17f61deb0b43823ec12e26c0705519921c188235cd102082ff43dfa0d6d0f2e85b941529ad71d6588ba4c3ffe09dd06b387fc4100209eb0ef5822ac3d561f6b0bed87dec16e220411a21836541a4228c2f8b8c7ffdb8e2acb14d18822ac3e5609db05bd8b274100220415b3882dc459aa17510f3d9e9cc3f01b6718400832b42c461f950475833ac15d67e8f055587aac1b5609fb0f3d8201c18761f2d0b968d10c78421ecd06908585410260d6d0b3e82ff3b8e38071045587cac16f60cad0b1187e555e620d710475833ac15d67e8f055587aac1b5609fb0f3d8201c18761f2d0b96a5e446b9a1ecd0409881041b2a4b8d05fe601c63ed60a7b1da36fec62c461fff061a878d41ace09dd15c282e9d3962cdb159d88de1c3e560cab045582aac3ed60b5b053d85eec12e209090f048ef141a59b3b186b887dac11d60aeb115d822ac15560dab05bd831ac123622a970a882ba39b6308015658b7ac5036208ab05b582eec16f622a954d882dc415d621bb06d58246c7d49a9b18f04a1f443c36091b0f55836ac3eb61e7b0575a6e44174981b18fb58286d8fa20b70ef58c32b42c461f2b065585aac175608ab055587aac2f561f6b050d82d6c14f617fb0f2d85a1c11f60b711154824243c120ce9069682e94142617b904e28298c2f520b99040e821f42ff99cb1dc58b32c559630b214c58732c63fe209eb0ef5822ac3d561f6b050d85aac3ef60b711154a1f4371633c7b17498de1b31631fff0bd8a02c44e0e1e3506b38243412ca90b1905b8592c15260bf3350b602c7ad222b8506acabcc43e5608ab78286bcc63ffe2b53164e63cc617fecf910aff8349c13ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c630bdb6b4a7d052bd9149c8aee45a4520979055285a95a2121ff54494a7844bede764f0f468d7347cb6cf917814624a62ffec8290b3487fe5dc5208ff041387d5c181e0d1f05af856fcb67e09b6f714c2ffc420eba291f2db3e442bfe0d2704eb8243c153e0cdf057fbd7c42f6dba298fffb20a4154e09a705338799c13ce0b872d9f87a9ba4530bff0bff87ffd9052d8290b4882a9c134e0a670f3387d9c19ce1ee704f382e1da61284890f1a87fd46b9abd516414b60a4111aa028ec14c5ffd27a208d6f414c5ffd60520a0ee414c5ffddde20cfef814c2ffda461b02985ff87ffc1a1ecf9106d3680a617fe1fff0b348ae157b2217d549c889c1c420e1e2d0b16a5f241a1e0b3506d365f263ffe) (ReplayFast.packedGroup 1 0xfffab4a43d4a09a515c293215a212166929bbb4ca4793a1ea6e994c2ffd5a521ea504d28ae14990ad1090b3494ddd9f22))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 10] (by decide)), ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), ⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 51] (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 3 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 4 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 1 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 3 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 51 0 4 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 2 (by decide))⟩⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 11 1 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 4 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 33 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 43 1 5 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 3 (by decide)), (m.bitC 46 1 4 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 105, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 105 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h105 : (2 ^ 105 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h87, h105, h121, h141, h143, h155, h158, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : assign p 52 = true := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b107

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 1275109379) (leaf 4496334851))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 14844279480323)) (.fork (leaf 23641312026627) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 96217938911367))) (.fork (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633159703) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 40136939708425) (leaf 57729259986953))) (.fork (.fork (leaf 57729796874309) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 51132727140365) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1761367) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 135804653084887) (leaf 122610110881943)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 141302345490641)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))))) (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 113039213249465437307715638) (leaf 136905775308983))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8523833435)) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 70926889607261))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4227333))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4210975) (leaf 4260127))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4292929)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4227429))) (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4424169))) (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 12080021515)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1138779)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 1990667))) (.fork (.fork (leaf 1138803) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 12550848566)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))))) (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (leaf 131955220676686))) (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc229454c393413da08149054c282c1b993f298bd9829cc13c60a130f7187b4c19020e211e94c2aa419d12d298bff87ffc49920971181485dfc3efe0be11d148d8a63e9626298ba58bec274532ef115a88c8a614761f8105e58372a58530a7b0f3d87d2c2d96210917784c0a615123fc89014c7a8c2e193fc99e648f7243e96234893e4c332c13960adb06ed88f262e1a1f8c9ee4c21545b93082b0495822ac2d560c9b044885cc417c21e89067087e0414a20acb05c285b2c5d613cc98fd58b3262d960acb17d8493266e122c491c048d52466921f4b045585aac641237b1052885cc266930bab11a4c29ec720216f516044d5262ffe1fff0bbf87dfc721209f1190487d2c661233f10448823ac101209cb06d585cc258930e4d0bff87ffc6c12390110c485dfc3efe2a090ba58372c3e960bcb05b5828ec56a20be906f4821f43f7a166d0ff6832b243132c8904f88e2241656172b0b658272c13560ddb0b7a8f82259130bab0fa5824ac7113089106e085bd442222cd11b048e4026e130cbb1d9887d2c2e962a089984c24ac16563d098fa585b2c2fb61f6b19f84e4263f5620f10b658842610762b509f04c2ac45c130c0906264d8263cf616cb05658a8261b821f809904c24ac2d563a309e04c5d8c3e852c098658826ac2d9622d09c04c5f6c10761f4b0b65824ac2d561fab131849fc614760bcb06e58ba0267e32b511b40837a27be3285104ed4b7c63df20a2114188325273e30de9063487e0263e30b910698487c614421f5104984bbc610aa082b049582dac1936089106f482fa43d1226810565833842d961e991758483c617561fab0fa585b2c16d60acb15b8c9a041bd1337185268a0c4112a0a210490832043dc617e306098278c3fc60a130f458212c141635509538c29342f16084b04f187f8c1c160c0b06e685b74175930718b6582b2c3f013fb1843485b125f630be10fc04dec610aa082b049585aac16d608910b988202413e20ce10fd5824a42d9616e9056589a025d631e7b1c8082e924d63089104d585b2c165532b1852685bcc54620be3058e838747163080b06e64a2c62ffe2f310fec830e43e1d2f318bff87c9c10720cc69d98c5aec2d9609ab0b9885a442cc20cbb0b5d826ec3e9616cb05e582eac13561f2b1318c27c4746339110b984a8c615e616f304f182f8c3d161f8b132885d8c1905283185268260c2f660c7304f18204c3fe6178b06c5899442f0625509ee8c220c10260d8a9ae8c33f41b9925d1856a82c541ae60be30fd9487462fd20a589f68c27d43d2a085b052d87d2c2d960bab1168c2cac13b638c09668c27c45182080904ed8a144156130d184268834613b60ddb0b658272c1356172b12884ad461c9a169d05ce832b27aa30e4d12c88360a6aa3265112a8c5d8c19060a830401885463efa0dcc9f28c308c5ca30ddd06564d94679220e4c9328c293413062c510fa1829f42cfa08829628c2d8c2ffa0c829228c332c11760abc9428c5b2c13553051852685dcc3ee609e305f185ecc10160b1519c8c387447230b1d06e64f64611460c6d0fee4d64645221f8092c8cba44195a0bed069e85a0c11460c229748c39341b060c6d06ee85a0c18c60c229148c37042e613c9184ce832741959349190d085f4a49230d9b18484e2462f820d949448c332c1195309187268215416ca0a6d0fd6821f24e230b9506ca829b42fda0cac9188c224410121f811a88c37043e61251185588e446101208909488c3704622309f11088c7e043f5616cb05654d84613c617d29308c5f6c10761f4b0b6585b6c58c21f8c9608c3884190134118fb0827c2482317bd0fde85eb43fb930118640880461b9a3fe186098284c141537e18ff485c624fc30d8313a08c38257c33b8117c0889044d823bc115508da844ec20c391f708e38243c30da906404fb862d620def0bdf879c24dc30e4d06c185d743eba17bc9170c26ec7f820bcb070487cac112138e191b085bd4109930e1842a824ac19b60891070485c324ec316b10bff87fbc18fe1e7091b0c5ac44ac21e7107038e5824ac31e871cb0c5bd42d1a0a8d06268b1842d960acb1e308e68449420cbb1130c7d2c17553c618b9087e0258c30d830fd5879ec4081386185868308a50c30c4d043e87ef47f430aa30b318308a6f4317b30fd98278c17c6177306b982f5416aa35a1841e880824b4309e304b94e6862dea2ea094d0c2f8c3ee531a184e487c62434309e305194fa8659420bd49750cf284189936a18b5887cdc10ee1e709550c5ac414de1e9f0f384f286764224a09650c5dcc13c617b29250c360c2d1a0a8d04f882c341c120c2304488920414f53b218bd587eac10d60ccb0b6582f2c11760acb06bd8c48252430aa306114c4861c9a0d8305468308c1546087d0bde85bb461020abc9110c304c19013c2186408284c1825342186c182eac14f609f104c68308a40430cdd0bde4ff0619761f4b05d589f06131209f09de0c5ac416ce08170f3848f062fb6083b0fa585b2c125616ab0fd5822442cc228c10b4887a443e6126c18b588371c1c4e1e709960c5f6c10761f4b0b65824ac3f5638c184488a306109a0c4d04c48382413e12f4184b282394568127418fa5829ec18452b418b58829344a821e7105df859fc1b9925418526827bc183e0dcc98a0c393412da08e50656830d42f5a083d0bde4a9062dea0c8d0426489062d620df50677879c268830d830fc682cd43e7a0c111020c308c7f030b0d04f84be062d620a1f0f3f879c2770316b1070282bbc3ce123818b588237c12de1e709ac0c5ac416de17df0f384a6061c9a0d9d054e832b27d031f350f8a4ba063fc21f809b40c5d2c4d030bc10fc04ea061c9a0c69053487e04195a2c8186e582f2c147524818fa5824aa71031f4b0ba58c2062fc21f809040c5ac42ffe1fef062f831fc19021e710bf188c063fc61f929e80c5ac43ffe16ef04df879c272030d830bff87ffc4402177f0fbf833fc3dde0dbf0fb18338c1845220186c185ffc11c60ae30b7182ffc103e3001853f85bfc1845) (ReplayFast.packedGroup 6 0xcbb176a48ad66daa3b3519cc8313460d21f4b066d832ec51ca322914c04bcd610b60cbb124887a52766b0a4d05a08ef5411220ae10ff085f843cc2176f0ba78276419520d4517ec832041b921f69066982b4c13c60be304e9828cc3fe61fd306ac82964187a17e906e6832142dba16989deac24ac1a56172b0f9587d2c199609cb05e585f6c15b60ddb04dd8a6045dab28e506264db561ade28d506e08ce64189a30690fa58c38259ab0e4d05ee821f410da1798946ac2b845eaa20d586468fd563fc22b9897aac5dbc3e6a22850ba58ba5411221e610fc082d042fc22c550ba78383413b20ca906a2831345fb209db064085b2c4f7209ab06c887cc258ab0b410bf085d3c13b20ca906a28bf6419020dc906b2834843ed20cd3056987b4c13c60be30509828cc1ae60a7306ac85d5413aa1f14974ac21541a56172b06658272c15b60ddb1e4ac5c3418992c9586c185ffc3ffe0855158a85bfc1586177f178ac9b8415761ebb1fe089f22562b17ff0fff884543efe1f271c3289a124a2b0bab108887d2c10b63890908ac39341b061fff1a72825f41afa1fcd061687b0c19fe0ca71cf2827d470ca2fe5180ac5b6c3e960bab15424bf96109a168d04f885eac3f560ccb0b658236c159638e504ba4979646020c0a9cf2c5bd4550a0bab0bd587d2c199616db071d832ec11760c5d0fde8f06454820abc9a72c9194144d24e584fa8bd9271cb17c10fc04a3961b060855043e8fd961546170c97b2c360c4cca084d062685a34151a2c6104f885b2c1756086b041d87d2c17962981065d835ec6ccb2921043e499962db609db0fa585b2c2e9617db1632c296c53023cf89232cde947649386585448a44250cb0a4d06098aae414260c0310544de963da20dd118884ee96149a09830bd98382c49b20b150640823942fc60c13155c87f8c14261ffd04258282c3e860dcd047e85c8c17920bac9652c7b941b9934a5852687aa4135230109452c278c3dc530a5866982b4c13c60be304e987f4c6fc13b25852687ffc6b0a1775134282dfc11fe0987050b829dc2dde0d9f0687836bc1a5e3825044e85c74123a0dcd0ff98278c3de617b5067a4e0963ffe2dc5056f89f14530239b91b7c827c24f8b17db041d87d2c2d9623590fd5827c25b8b0c151522827c46c522ec494e2c39343f7a087d0b9e8b9425d8b1fff049585aac197608910f9882b8418220be10408826243cc20d9105678efa43f0209d9065483514143208cb143c89ee419960c810fcd8236c1c4230390674835d419a60dfd04f18a6e413a621d09522c7ffc10aa0bab0fd587d2c2d96082b049585aac159608910f9882b843cc20d910fc08338478320b41050c8c614159d35858fff8a6144d0a0a7694c2c9a145109318584ec832a41a8a27b9143c832024d0b16f519428aa16490a09f09942c2eac450b1f4b045585aac14a21f309242c262417c22b989442c293413061fff05bf823fc130e0a170b778367c137e0d0f06d7834bc69f20a1d044e85c74123a3819056f837343fe6080b06058278c17c61fe30be9838cc3f260dd304258dbe413e20b091e8082a1415c20c110408820fc159e09d906548351414b20d590bf4828f42d920b610fa187b742d3136f985d587eac3e9616cb042d82b2c79f30d9505f287e0269f31fff042a8b6e413e20bab0fd587d2c2d96082b049585aac10b60acb041d8224465d21f310570879841b221f8106708f064168217c1050c82b3c13b20ca906a28a1e4190227b9056f8a6041b29287986f185f8c17c61fe307198374c43a127b986e4835941a4208e91dcc835027b730be304894b6e63ffe22b9056f8e6e66c52235894dcc28cc126609e30ff18334c15660ce90ba087ee255731ee3188c89b6245730e4d06c187ffc182a26290fa5824ac19760891197482b841822098905f0820443cc2083f1df487cd43f0208cb05658372c199616cb05e587e6c11b61e7b051d8c0e41aea0dfd14ec8288c18460c6304818caa42f79303987268a2a44d32081497ecc7b8c1bc617e304f182f8c3fc60cd307198374c3ed20a590b6485fa253b328d9126c89b647db30c81176cc35941a420a94936cc260c3dc617e304f187f8c3d16084b1dac4d36616c61f42926cc388471b30ce5064a4a366130617b306398278c1026178b06c58ed663e862b5985b18320a66b316cb041d48d661c9a0d830495832ec11220ae105f0820443cc23be90fc082b2c1b9616cb05e5879ec14762981162cc7ef410fa24598bee82f7418460d3d06564816613ea29810bed88f044f331f4b0b6d4ee6664d2091295ccc2134673328690b6d48e6613ea084d16ccc7b6c13b60ddb066585b2c13960b9b052d87aec61220b94934cc5fb43f793a9985b18f02255330d83058285c14123e0bf7040289266174a3899864d8f4242d35309984928320a41332b511e744fc6656a239f0978cc7e042e9608cb06e587d2c19960bcb05b5838ac1476091115a887ea41bd1311984f185d8c3d160c82970cc7a2c15053619864d8336c2db639a905d24c866100a2d28910cc89842d553c19840885f84622134198fff85bd414ed38198b7a87ffc3dea0ade900cc278c3fe53fe98fc9879c25fd309e305c94dfa63da60a1305394efa63ffe0c4f0567836bc190a0dd90b648351419521f69066982b4c13c60be3051987f4c1ab235a10b4c4cba63ffe16f50f9f4f3a61c9a0d83043e87ef4167a1f3d1f284c3a654d20ad29074cd24414b13f698f7185f8c13c61fe30f458212c4ca1336984f187a2a46d3096d06564f5a61c9a0d8315a8821f43f7a0b3d0656837742cda0c2305f4829ec74d31f4b05b54a9a617c61fd29934c2f8c15a5226995a8837a473e23fb09a34cd94410fa3d510fde4a1a63e9630698ba587e0240d30bab0fa585aac19620dc110884eea612e21ed110d44cea63e6a1f65058a4f6a61c9a0d83043e8daa43f7939a986c182154635320290fc6486a610aa26290fa58b7226d5316a30611839141a7a32a985ee832b245530bb505ba4f2a61b060d890b3182e942d46)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b047587d2c139617db053d831ec7aa130e385c4834c241c709830642837642d920ae9066982b4c13c60be3069985e2c2e660a390fa1823f43e713163845087e0242c709c10fc04f98e12a22e6385c4824c26cc71f210fc04998e2e960acb06e587d2c2d960bcb0fdd879ec147634689c31c7ff43e8528638fff87cfa60c73fa3045f8ef0a7f470d83050e8ca8c3de20b050b8285d9c2fde0b711cfe8c68c3d4209a11f2682fda63472a990bb48ea8c174a0c9b1b9e85a6a75470bf9050289dd265470d83159182034181a0c17062685b6c69fa1f4b040285d2c121e089d1e3088e6419bd2b2386c18b08c73fa2a830f508f1842e960acb0fa585b2c2db60cbb0fd582134189a26e10fde8d60c2cc6097116304b08e2d221e910b8b8aef41a7229dd13e187cc41342089d0f7349f0e68ba0d829de1c920c6a8616910f488264415e216f10b8b82a043ee21e6705fc822c42d5609ab0fa585b2c14560a1b053d85a6c13b616bb0426831344e860d83053c82e9414c637438f518308a4e870d8304b18231418460b110551834d42f79354386c18e7f47d063843058285c14195e0bf905d28326c2d361f4b0b6585d2c13563c610658827443f013843954187a8478c2174b056587d2c2d9616db065d87eac109a0c4d13708b7f46b0709f1173e83624114a0bf905028b6b27d070d830406826bc189a0bf91a7e4aa0e64322f6d1e4148a0e1c123e7c9e41cb9f417f20a05164a4920e149a0db9110187e9410ca0c650673859bc2d3e1f9f1cfe8d7f4184209a11e308347c2e961f4b0b6d832ec109a0c4d152087c341c1a171f0f9a8de847d012203985e8aef473fa092f0b97820bc6bfa1ea104d08f1842e960acb0fa585b2c2db6084d06268f0745bfb09711d364d7f664322f6d12324e7f61b0608550ffc8d3f4109a0c4d06068e3f416e216c3105e82a6c19960adb0b864d3f62db63f1d04ed4e3f61b062e7d183685e14109a0c4d070482c347cfa3c610ba582b2c3e9616cb064d832ec3cf60ba513708258c18453e7d93588f8225cfb301504268313464fa3c61170e4c9f61b06174b056587d2c2d960c9b065d87eac3cf626e104f8826341b120c231ddec7a8c17492bbd86c185a443d220991057885bc42e2e16670ffc822c42d561eab04d587d2c199616cb053d8306c13b6084d062688bb41b061ea3065187ae2617b0d39119e482f61b060b050b8282e926e7b1f4b0b6585d2c13562b1c999eceea413e1233d86c185c0c707a080d060b85dc4189a16db0f6d8276c3e960ccb0b6585d2c195609ab1e3087e0414a235109a1eca60471ca0d949c1ec2edc52ba29dd13ee85fbc17ee37dd8f508aa624fbb33dd17b687a84141d33dd980a82134189a39dd0f5082684783939dd990c8ae7253bb16910f4882bc42e2e0a8106b887dc43f4e08050f508ecc4156216ab0f55826ac1b561f4b066585b2c13960a2b0bed829ec1636169b04758ad447b523ce905d2837a43eb20b1094aec360c2ed223ed194e8de742d221e91057887b9c2e2e09a1102c87cc468bb16ab04d587d2c2d960a7b04ed85aec50c2084c9bcecb674602a084d15cecf4746bea3fc11370893925b3b0d83058285c14140e0d670bf78387c1ade2dad1afa8ecd4174a2a9d94348326a653b0d83060a8cc74160a17050bb38b6b4174a0c9b0b4d8fc763e9616cb0ba5826ac78c22b1d9504832c2663b17e71e8e48c7659da09829e8ecd474602a084c9a8ece474602a0c4c9c8ecf07445c226e1130e822945c3b3ba91034827c24c3b221d04f8881a42e4a2dac910ec5a2476493c1d86c182154184217211e3085d2c15961f4b0b658336c3f56170d04f887a8c1b12232c91f6c35c416e2306d042683134161a3ced06c18f1842e960acb0fa585b2c19761e7b137088bb6151a0c229e76cbdb4144d2ced866985b4c13c608130bc58362c41db1f431fb6c2d8c15052f6d98368ddb6109a0c4d05868a9b256db0d830ba582b2c1b961f4b0b6582f2c2db60cbb051d82134189a298116308598c3f793a6d85468b18254db22e1187089b843e960bab12504d1b617c61f8a9236c36543d2a1fad05b24c1b62db609db06ed87d2c2d9609cb0ba5826ac2e563c6111884f6b62ffe0abe96d6c5ffc3ffe2775061082cc4595a081f0fbf87c9c78c2174b056587d2c2d9616db0fd589f32595b0d830fff821546bea332d0661833fc194e3c610ba587d2c19b616db1e4a4ccb61382232d8fff8289c78c2174b046582b2c1b961f4b066585b2c17961eeb0b6d832ec1c560d6b05f587eac3cf60a3b1370880b41a1e0bf713e6480b63ffe3bcd0697820bc4f9b2df504264ef363ffe2b4d05bf8261c142e0a770b7787bbc137e0daf056f827c4113a0b090b5887ffc15c23c1905678276419520d4506748334c13c60b9304e9828cc3ce20a590bf48286416c23be895a6c360c109a0c4d0f868b934143a1fbd043e8598c15460c231f26c22741add2e4d844f8e93417de2df49d26cc9342e6e2df49926c9f04140e0a4d07268360c5bea0e0504428387c11e20d6f152085dbc3e6a0ae10b8882c4410b22c8d1c8682b642e7a16bd065687e64155a1e8f06ec85b2415d20cd304f185dcc3fe6314106e64b2361c9a1fbd043e85cf419ba0cad166a87a3c5e1b0c8506ec85b2415d20cd305698278c17c609d30fe987fa43e31390d8726837b41ad1310d920685d8c11fa0a830f458362c13c608130f71831cc152a24d906b283202481b0a4d04c18a7643ffa0c030fa185e2c109609e30ff185ecc18160a951efac25941b992df58b46827c26beb0d830fff8268415420bc7069385c9c194e1f810ba582b2c1b961f4b0b6582f2c2db60cbb0fd5879ec1476084d0626827c45302098d1b3249dd6149a0d830bff87ffc592a0e0505038359c2e6e166f0f7782fbc2fde081f070f8247c2d860bc705fb820bc195e16f5115a82874113a091d0b8e835bc1b9a080b05f1838cc5d6a0ae10bf085f042e9e0d9504ec832a41a8a0d59052d820f42d9616bb0fde4bad63f02174b0fa58336c2db6) (ReplayFast.packedGroup 6 0x2d0b15254eeee2dea0cb095ddc86ec477533bb98d482e9247772a4b051d8b4ec4fe20bcb15858e16a53772de31c6c8ceca437717ff1a5d85bfc6d7716e31370832ec2d761f4b0b6585d2c3ed63eb29a5dc98ec4e76283b121d4a2ee2ffe0a7f122585b8c2fb62799162d49cee1c9a2d3b0656837b42dd2388105b54b4ee14760bcb06e58c202727717db041d87d2c2d9616db0f3d8e4046581263b991d8e8ee3e96174b17404c8ee1c9a0b6b0b74837b44fe20cac921dce16c56a23dac941dc39341b0608f106788ab6c195a17db041d87d2c2d960c9b0b6d879ec72021e8916ad4e76e5bc60c9494edc7b641ab131db8fff85dcc2fe60d0b061a82bb41006088c956dc39341b0616ed0f76837b42dd20b6b0fb587d2c2d960a7b0bbd85a6c13b639010f4482624174a1f8d06b18dd0a5ab70989192d4d56e3efa0a8292adc39342ffe0cad15a887a7413bd3e5b8bed828ec3e960bcb05b58372c7d65325b85d287e343d4630e0962dc360c101a0c0d0fc64e16e2fb61fdb0fa58332c16d60e2b0b7482f0416213b9b8bff826d42d6a09de91cdc39341b06085505648a52c2eba0cdd1ed6836f410ba2b511984826f42fb61fdb061d828ec11221f4b06658272c17961e6104cc82b84105616ab0b358206c193616db069d87c6c11b6175b06e587e043e520ce1105e87f74168217c10ff082f841b8217e10bc28d1cc2ee20df104048382411860a23045182e942d8a1eb904a2836e410f23b2b1bd58e7ac3ebd3deb8be987a2c2d321fc506414e7ae3ffe0a87177585dd4189a30929775c96ac55d536eb8fa9838cc17520d589575c7ffc69d6093f0bef82dbc4d5534eb85268260c3e6a216b19b58a1ac14fa167d064b8375c50161ef904414cdae2d62098305fa87fd43fce08d7046a825cc58d60d7290b5c5ac41306090506828259c2d1e0a57054c85f4c3fa62c6b84f182f8c3dc61fb319d94a1ae5d560bb505ba87c342f6a2e2a9bd5c29341306095d05ae8293c2d9e1ed904ac8d244113125ab8fff8367c2e3e26110f9a87c344a552eab8fff8eaac4d573cab041f4eaae3e6a1fff12558285c795726110f8685ed4545524ab8fff8dcac3df20ad7130887c342f6a2dca9b95cf72c6a161f569d95c29341a920b49051b820dc3db220e9044c494ae149a1fa5043283194162a2ca10bea4b8ae149a1f4d066682b3454570be716e588f2c17be1f3504728ff2c557228d906408359416293fcb85268260c1ada0bfd061a87d0c68da1f7291e5c2f7c7b971f3511654b72e2d6208250612837143df217970b4c85f4c13c60c9305c98294c19a20c890f3848b2e149a1fff0fab891cc54160dcd04b287e3c199e1ed919a58278c4e97097304f98ad2e1a1a0ad499a5c5d4c14660a8b05d483564147a0a029ca5c7a2413e1294b9f4587d2c2fb62c4a9f25c91cc59e6364b8ffe8248473660a949525c5ffc3ffe177f15a887dfa58973dad065f8ad42489717ff043f8ad4414fd304b8b468213240970e4d06c185ffc3eba1fc3041185bfc136a17bd055d826ec19960bcb0f3587cac11223f930f944fa2e2ffe1fff0415824ac193616db065d8e22c2dfe177f0b71826d44dc1388b8bff87ffc5c160971198587dfc6e172b511385c28ec17962b0b86e58bec26617250b1085822445a1709b51ed64d42e4d6625f29285ca42c3d120ba49485ce40459921e7a9085c21543d320ce09705cfdcc7b59360b84d18308a4c170a830bb18902a54171ff305058278c142617b306098ceca481709831538883b250171e8b06c58278c10261ee306398ceca4fe708cb05658332c2d960e1b1630859e419720d0892f9c2934506233a919d98259440213ef39c8083634171a167b06658236c1ae932f39ed98e6cc79e71ffd146c4b3ce13060c81123985f8c51e71ffd0ff1883ce10961f429fb9c360c3ffe169d15a887f6c10760a3b066585b2c179608bb0fd5879ec1b963901105e8c9cc13e2080d0606836fc136a1f8c9939c7ffc50e6089104da87cfa68e70c511ac8491ce557228d919d94a1ce14121f8105d28aecc1b061e63174085f8415792bb38f8885ef267670c8116f18a44a7b670c95058a8b78c12ca28649cd9c9d4c130529b38fb087e6263670cbb1d5985aea7d6726810b744bace3ed62b709b59c25c4162126b38fb28b7c275671f4b1d994aace1306169306c98278c14261ff30bc582e2c6aa528b384098264a61670bc11059c7e04162208cb0665838aa4e670ccb06b54ecce2d961f6b1919837a2466709830ff98302c13c61fe304a985f4c3f260dd30425828a47a021f4305b087b744da53233872685d2c2fb61f810b34832b248670b85049482e941936169b0fa585b2c2e961f6b1b3182fa257a71ff306058282c13c61fe3050985f4c2f660dd3060985c5419ca0c8106b089b4e2d320a990f6c87fa265a70dd904e482ba279a70d2116084b34e2d620b211869879c41aa22e629869c5e2412620d310ba882e44190127538bd9831cc13c608130ff985e2c1b1635539f2987d0a4aa70dd90574833a413921ec91a524f94e149a1763064182a0c180621509529c393410aa095b06ad85f6c3f2a0b350bf2832b250a7371306404c14e10961fe30bf14fe4e3ec22f9397d8827c26f2716cb0f3d8308a77270a5105584ae4e149a0c8506ec85b245c262f0d185287b4c1ac20d5505098ca4c14e60dcd04728fa0275270c0306e64aa4e514a0c809949c7fcc141609e3050985ecc18263e81067283202612708f5056b4824e158a0c229f89c5d8c11fa0a829b89c29343dc60c1304f18284c2f660a0b1689c2a54192a096504728373252270d65054a4c44e2dc20d589089c27647a513e1385fe87d0a5c270dd90b6482ba24c270dc90fc882ba411d20a2505e2826a41a6216930f498278c17c60d330b99828e42e7137e38472832524fc709d90b54833a257c71f4b19f1c5d2c42c523e38f9a893627bc70b410fc04b78e1442092106404978e1b0629c514f1c22f4184531e393888393243c71f9d06028998c3f7a087d0fc082f041bd2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178904e3834c4198a0b910bc887fc42fe20bf10f638f1ec12ca0a29136982b1c170a0ba5064d85a6c3e9616cb0ba585f6c3ed63f189877cf6bc2f660c7305398278c10260a130f7187fcc1b161ed30b4685bd43da23bbb0b55826ac3e9616cb053d85a6c13b6178d19d78271c198a37af0b6c8bcc417b217d91e6985b1c158e0ae90f648fca26f5f0d8318eb82e941a06374299d7ce6cc7ca63cf29ed7c39344a5e28b1066385a343da23bbb0b55836ac3e9609cb0ba582d6c3eb617db0f9d823ac56a20de905f489cbc195a166d0fc08a59c10d208211f6349cbe1c9a0c1d040e88aa2665f168d0b7a87b4419623df10426494be2d620a4d0bb4893645db20c810f7185f8c18262ab904f187f8c14260dfd0be987a2c3f260dd305058ee3c3ce209c7066285b44777616ab18eb87d2c17b217d904b58286c16b61f5b0563879e43d0a0b611369827241b9a096d04b4820842d1a22a89e67c26d41872330f1dd48283c7e9e1f569867c2ba42f920dcc9fa7c5ac47af60b211b898f03c2f661fb30639829cc13c60be304098284c19260b9306a9835cc13261ed30f388b34c2f120931069882b44172217910ff882fc415820ad50674823a412ca378f86ec838a24f1f0b8505d24ee3e7ca631b695c7c359412420a9491c7c5ac4149a09831d8787b8c1bc617e3155c8278c17c61fe304a985f4c1c96168b0fc98374c10960a030f3887d0c129a1e8505b0824342ec61f23136989c3e11fa0a289d87cb78c71b20c809987c360c10aa33091c4c822443d12098905d28d3dc3e9617db19f885dac3ed60ccb0b6582b6c13b631a89e07c936467652c0f86e285be419f21f790f7c8a2c461ee0a231fdb8360c10aa09b518148315c172e0cc516148cc2471320c23044882e94131a34f7177bc7d2c2fb633f10bb587dac199616cb056d8276c479134f784158bbc442160b9d17dd4c3de13060d831fdb826d460520c5705cb8215c198a2c2919848224417c21e611c4c82e943f0a0b85061185e5c1b461f430bc58312c13c608130be982f4c4da60ac9183487d2c5de20b9d13fd4fede138e0cc70ba385b44777616ab06d587d2c1396174b0bed823ac7e3139b7866e87a245d6d31b784c185f8c51e62ab8975bc3934660e32370b6c8bcc417b217d90b7c88d5c2d8e0ac7120b8a7641bfa2cd704e38d8dc2e8e3bbb0b5587d2c1436179b05ad87d6c3cf2168d1154830742f820814909bcdc4c152a0d651c834d8de164238971b898f41c7e51323785268260c64ae0cc70b7c8905c46ae29d906fe8b35c138e31d71ddd8815c2e8e16dd06ec82c84712e37130bd98f41c13c626071c734c75e2d5609ab0fa585b2c145617eb050d829ec2ef6169b186b82e9259af09830ffe890343e8630531e694c35e1b061e79053c838e43f0a0bc106118ffec117a091091abc293413060add049185d8c15061e8b06c58278c10261ee30ff9831cc79a637e306e64c95e4bce0a19128b8815c3ef21ef904e385d1c2da23bba902bc260c482e3bbb0ba38a65c1246176305418362c5016081306728288418e60c9494cbc2934130617ff1c4b85ecc3f660c7304f182f8c1026178b0b858362c3e86351704ee4e25e412e0ce5051083252412f0a4d04c18a02c676617e31b8987f8c1242084b187387d0c6a2f1ead1fb64945e2d560dab0fa58272c2fb608eb15a882fa41bd20d2919194a85e77ce32f306728b3cc48e60d651b254905e3da217470fe88271c77ce32f315738339412ca3e4a9df3c260c17060add1cd98a1947b660ce519d94979e158e1edd0b6e8911c634e25a71d338a59c79ce35a71573c29343fa2356704e34f39e46ce39a69673c5ecc13c61ff31c73c5e2c7c260dcc9873c293413060c811505891cc2fc60dcd0ff182ff441e5236785268eeec2e8e356799798239419ca200694b3c5aac13561f4b0b6585f6c2d762b5105de4e99e3d7a0e1119d387e0244cf0d830fd4837a416d61f6b0fa585b2c2fd60a1b053d85a6c18f20c2305d287e141c7133a78ba587d2c16d608d906f44d69e3da2174692d3c7de4734f09c707088bc62634f382705ce8ad443d7a17db0fed820ec14761f4b066585b2c179616ab0b3582dac19361f7b0f3d8372c174a2927067c87de43df21ec704e385d1c2da217311d4082ae42dd129278fc082d042fa2168d06c182f042dd21f290fc282ae41846173106b185d1c1bfa24729c13cab1c3e960a2b05ad87d6c3e760a8904c4824442f820bc106f487dac2d9616bb1f6382ef2738f0e4d06c18318c17da0abc9f63c3934758e0abd05f688aa2758f280706c14ab1e1c9a08ab0b5582dac1a360c9b065d82fa41bd20ba505de87fb46a8e09c7112387de43f822e470ba385cc415720a509aa3c360c75020c69059487e041c8a344704654b91e149a09c7112382d0454163a9312394891e3f020b6913998232a688f08c312284911e4d0e3b870fa585d2c2fb62b51043e85aec4f0f16cb17594ee1e1b060855066d85b6c197617bd043e8ad442d3a1fdb0665822ec157a08c304c688f224d0f098907088b21c56a2087d1e43ca1a419752c8786c185f6c10761f4b0b658326c2db60cbb0f3d82e943f1a17bd0f518a78a660f09b5061c8841a7a0f08010f648cecc6fd20ae89c83cfca449b20c809883cd8a41975210786c1821544c521f4b1d3d4981e3fe60a0b04f18284c2f660c1306408936419ca39db05cb4a01e18c622a89803c2bf4150520079505837327ff70d8306118d0841ac527fb9a7d8efee55f62bfb95a8898ec59f523fb84c182a0c3d16098b04f182f8c2f16094b0f9187d0a7df71763170c4bbee3ffe0dbf04da8a2ea75f73cfb157dc7ffc2efe09b51b5d4f3ee56a22cfb969d8e16a69f708f10678825c46ef6270b1525483ee1b0608550b5187f726ef709b50b718360c10aa317b05618bc527af71f6514188d42c192a0803155c8b78a62f70d83042a8ad442fb61f4b0f448e9ee13120c9b066d85b6c67753c7b92e882b5419ca2a9304b94e1ee149a0dcd051487fcc13c6095297ddcaeec7cb6) (ReplayFast.packedGroup 6 0x371320d094684b5c20d97069b838dc17a208c505d2831e419361f4b050d5af86d5c27de1061385b1c3e6a37132d705f78683c20bdeaef0c2c2412e27940a6f0c28ac1c561f4b0665824ac2db617ab1c605a786d6421e7138f0c5e2463e151e1861885bd46a8541e18bff87ffc3e6a371320d096b843f2e0bcf056794584139d5ae1a690884dad5c317ff0fff82164a9c25761070b8225c3d2e0de720d0945842d4d54e18fff8349c184e41a10ba394684138e08c505e882e942d3616cb0fe5826ac777609c10bd055d862ffe17e104089a984553a20bd05d283364118a71a10f9a90684b342466130b099584a34217aeb2b0c360c3ffe79a106618288ca2c2240d06d7545862dea3bc2b0b0c360c3ffe1ebb1b848272c101a0c0d06df8376c3f1946619434834eaf4c31fdf0bb7827c2d4c3726121309c682e4c31f3520d09718484c308c530d082e92b8c30d832cd08f1842e960acb0f6587d2c2d9609cb0b358206c19360d3b065d879ec3fd620bd05d283364158a75a1066182b0c1446093936d085ef419ba0ddd3c908bc342e5216b93c505b6862ffe240d0bd75d6861b0617ff3cd082ffc600179a193709a682b34351a1062b5a6861c9a085512085c6862d5e51a1a4908954ac3432be3064d506863e6a37133f008f03c7a0e0b890639832041026095104c9824c2d5430a4d17098838c19a616d3118e82d8c13c60813067e87fcc1b160dcd05fe8320af1430c2f0be787cd4481948a185d28326c15361f4b066582eac16f609f105868268aee430b930fc98278c3fc60cd306058ecfad6430b8905a8824c2e643169304c98278c10261ee30ff985b4c767d4d219c83829cc3d920a130f6982ba2f2430e4d06c1821547b21492184c18334c2da609e3040987fcc2f160d8b1f299d8863e861ffd15ac598862ffe39010b71879ec3e4e09d70b6582b2c78c16221865087e02844378213a005f08617c61e92ae10c7d2c2f956c218bca8335298433fbf05265d08614763ce8aa10cd98c59022b50a210c7fcc1b9978218b5887cd46e267e01145899304537617b30fd9831cc13c60be3040982e4c13a60d530fe98264c3ce234bf0bc487be4db8163c18ba587d2c197626e113315b7062d620d310bc882e443fe20bf10bf892702b3830df90bfc85f3a938317ff2e608283c78f60965051489b4c144e36630ba582b2c3e9616cb064d879ec72025f4122a087cbc2f5e094f066289e3ab983098324608a65c2ec609230541593061b16280b04098200418e63b0ea460c2934130616dd0f6e8e25c59ce28d8afa0c360c10aa36630ba582b2c1b961f4b0b6582f2c19360cdb0b6d832ec3cf60a3b13708ad443f7a087d22a095506795265419fb287e328a830df90f575e5061b0617ff042a9b9042dfe0ac30b9385b8c136a0c39178a5b90698020d79055287a948502173539409ba0498827e012d40837e4b88209b529808271ab88317ff298085eba988317ff2c2096a04100a09d704da85d1ab08309830bff98e04136a09d705fc87fe42f5e1f2f18868348479a60e2118db8820417061763047e88d5c2d0a090d11fd58e061306174705fc87fe4138e1ec718868348479a61ee318db8a19413c60b830bb1823f446ae168504b28ee9447f56e818bff99a043e4e08b5061359a062ffe09b5065a838fab50317ff0663826d43e1d72818bff831fc136a0e26a140d7804167e4700ae40c5ffc164237131e0785ecc18e60a7304f18204c142617130bb987fcc3e1609930f698ecfc59be0de10bea820d411ca093ca380d9404aa020a0f06fc87abc17be53018f9a9d4043dc6286518db9b40613c61f7d1f7d5d40678fe0982aa80df80417bd6501a48085da49c021f56ac80cc0e47d8e1fbca480d4404100a1f56a880d3804172d61018f9a8f5ea820334bf0f385f8063e6a23beaf00c3044144d6e0199b482e4a9c031ff91d515d8061b262ab3050982d8c3ffa0b8b06415a8061aca0d610fc887f241c62420186a08f6e43d255c018b6d980041bb54c0198bf9d00677fe0a26aa00c204c2da56401852687b8c3fe62ca506405a00679a60c8106b282252a0031fe50fc0580063e9609cb0bed829ec3d76209893ffccd643cf53bff860882f7a57ff1e8905d28e7fc43fe1f4b0b6d8f3fc3f1939ff842a87e145dee24fe90ffc5f6c67e22b510bb587dac199616cb058d85aec7b513cff86c18326c777a30e0927fc326c2db60ba50fc687e1461c13f7f842a87e042e961f4b04158326c4f1e0ce091bfc334c2da609e3040987b8c1726099316694c5fe2daa1f3519df8f6b25cff0a7b0f3d87d2c2d960b6b05658e7c244ff239b17dd4f1fe48fe0b831cd98a6ea48ff32f306728cecc5416280b19d74fefe18262ab905098200c41513bbf85ed82f2c133533bf8b718f8fa477f16b1059082be46e263c0f0bd987ecc18e60a7304f182f8c10260a1305c98354c1ae609930f69892fc3ce134bf8bbc8c34a497f17890498834c4172217910ff882fc419020ac1169f4ecfe149a211313f182764619e0c80969fc293419d208e906ec838a412ca09ad056a4f8fe2d620983152f82fd42fea1ff505d88389c136a0c391dd48235c3df23b5f0bd987ecc18e60a7304f182f8c10260a130f7182e4c2ee61ff306b98264c3da62de3106f8cc241c1e2cdf0640835942eaa0a41062082ba479bf0a2506984b37e19ca17d5046087d0419d20a2504984837e11220ae10f3085f545e8217549dafcae3c761e1ee306f18dc4c13c60be30590825cc3ee60e0f19848224415c21e610bea828542ea92a5f8b5882934736e2c0f1e678c3bc2e8e3d7b1fa78a2c4198e3a1f15c78ec3c3dc60de30bf18304c6e262ab904f182f8c3fc60a13051085a4c12a617d30f4582a4c3f260dd30505879c4771e178904e382b44198a0a3106c885e443fe217f105f887b1c78f6096506e6828a461ce0bfd136985d8c47f60ac70bbe824a4170a09b905d28306c19960a9a9d0fc5ac42f661fb306398278c17c608130f7182e4c13a61ff306a987f4c13260d8b16f1879c4675e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x993064c85f14190a53c8bf94d90a49a521ff304058302c13c60be30ff187c4c2d260cd30f4582a4c10960ce9170998924a8520bb90568534a6149a0dcd2b1482934c79208ed0601833a48aa20cd3056985b4c13c60be304098324c112609933a14558a63d16098b06c582e2c13c60be304098284c192608930b698364c19d22e1304d49d0a615a254298428838c2c8530a4d1418917241b9a0ae5040182254192a0a5531e48262c1b160b8b05f18204c142608930fe985b4c1b260c99170985f14a7930851069858f26c4920c830bc585d8c13c64588a6e4c5b74139232d31874822628b931ff306058278c3fc617d30f458212c4ca209850f6e83262bd936e89057d5bb26149a4ab123d892124cb12080106b2834841ac21ec9044a82ba419a60ad30b698278c17c6081305c9828cc136616730bc58352c12260d7306f98242c1916099306c583504ce927a49352485bd411ad67498b588293413060b910fc89d52417ea1ff50421833542dba0dcd057e87db4110575498b5882934130617953e24879c413ca0b89067682db43eda09310b84822243e120d59185287f14130a08630fa15e926149a4d893524c5e54f892724984f2949263eda624984c18ea6419057c498b588293413061fff0572837342dba0bad066a87fc4d0930d230686521263fe60c0b22d88278c3fc60e21066985f4c11161e8b06e98b84c65a60ce9108987b043fd20895064a829541caa0c990fe282614600d4d898bff821dc3d3e7e30b2c4c2cfcb511458985268334c11161e8b17098cb4c19d20dcd047682bf411055e8986189ba262dea3062a744d30844ca216dd04c287df42ec61f22ad44d822418420b211e6987b8c13c61e8b22849c1c43eae5889204482e9c18ee0d773f988231ab1130ae704cf8217cd6621fc6a844ce8ec2db56089b78490b42811317ff05138c18c157d6f09aa388334c15a616d304f182f8c10261ee305c9828cc11660c8b04c98320416827c0922848327cea1317b7047785cfcf2114509997487d5af21316b11f31879c41be217890498834c42d821791044a825942fce08552804827c417561f4b066d85b6c191a1f8d0b868288c15fa231cbe04c5ac4bde20c313e288f98c3ce20df10bc4824c41a620e510bc89e7c4c0115009a1109e502c0130e4d0646821342db609db05ed87d2c2d960bcb0ba582eac3eb61fcb04cd85cfcabe25df10b32879942ce95df18bf38ba0413e208613ca0557c6105e20bd04fc832baf3e30ba7045b831dc118e0c8d042685b6c3e960bab373857bc62d620e4d0bff9c1c4191a084d0b6d87b6c13b60ddb0fa58332c2d9609cb0ba582eac14361f5b060d82cec1276087b0f5d939c4b8e217490fa483324174e0c7706bb85ddc105a0e2d04638365cdce20df10f389b5c418ba51a122a8821f41a6e09373c90883ec17f216b8b6b8c28148ae20d3705e88380c2cf145718f5482d1411a21fb906fe87a0cf24217bd041e832f462260e36b738c304413e14e718726859943cca1fc706ab829d42cea6fb10508837f41ca21ea90fa7835143f715c71a43887e02d8e317ff053f8c18c124d547185268cb4c19d20dcd06d49e54419014871b11882d1ae0e317ff045b879bc103e0bc718318395adf630e4d0b3287994155e0bd10b3a51ec6149a17b305398278c14261ee30ff987b4c79a64850bed8c33a41582093126d8c2e24ab6175b184288c38aab6317890f38596c63d0a0c98a2d8c7fcc141609e305098334c18263cd3064087b2415d17eb1852682c84152a0c9504b29900413c60cd30674833b43d822006a558d714418420b211e6987b8c182609e3050987a2c141644b10b7a87d5a89634f31309882e9c116e0877063b835dc118e0d973f98d4cc417f23b8f069b53cc615ce1e6f0f4f8267c10be1fc706ab9acc6a6620bf91dc782abaa663332f2a9887d2c175609f118688928441a20c4caa98c21541056092b0b5585b6c11223e0906705c4c6581222190658584c62ffe4e313f18c31fc1c4e3bc3046b538c6144e17ff3118968c414fe3bc3066b568c62ffe7231040f970c2e4633bc3072b970c2c46317ff044b8ef0c2d4d5c318bff960c413ae3b8f0bd782f4417f220691604560c677861f56b418c5ffc3ffe0c4f05639ca44129d40318b58829342ffe1fff272890b441b1e0c3704038313c158e094f05a785e3c14920c390b7187cd46e267f910bd9831cc14e609e304098284c172617530bb987fcc13261ed31d9f9ca4459a67e0105c4824c41a620951044485c2419020e41047485ea419da62d18bb6830d285a317ff0fff83764b8a20c8706f3836dc3e3e0d3f0fef85dbc107e0a3f0613838fc14920c390b7190944114a0b251dff94944f8a20d8322a8830bc2f0a1f853d3082eac10d61f4b05e5834ec19760d7b3cd08308c2cc63618a2a8d824413057951852687b8c18262ab904f18284c19a60a0b1969833a411da0dcca728c7ffcf4a20dd92e289ba04107d7a518bff87ffc189e0ac704da8253aa4a3175728d09478284a316612fc85f14646fe2552ae28c29343e6a37133fc885ecc14e609e3050987fcc3da648519969833a415d20dcd0f6488782ff2323e31f6c57e462d6209830bff87ffca5220d8f061b8313c158e094f05a785e3c3e6a371339489f804781e64c12e6087ac417121fb30639829cc17c608130509835cc1be609930f69824c41a6209510640835941c820c41057482b541c4a0d0d069182a0ae52351610bcb54a461bb245113688962443e6a371320d09fc44b5c20d97358887fe4126d589184c19c684a34209f906179824641c60b8335505fc463e6a371320d096b84c7026b112d889668413f20856ad88c2fe4e6216b11978685b74572573118bff87ffca3420daf0bd7821bca2c16d118f8f90684a3420d5705fc82aba8a231fff3c089af8415ce1e6f0f8f8267c173e1fc70f9a8dc4c834251a12d708355c155e1f4f0b7a82f44102208c505d28326c2d36099b0fa585b2c17960bab04d582f6c13e22e0904585e0461c9a1f490664836dc3e6a) (ReplayFast.packedGroup 6 0x52e90bb189c3c3e454a4585268cecc192a1f6d155c509162d6209830f9a9ce14120a0d05070e9221467660c810fd9831cc1c820be3040987f4c13267f859e6f83262bf0b16b10bd9831cc13c608130f7182e4c13260c810f388390461c573858b5883874910a73b919d9832042f660c7307208278c10260b9304c996212b30b0b9121009c782930b0a4d0fff9ea141b9a0b1d32608cecc4c161fb30fbe82f8c1ae60df315a55ea163ffe1ff315e98278c130a274aa942c5ac4149a0e410614837343fe60c0b04f187f8c2d261f9338f0962161a620b890f3852216149a0c131b898284c1c3a0b1d105457c16113a6f0586ec912e29e0b17690b4e87ef4107a66f90fa5831ac2cd60b6b06f487ba418420ac90f9495814aa0a450505a0882caaa0b0887068f9f0128a0b6905057082a1cbc096905852687e9410ca0c650b8f87cd47d421714af02d18143df216d7390285d1aac0b1f470f90882ca8c0b4a050f3089fcc6cc60a26a502cdeac9af17205abbc8d98c3cc227f2a102c37543ea97c0585ab82e3c104e16b70b6f825bc2dce175f04678d98c3df21ed913f987984cbf21ee13efc88e041726179304298278c17c608130b4985f4c1c660bd31369835642f8a0ac104985f7e67cc60b8904a885a4c191209e30529597e6f8f209e111c082e4c2f26085304f182f8c102616930be982a4c17a626d3056885f14126166f98ba5828ac2fd60a1b0b3c838e43f020b4106888d98c661239f1044885dac15c21e6104048332c183609b905648ecac6f5666792bbc8221c171e096f0b738237c5b967c78abbcc2a1c9af2082506e290de4caf216990fe982f8c6dd60ccea1bcc260c1c860943064b8b72a9af355793e3c8353aaaf37c7932bcc29342d1e084f05478a8ac163a0dcd04058302c17c61fe30fa9838cc1ba60ba90bf482d62ccf30a4d0fd28219418ca0d1f0b8f828d43e6a177312d087d52f8f316bf0b5882934a0f20c71053885b9c18ce1ed91b758a8ac163a0be31c58541e63ebe0a4d3ddc82c741b9a080b05f187d4c1c660ba914ed8333af77373b911e582dbc3e6a216ab9dcc5f7c3e6a336ab1dcc3234167a2a52bedcc39341bda1fed0fde536e61b06084d062682a3470c145b987268360c17560aeb06f585fac143617db053d827c410320ad9063c832b4117a0e39061185e142dfa0ddd245052ae611220af5146054ae62d621fff0f3882e241a6209410faa85d543dba0d0cb25cc2bd463c544b9860a9e2e62d620a4d3e0c85b549a721f0104408324415220c7105388245c192e0e310b498264c1b2609e304098284c3fe616d305c5833a465a60dcd047698f229a7316b105269eb643f4a086506328273418de0a9f0bcf8397c1c0217010ba683334112a17b30fd9821cc18e60a7304f182f8c3fc60813050982e4c2ea609d3051987c2c2f1608930fe9835cc19161eb304c98362c3da60ce905748b84ce7b20919068c838643fd20cd5062c9ef643ce217892eb45ef6613060b8906928388c69b173d98b5885ffcd3b2449905b082c643ce20b8930ec824c41c7a170906a887c248db169d984c187b743e860afd1fb6587662d62098305c487d1412620d2506a885c24174646d984ac85ea2f5b316b1052699464d6b2094905a482cdc3f6e0b01056682ba419a60ad30b6987b4c13c60be304098284c172609b30fe98264c14e67b590f389ac8413ca0c95044a829541caa0898bdacc2d843d0a1718b5acc5ac4149a09833c4c9a564a2b20d610f6482ba415a60be30fe9822642e320e5d04829bb22d2b309830ba182efcdd9151598b588260cc0b2090504f7836c43f6247b13f589d164112a0965052a83954f93264a904f1833a43dc60b930ff9832041b522b40ba2cd116419d232d3284c5116619a60ad304f182f8cc8021fd30b6e8c682c0b30a4d04c19bb241cba0d4d0fc19ce64a1320ce906698278c3dc60b932b0c83202e7337c9904f187b8c17260c813b4c87a4c13260d9305f18204c14261fd3064585b4c18e60b8b170983254112a0e55064c82bf43f8a0a82bb4cc5ac47cc61e7105b087a142f120c99049887f4c15820be30569833a2f9331f130b4985f4c2f660c95044a83954893352e9064c5e2662d620a4d04c18341416ba6ec8a84cc5ac4149a0983067687b048b620c8106e6895043dc60de30bf18397416ba09e305f187f8c2d2617d306d987e4c13ca6b210f3882d84cb61651985268260c3d9a0a7d0b3e8229ca4327e1904f187a2c11057e198f71832048432211305088373aac3316b10b6087b0419d216d304098264c7cc663e8a90cc7b2415d242199ee885b4af8330a4d04c19b7a42d9a1ecd053e859f41c860943064b824fc3e6a7fe9176c8f41c514a17b2bff4c5ac4fbd20c950bd9831cc14e609e304098284c3dc60b9304c987b4cfb620c80b1f4c79c42f120930bef4c3394bbd3280b04415b7a6149a7da93c74973a419a60ad30b6987b4c13c60be304098284c3dc608930fe98264c14e67ce90f9a9fe44152a2ed904a482d24a5d21f1906aa85c62a5d317c5064287a14a7917ce984db901a2b9d30a4d067482ba45c2632d306a487b248ad178e98b58829343f4a08650632831bc153e171f044a87cd42f661fb306398278c17c6081305c985dcc1ae6099336b4879c416c217890baa975a63fe20d30b6b4c5ac4171209310b84822242fa9456985268260c80d21f352e288981c1cba095d06ae82d741a861f833c3487b0419021ee30bf18278c3fc61f130b4985f4c2f6609f30fc982a54e8d20b613ad88bd02e8d31fff37d4832643d0a0d0cbc34c32542f6609e30f7185dcc190208c10fea501a616de0c3f0bef90b42df530a4d04c1833b43d820c8122d887b8c1b9a09e3072e83574187e09730f9a82352fb5316b1052687c0411020c9105488245c13ce0e310f9a85a4c132609e3040987fcc2da60c7306748cb4c192a0ced06e655aa62d6217ff37648318414c21671047d87bec160e0c47060082404136217b12f6482c849b927f28b254c2b4c2da60be304098224c3fa6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb670f9b829bc2dde0def0ff78287c1b8e0b6f04da85b8c910a0c810fe487f3c2ff248b52a108ebec6612089104b887a2417c23f7ea2fad03d41aca1fc92c7a9fbd4571e0e1d397a8389ca5097ef58b588260c3f660c7305f18204c1ae6099338f097e1417ea1ff50baa5cbd62ffe1fff050e83874a50a1e87040b821dc3d3e09bf063f9ca042dc648b4ac7ac5fe4b3820e2f06178a85c1c3a5284a07ac293419027eb510085bdd62ffe1fff0b9a87cd4190e0d3f041f8379c147e0b6f0bef8309c1b6e1f1f071f85b8cb2ea0df90bfc85abc185e4fb50fe483202b2eb48b505ce9508477fe2bfaa8bac5ffc3ffe55153dda85cd43e6a0a550643834fc107e0de7051f824fc2fbe0c2706db87c7c1c7e16e3223a922d4143a0b9d2a108effc47362bfaa23ac37e42ff216af061793ed419025985350087e441aa20d41319a8d6029f6b0a4d06098c6dc14260e1d10545eed6149a0983279a832043dc60c1304f18284c16661e8b05059aad4a36a17f93f5a8373414fa1e7d35d2822bc3f8a1f38a8dac2934bd6a0dcd3f5ac3874e9695eb58bff87ffc128e1697047b8357c1bfe08ff0b719cad2d56b08a724428309ae56b0a4d0bff9d2d4143a0e1d06e6837fc136a48b4ba5ad12d4910a17df1873512d6149a0983053e859f4bbd148b5843e832ec2d761f4b0b6585d2c3ed6366315b853cd61aca5985219a55cd647363bfab39ac32ec2d767b358fa585b2c2e9617db0fb58d98c67e1633597f48384a866b16b105268260c826a57d505fa87fd42eaa097306b98278c17c61ff30fd9837341c3a2b8ea09ac2934130617ff0fff831f414fa167d0f3e8251c2d2e08f706af827fc1bfe08ff0453977a42dc609b5050e821f4197616bb0fa585b2c2e9617db0fb58d98c67e217f90457832143f221f3906a087ccc10260d12abeac2934130643d504f187fcc2f160dcd0fa18387417fa2472a1eac5ac4149a09830fff8384c2d2617b304b9827cc1a822b8f0b8a836443f220a1d070e85d941a1a0dcd0baa8202c18160be30ff187d4c1c660b4b0fc9879cc10961e710bca87d0c16120b8904ea837543daa0da30fa282d8c10c6093106fe87ff41ca259c105d48a76c2ffe5c5527ca8fbcca6aa6b5504da8225c2eee0a5f312a5ad56168e08c70fe39f552a6ab17ff067d826d4148d7d55b12a826d4178e09270b938329c2d8e09c70fd4823143cf22267050d8386c12361f4b066585b2c2f96082b063582dac193608cb0bd587f6c2cf6089b05d09cc5413e162558bff82ffc103e6594ae2ac7ffc1b0e0e170b3b82e7c1a4e0acf06d787ea4118a1e79050d8386c3e960ccb05b58232c6cc60de8a7cac5ffcc72a1f251c8085b8c2cf609cf0bd78332c3f520e1b0f3c58e562ffe5e9505ff8291c112e1777040f8297ccb2b0a7f0b7f87c9c139e17af0fd4823143cf22267070d8a2446cc55e95843e832ec157616bb0f5d87d2c199616cb04e585d2c17560a1b0b8d85f6c14f60c2b053587dac3d360ddb2af88b16c2fce0c9f378a9c2542cc25714b84ac39341b060b7d05e7821bc118a0a78b78ac39342e921f490f7455c5613e21f81398a82ebc3d9e1e690462879e2e62b0d83042a8308c161a0a45068482e9411c236631134554562d620a4d04c185ffc3ffe090506828381c16ce1f37053785bbc1bde1fef060f8287c1b8e0b6f04da85b8c3e6a4885064083594bfca0a1d070e821f41b9a0cbb0b5d87fcc3e9616cb04f185d2c2fb61f6b07098d98c1a8233f10fc885fe43f9d5fe5854a8a02c3f660be3048987f4c19160d410b8c87e441c4a3006b9f2c5ac4149a09833b5294794120a0d0504f78307c16de0a990f9a85f4c42d609e3058e83874884151e585268260cc74a44e506ae82d741a860c3f0f9a953942fa61fd30419830cc13c60be304098284c3dc60b930f4982fcc16e652b906405539615320bc5044c513962d620a4d04c19fe941aca6e653bb282fd43fea167f39dc83354163a76c4bbb2d6d942d7e4764b3b2c7ffc4e954765852688e44aac95b658fff87fcc181609e30ff185f4c12e609f306e989b4cc8ca098515a555596b2ca09e30bd999194152959658f71859ccc8ca33b324c287ecc2f2a0be306b987d52dccb0a4d046683874e772586504f18274c2f166465393252996130a0d0cb932c260c948a280b0fd99892417c60bfd0fe987d0ca8cb09851369591963e6a0bdea232c5b2c15963662ac32c29342f661e8b044a87db47bd60e2506415fe9619021ee30bf18278c3fc61f130b4985f4c1ba652e913695ae96149a0983053e859f43e0563a585268260c3d0a51a50b4c82a643db20b5d0ff48274c1ba609e30ff185a4c2fc64ea4a8d2c5f4c3fa609e305f187b8c3d264ea5b8f083202ed4b16b105268260ce44a0db105d885e24ea4a78a506ae83534187e46250f9a8278c3dc60c8106b29c7848b8a1f54bc52c5afc2d620a4d2942832043dc60de30bf18304c13c60be30ff18284c2d261e8b0725918942d16084b0505834c4163a0dad0ff88aae4771e3f6d27448280aea4b0a4d0fa682334129a0e1d23128278c3dc6178b064083594e3c2099306c98204c14260c7305c594924112946258b498254ce3c20d310bc8828a2e44b58c50b588260c804a09050682827bc183e0b6f0f9a9221419020e410614895043fe609e30b4985f4cff09402585268260c3ffe79c506ae8350c3f060c3f0f9a94f1413c6097304f98343411a953c58b5887b8c17260c810f38835941c820b890faa834c48b8b7c2106b95e7162d620a4d04c199b1417ea1ff50b3f85f7ce7721f35058e82354ed8b0dcd100c825cacd8b16bf0b5882934a50a0c810f7185f8c182609e30ff18284c3e2616930fc98282c3ce20dcd05c4820a4a79158c5852687d34119a094d212282dbc2fbe5f85070e92914ca8a0c8106b283904112a1f6d26a28278c1726178b1ac09892417120b8b06988284c1b254d458b4987a2c61320d30b2a2c293413061ee30bf18aae413c61fe305fe87db43e26169304a98392c109608950fa18359418aa) (ReplayFast.packedGroup 6 0xc9b066d85b6c1c561e7b051d8f3a44bc65b3d05bf8261c142e09bf069782b3cde1a1ef9058e823d4d2da080b391690bb4189e0be304008254415821f410f6c88ccc1c66174506ac56cf61b0608550588825c4aa81533d8f7c9b232c67b0a2306dc93c12fa7b09c10fc087e84b842174aba9ec7a2413120ba51ddf82132f27b0d79249e8383cd079493d8b5885fe4b3820b2f07178299c180e08f5378690bb43fe60c0b05058354413c61fe3050985a4c3f260c132080508f62d62521d3bee900f41af2683d0bfc96704165e0a67060390672d07b16b10bd382c3c17f6519d0f7b500f6f9ba51ed0bd382c3cafba1ef6bbeec2864aab957dd857b9b7b4112267ed0fb082b843f7a3c19041e85bdc2d621ef9070e823d4de1a1ff304058302c141609e305f187f8c142616930fa9838cc3f260dd30609955b42fd22de304989cb74190271e10f38835443e1246ecb96ec2d0415823f7f04a282d62f9bb16b10fff883c46612721d20f68e2641122555d0f308313c10ce0a4f0ffd87be411ea6f0d0ff98302c141609e30ff18284c2d261f9306098b78c9e1a3e630f38837c487d9435d87268360c2eba170f0b9785fe49169555d8b589997418c20a6105fd82e1c18020c070bfc922d419ba0b1d070e9bc3470f61ff31b0882a62ccbb1fff282e98a742f4e0a17053385fe46612721d04488279c3df208f53786879843e6a6c8d0ff9834541c2a09e31828825cca959505d85268260c1cba095d06ae82d741a9a0b0f059785fe46612721d0448830fc3df208f50f3082b843e6a559d379683854f5da29a10fea5567610020ce50fea85dcc13c609530be99dfb41531519d84fc827dc833b6f0d047a87fcc18160a0b04f187f8c142616930fc98304caada2de304988d2fcead9629d8b589bfb43df20b1d070e9bc3411ea1ff306058282c13c61fe3050985a4c12a617d30fc98374c18265b1d3d8e89b4c16c20d610f388f98c19017b1da942828a2b63b0cdd043e832ec3e96174b17408f78cbc997d1d86098284c14166f0ca68ec39341b0617b521f6825c41be20a0907048c2cc41660ba50fc6837a41b821e630f86821d416d60c230fa58288c1bba08a30bed88da4cdf1721d93f8959b2a43b16b104c182fd43fea0bbf0bdf8383c1c5e17f9245a8cc24de1a0cdd044887fcc3cc209e304b983354122a08d4aff6cea6413056fedb7868ff845bc577ed852685ab4145167ed865d88984620e3410adf6c39341b06092b0f9587d2c179669eca1f6c27c45852098915ff5b7b61c9a0d83049587cac66121f4b05e582bdcd3db17db053d826ec58b151ed85fd87fec83db48b519848e4247132089106cc87d8472960ba4a376c2ea416b17aed86a987f4c1532084105145cbb62cc627e0a976c23ccb9da0cf2a176c7fcc18165ced84f187f8c2d261f932ab6824c2c9db0af537b68e4ec4a2a7f6d0b6d8276c3e9616cb0ba58b192fedb084d125083132dedb31630ba58adb43e96168d0b6d82132f6db1ea1190c56db66cc60acb06e585b2c1796636d8f3d9d08286db16b12ab6834c4126217913ab6c35443ce1556da6d885ac2cadb0c05339a98f046cc621e2b4b6c360c486617dd0f318308ac2db1ee305c9961b419015e6d8b5882e242f12646cbb36c2484f4d9566db39a87ef43e7a3d68bd36c7e44d8da1e9306c982f8c1426173305c5822e43f8a1f02b636c5ac41a6271e105c4991b6124a1e7137009ae92b0db16b11f31834c42f221e70a836c5ffc18fe0e3f1dc78aae4f95a48c13ad69eeb412ca4205058a5eeb661ce0a292a325aeb61c9a0d83069682cb42eba1fc3041185f34bbc25735245a5d6b62d620a4d24608f5ec835a1eb10f4288e3c4da63f6d06d6828a2835b16b104c1821443ce20b89051882224955a0a15047299d9417060a02a556c2934162a0c3504b2835b41b997cad84c18fc4c3e8630e7067e8fdb2a95b6735245a87ef419ba083d057082b54186a0e0d0f8687e342db63d0904ed5bcb6149a09830bff87ffcd91a722d04ae835741a860b430fc382bfc3dfe0b7f0593830fc149e16e304da830e43e6a692d3ec697c14161d692d8b5882d841ac20c810f718378c2fc609e305f187f8c2d261f730fc9879c417120931044485c241069722d8b5882934130617ff0fff9a33418fa0e4304a18251c2d2e08f7070f8357c12fe09ff05a6823342f060dff047f8229c127e0d4f0b71826d418721f35225a82874113a0a0f3b8682d841ac20c810f718378c2fc60c1304f182f8c3fc60a130b4985f4c3d161f9306e98282cd74a1e7104e287f141c4a09250584824c41ca20d510b8487ebc1bf251b5339a833743f7a083d1b7587fa41b9e1f190fd485cf4118a0ac90f748e9a48b7168cd8bff87ffc8c9a17350f9a8321c1a7e083f05b785f7c2f1e0c27071f830e42dc65e4d29a69f634de0a0a0ea9a6c293412aa0e5506b0832043dc60de30bf18aae413c60be30ff185ecc3d160e4b06d98212c112a4e890fb682792bc9b089d37868283cee1a0a0b06b08f0828c9b16b1282682274de1a28b1050787fcc18160a0b27868278c3fc60a132b4685a4c3f260c130640825841ac20c410b4796212a09b17ff0fff8a82cbb1a0e070b7787fbc143e0dc70b4782dbc136a16e3061c9221419020d613ec69bc141bed7d8d8bb493c32bb1b16b12d4685da451624f0d2b469ba342f660c7304f18204c3dc60b9304c983204e3c20c412c425ba36149a0a9525228f7d2ad1b17df0427922141ac20c80ad46c5ac413060a0f201885fd43fea08710621972042fbd6c8d8b588293419220a91048b8325c13ce0e310f9a85a4c132609e3040987fcc18e62d133786cce4414994f0d8fc79dc36149a098339f28397419ba1edd0b6e945d415920a4d04c185ffc3ffe680d0b3e879f4128e1697047b8357c1bfe08ff0453824fc2dc609b50f9a912d4143a087d245a832ec2d760df90bfc87d2c2d961faf045785d2c3ed61fc91b318320413d21ee306f1822a413c60be30f45832ccd74a09c50bdc5a0362ffe1fff37ba917d41c0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7be3040f5194eb3825c12bd29c5f9c2ffe42a3055f5294e12620e310bc4955b4172609e30f899b70c19fa0850ba29cf6b43ffe50531c8085b8c3cf60d87070b859dc60e150538fff85edcc32617670f7792f8cd726082f21c99d80483260caf06fc82fdad72709f90bfc832bc17ee77e33e4950e4e13064c130492955b4efc60b93062982fdc13c60a1306fc87a2c14960caf1f899b24ac3274c9314315064e2d26099306c98278c10260a130ff985e2c18e60b8b2ff68225415060c8304b282d4c3da652e2be49c5d44ec020930b649ce18c19054c9385268260cd6266a130492955b4efc60b930fc98314c13c61fe3050985ecc3d160c0b052582254c4920a8304b28373418066e12b589c2934130616930f498264c1b26760104f182f8c10260a130ff985e2c1aa616d3063982e2cbfda0895312482a0c12ca52e306e69b84e17fa1f43047e9e84cb38217e721515e84e3f4e5c1325f15a84e126217510bf392f8c982642138517827e43d5d5c1384fb827e43ded4c1385268260cc2da586d29de8278c18a617b30f458284c112a3f130525825943e86624905fe83732efc7556d12f29c38acfc70c8d2e0082132f7c716bf25f156f8e8ac621f1064052f8e1b0642a3058282214120e0aef05b8823c4178e20bd064d82a6c3d361f4b06658272c2e960bab0bed827ac3d766ae305fb82274f5c62cd535019e9848dc7524334e15eb8ede0a1e8ead71df38ccec56ae39b318e26295c7673524715cb8ea01209f0a971c29341306768306e65f38e149a16e50fa88cdc485da52ed04b2837341b6a0803195887ed291c75fbd31515c38e149a0a252ab682e4c13c60cd30bd9833a4112a0da91efa59d8e149a7a6306408359466e20ae53cb18278c17261ff30bc583734bfda456306c98284c17164662a2b1da7842d6179638b58829342d261e8b38f09ac843ce21f93062987f8c14260c0b052583734bfda46639aad89942f4c71ee326109b4047ed14a639669834c41c82646304f29a00414e60a130f698ecfc2f5208e8b231c2934bf4668010639829cc10260a1306c587b4cc49208ed047457e8e149a1f6d06769892411d2540106c551e8e149a1693066985ecc3d1608952f518ecfccb461793062982f8c14260db305259c922cb470a4d2ab68b34c1a620e410474833b413ca17a905d98284c11a55ea385268378c55720be30fb6836cc13c946a386409b90c12ca4d82b551c282c8a060a1306b288882c5475b6d390e50a8e2f6a16612e51c2cfce8866223050e9448cd19a0a1924515e28e149a0d1d0f8e83732914716b1044e83874de1a1ff304058302c141642ed04f182f8c3fc60a130b4985acc3d16168b0fc98212c1826556d2ff6832041a621f9138f0879c41aa2522304c18361417060b23050187c0aa24716b1044e9bc343fe60c0b217694ef413c61fe304a885a4c3f261e712ab6834c42fe25223bade8289ac44759c3040085ac4149a0bdf0f9a8dc4cc9825cc106728a6ec2f660c7304f18204c17261ff30bc58264caada624906988f98c12621e71056087d0417e21ff11e3d825941b9a0bfd06b68c76afb8716db3d9a8276adb8716930bd987a2c112a0a830b6082494126159c385ef9a70e13061fff0f9a8dc4cc9825cc114dd832042f661fb306398359413c60be3040982e4c2f160d7306f98264caada5fed06989c78415060c41342482b52a9872a0b0bd9831cc14e61eb105c48278c10260a132fc282e4c2ea6177304c987b4c11d22cd304988ecfc2f5208890b8482394c5a173438b58829343e6a371332608f03ca6027e01150585ecc14e61eb104f18284cbf0a17530bc587b4c11d262491d9f823b42f516e438526832043dc60de326c18278c17c6094d0bd9836cce48709e5044a5490e3e6a37130f9a8f03cfc020c7314598f98ae8870a4d0b6a83234f4060a1d328185da4ccfa6a8304b2835949b060c81051382844199e211306698278c3fe60dcd05088333ce64209d91f9489f8cee420ad33a8482f8c19154d8385268260c3dc617e306098aae413c61fe305098254c19a61e8b04258282cbfda0dcd05419da0e17fa08ed0fa1833a411d208fd1bc75aa0ee5064e0322815ca0e2d624b030513942243f1a0e0d36818286414220ccf399082764c7fa71fd066e9dc8419023b3f0bde955b4e3c20cd3041e824c43ce209e30f8485c2413a60a330bf4825629607080121818289c14220ccea181c27649a0671fd3b905b40ede0a1f8ea681c2764ac323f29044a5940eb4060a0ea281c29343fe6080b06058278c17c61fe30bd987a2c1b66084b3924822529c071ff321768278c2d8217b3044a5e80ee4065a03a03e8289ad4070e4d31dc832b2e407667d043e87ef4a8fa0cdd041e832f43e7a74fd22018283ac80717db207e5100ede0a0a8f04ec9cc84b5fa6ffd38fe98ff4ee42556d327e834c2dffb1ff304058282c13c60be305098334c2f660db3060989f8c13ca6800b1fedc7f4767e772106408334c15a6556d06b28278c17c60d310b39835cc18826c20b8fec29343dc617e304f187f8c19a61e8b042589f8c15d25fed06e6836b415055afd908982aa419a609e305c98274c1466556d0bf4824c43e820e58ba7edb1f4113a7f7cb27ec5ac41c1a1ff10fc6879c42db60b090fa58984481fb0a7b1e745fdf63ffe0af70b7b87b641c3a6f0d0ff98202c18160a0b21768278c17c61fe3050985a4c2fa6097304f9838cc1ba61e73060985e5482fa0c8138f083584a50a767d253289b4a82fb53bd056087d04eb7a1ec506ac5d9f61aca0d61066a599f610aa0cbb0f5d87d2c1396174b05d58256c1ab60a7b06ed87e5498f96c7d844e8331a98fb0a2728008d102a8fb0e4d06c1821f43f7a17dd05ee87cf4167a0c2313ff832b280fb673537de97ef64fe22b50b7ded22d43f7a0d83390e83234b8021f3d1b3187e3415960aa31bc954ef63fe60c0b04f187f8c2d261f932ab6961b2eb7b1fff21ae908f41842793d3e9e87c846cc648b5339a85d2c11960acb06e587ef43e960ccb0b6582f2c107a) (ReplayFast.packedGroup 6 0x7b6aa3b5d0f4c3ff57b6b8b5f955ac144d6b6baef08f82413e1736b8b6d8276c1bb61f4b0b658272c2fb60a5b0f5d911caaad70a490b3085f9c94d5796b85268260c2d260d9304f18284c3fe6178b05c597fb47e2662490541959ae3e860bfd1ae8519aea7562bbcbd35c360c189a3fa10426529aec9da63ab0bba971ac15f208f52455571ae2d62646b063882a9c2df23062b235de1ac2df265aabc35c5ac4c25646cb1cfe85be4654630631541836c43f62168f0fe78308478c22e130ba58334c3e9609e30b6d82e4c57c153ab847c8c18ac757098328d5966ac2df265ab2ad582d0cdd1155aba0559ccaacb570a570b6b8235c9f9559ab8b58831c4154e16f93744546ae2d620a4d061882be491560b213ae59b2ac19220a91048b8279c1c621f350b498264c13c608130ff9831ccf1462d12b655d12acfa7a5d8b052783764a39544abb9959a2acb1577d3d2ec55a2aed566168ea455c25bc2dce08df0b6f93f2a81570a57309585a3c1bb246cb05b791cacc9da096ea395c5bd4654639fd2e28830845505732b8b588260c9f960bf50bfa87fd41762087104218310cbc5608d71831827d42eea08df044e9f8acc2575d8b34158f182fc5767cb0427578aeec5608f532768237aec5717ff381582864bb16682b18b18237ceb9617df0f9a97204f1461f1d0ff98278c1626097305858277416aa08d506b285d82d057174b2f199ef2ae057084f06ec993b411be089d34ac57f2e109a168d35e953f2ebd1247cabbe5c2274d06267cb86ec9bb228f9743cb0fab5ef2e15960dcb0b6582f2c3cf60a3b3b6558f2eb0e60d82a1e5d572cc9da7d3caee5c360c10aa09713d655d72e996670b2aae5d762c8d9664ed34e582c843ebd69cbb8e5823d43ebd71cbaf6587d7aa3970c15044e823d4cd957ecb92f182c42bd97089d20185bb2e3ffe528b056f5db2e10fa40730fde59b2e16426de8a365d32cc5d017acb84c499502b5970d830fff9012c160a17050f8282214140e0d670b9b859bc3dde0bef070f82dc41b860bf723259392c3f7a083d05709bd2c3f020af537f95bd2e149a0b410be087f842fc20dc105e0976cc2e9e1f4b04ec8286c3e760abd1ce3825b412f20caf05bc832a41a8a0d590519838cc13c60be306698378c10160c8106e685f24a1661f68a725c32ecff161f4b0ba58e3928c970e4d042a821f419760abb0b5d826ec3e960ccb0b6582f2c2e960c2b04f582e6c14b61f2b0fc0822442f820ce104ca85e643cda0b64a025d93b450c57f8b8726821541576738b0b5d5de2e1c9a0d833c908228c18da173b0f7e85b2c1775738b866585b2c17360a5b3cd982652bb175bed044899fb43ec2087d0fde9662c17c25c0aacc5c21543f02174b046582b2c1b964cb30fa58332c2d960bcb0415824ac1c561e7b051d8224480e625e31b5983382a5170e4d06c187ffc2ed2085d2d8582cb42eba1f5d0b8b85f342efe17271370829241b420cbb0b5d90d743e9616cb069c85d2c17561f6b1025827a417827c0aad85c7ffcf416420b0bb3822dc3dde0b7105e3829241b420855057a9bfcc3f020be506ca8316c14b60e5b066585b2c17960c2b059585aec19d60891043e833841782099904f45e82e3ffe0c7706df8249c14920da12fd98b16a84175bf314315f02e790e1fbcae05c215413e20bab0fd5821ac3e9616cb05e5820ac12560cbb041d835ec1122087d0fde901cc19c16ff38ba58372c3e960bcb042d832ec14764472adf9c3934b3e617490fa482e9c118e0a4906d0827a416d61f6b0fa585b2c17560b2b04ed92ae2b3e777730540835c43ee20b470524836841c9a0d83042a82bd45b3267e3062682134151a27e1055187a8c10fa0cbb055d85aec13761f4b066585b2c17960a2b0615827ac17361f6b052d87cac172a089105b28338416221e6d04f485d642f317773a6b987e24109216a504f882eac3f561f4b0b6582dac19760acb041d821f4b36673b2a6b9c360c10aa4e732cd985d2c15961f4b0b658336c2db60cbb0f3d821f415ea4db91fb2831329ce75fb325395d9cee766087cab39c293413061ff30bc5837343efa1f42a539c2bd4189a084d054685a34d7a62c610fa585b2c10b60cbb041d911ce10fa31e30fde561ce189a084d05519cbb2e0e709252ab69b804150540738726891641b055fb38b6d8276c1bb61f4b0b658272c2fb60a5b0f5d821f4c9721fbcb9d9c39341bd20be93edc859b419595db38726821541b36085b065d8265410fa79b3853682d92b36716a10fc05a6ce104e42a337199bc341bf217f90ff98302c138e1ec704f187f8c2d261f9321b65eace191a0af504265aacebe0a0df6a559c5adc2fae5f05041b58ace2fee0d1f04c783764113a78b8a659c5d2c15960dcb0fa585b2c17960cbb31b65a2cefe666f0d2d715c2ce2fce2e80a859c2934123a171d06e65fcce3fe60c0b050592ccc13c61fe3050985e242d261f93060996f8a966716b1060590bb43fc60b511ff45f4cef7c65e6d044187a2c171609e3050987b8c17260d933f19822bc2ff209f904478b34c3f5d7e33bb36985b2bc671f4b065d5b8ce2f6a5ca338198283cb4660b4104009f74ab4676aa32351835948f4609e30f7182e4c2ea609b30bc5955b494c609933b008204c842616d306398984ce485703384c185fe41bf20a2f0f579d80486da0b9306298278c14261e8b05258fc4cec416bd385d5829ec9b7209f0a9e9c2c2412e25008a1e9c3764ad517dd3aae98305c18ee099f19cc8b16aaba71ebf07268327c9da60b2d0bff87afc9da617170b7f8f21c4dc17ed3b7828393abda71f4b0ba58d98a9da716b105268260ce8a60ce50f7285b043d820cc121768373412ca4a530b498264c1b26760104f18204c14260b93054585e2c2da60b8b2ff69892415060a03067e836b43f4617a304749f7e43ce20df1232985edc2ffe1fff2ca987dfc1b0e0e170f778349c107e0d0f25718e4043cf616cb05658ba02b2a717ff27298e4042dc60d7b05238225c103e0bcb04359cb8a9ca77a533b29c5ffc2ece))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8314319ad1c916a175d066e9691cce6a7dc33df187ef418422de3041e8cc24713263cb20f68224415c24a4721f687c34131216633a23837c414126fdb0fa59662c174a171b053d85f84128a4d1d0b625ad1e3f56446510785cd1e19764cbb0f5d58d1e9a8e4347845f82f7c3d5e778705175351e1b060c8d2d238283419e209c3162d8bbec2db60ddb0fa58272c15561f5b0bdd87aec3f7a0935059e87f841606083105ba5691ebf7a46cab523c242417494a47b62387d2c2e966f870fc6822441c122f92b623c5b6c808e1f8cba23c24ac16d60c9b0448837a413120bc104f8882cc14121f5905d25011e79fe30e10f448fe02df0f278704ed53e1e2f3a255abbc3c23d4a6026f0d0ff98302c141609e30ff18284c2d261f9306098b78c86d95d878bdb9c86c810e0c8f05fd8223c161e17a706fb85f5c2fee78870fab95a1c830f64ed14c0828ec72760bcb06e58c58aad0f080f047a85a34109a16db06ed87d2c1396179b05ad87d6c3e761ebb19f182a24bbc20be1040882874b201788786188c18ab10f0e4d06c193c1c12fa0d7d310d5821e191e4087ac5d9feec3ead5f078f7c9b41cd1654f078bff85c0cb40e0d470fa38231c1b8e17c70fe382c9c3e4e08a7047d9181c9a0e304ab683dbfb4c2014d078b6d8276c1bb61f4b0b658272c2e9617db0fb587aec56a2087d39d983084c44259b30ba38209c3df208f521515181e198e58bb393d5681e2d1a084d0b6d87b6c13b60ddb0fa58332c2d9609cb0ba582eac2f360b5b0fad85f6c3e760c2b0fb5824ec2e561ebb3e7d96bec8bf60c31293d962ec3df21fd705fd8223c161e17a706fb85f5c2fee721b3e9d8303c101e08f53df1830845bc67d1d18bf517ee1c9a17ff3d7d85ddc2d02082d07168365cf8f609a1062e87ef43da26e71181c88aa4102239c6bd7dcd3f43ead5afb8726859943cca1ff72c5d8355c3da21674be7dc393484f654fb0b32879949a7554fb872685ffcfaf60e490ba487d243df609a70f9b82adc10ee09770bbb823dc1b2e6f150b74821743df20a1d061087adc11ea68b3299d9a70cdce20db6bebdc39342ffe721b1b319f70c11220dff062387c5c16ee1fef062f82bfc1c7e09d73a9e8842c2dd20be906f682874195a179d04ef823d462fd5a7b8bff87c3ca4f6727bafdd87d5aa4f717ff2c5d87c3a84f71ea13e3dc2a24e2615c7bbc3d85aac13561f4b0b65829ec13b64db8bc3dcf82415620ddb04048272c2e560890b03dc34d419b20abcbfddc7afcbf7716610bff936ec3d4a39010b71829ec1af60897040f829fc3e4e1f4b05e5998846c12086b19048ccf29b7717ff30dd95aec1c0a1767040f82f1c2dea39fd1831823e4105d61bb860b833bc124e2c5b0b7a9b1c41af234fcab5dd1aec144d66bba79d9df2a8d7717ff0b7a9caec16ce466b044b5caeec1b63c611ed690aee73fa16f91541572ee1256172b265dc7d2c13960ddb2fe5592ee18920a490ba35e2ee45060c4cac5dc30c415f25f3b143182924144d60bb8fff833ec14920d86af9dc5984150e773aa79dd1dac110d773ba19d8a18aae770a7b0f3d87d2c2d96085b0565820ec62c6343ca99dc2d0410024ed2a19dc5cfcda757d3b98b18a604e6d56d3b864f9a4ea9a770a890b3a5d4ee2d2a085b052d87d2c2d9609db2fe55a4ee11de17b7261d5c4ee5b320c4d042688b843f7a63cb043e5b8ee3dd609eb0fa58332c3db65fcaa31dc360ca47616bd045e85e64188a0c22a91dc360c2f7a0ad90bee8824ab877087d3d3587ef2987717e7051385ffc87b63b9b39409ba04136a0b2106ff87c5c16ee1fef062f82bfca7b56fdb8b588378c2fc60be30ff18394c3f26556d0f3882d141aa20c88a9edc227411ea46e2a1edc5ffce9b639010b71829ec3cf60dff0f8b82ddc3fde0c5f063f82bfc3e9616cb06cd8216c15967adb0bba82bd42ffe09df059082274c5b57adb8bff90b6c13be0b21044e823d4c5b746e337f550b6e62c60e4d042a87e042f82246cba6dd8d6cfeb554db85268260c7e26566abc6dd236c3f0158db849585b6c718148db84ed85b2c14b63890b06dc5d2c90360acabfadcf6b418721f5f0f5f99d6aeeb71f913cb5834c2ceb70cbf27f58a60414760bcb06e58c58ca6b70af51c9d58d6e182a0b2136ad830e47b596d5b85db829347b5a779b0fd2821943ece0c6f054f85e7c3f3e0e5f04af838042e02174d0666967ac143a08f5044a85ecc3f660c7305398278c17c60813050982e4c2ea6178b06a98264c1b161ed32ab6834c4126262b3050c97fb4c4920a8327cd823a415d20bb904ec85ea29f370b3907145de6e149a098326cd831f414fa167d0f3e8290c1c860943064b827fc9fd60a1d047a9f4ca9b3708bf0b589226c19220a910638829c41a2e0a970500834049fd60a1d314d87dd41c62169306c98278c1426178b05c58b14483265fed0572959cc1505629b8526823d4a67a0e310b6a85a4c1b26419304f18284c1366178b05c59c9229137089d0fb782cfc923617750f5f839341b0653d32e8d85d7411ba26e1065d82aec3e960ccb05d5827ac13e27ed304228a6caba3716b105269486cdc66080106b287cd4fc020a951b899530a9237741b04009786c3d7e08f539a19b8cabc3726e1065d87aec3e9609cb0ba58376c3f020c4d04268270445c1721b8f468fd52a437581b37195886e2d1a084d0b6d87d2c3eb60a890f3a5d06e11ea581b065f9b8cc41aa0d3eac0dc7cd4a4862852a40dc7d2c2d9616db0fd5879ec109a4db916fa5bfae5d020e3ea7f5d67acced616fb04fd87a9c1b4e1f470524993b42d6e16f92ef585dd411ea55eaaef5dd7ac683245eb04cb5d7aecbd655ebbc358265acbd70c3122f5c2c84b1564ab2acf5c29343f4a086506328341c2e0e1f670673831bc153e17c70524993b41a3e16f9044e9cbacaed608f521755cbae2eea42eb0b7a8255a85d716b105909d72c112a171f0bd987ecc18e61f3504f182f8c10260b930bb9835cc1326556d36b4834c43ce20bf10ff885d52aed7306304ab59dae150e) (ReplayFast.packedGroup 6 0x5df70fa585f6c3e760a7b32079341cc01d640f8b5d85b2c13561f6b06f487e043f8232e906585803e1b060855043e87ef4c80673b306ee8978c157a176b0fb58598c3cc60ccb0b6587e3415b6169b352385c32bbef0e4d05b5832ec17d2166d043e597de2e960acb06e587d2c2d960bcb0b6d832ec3cf60a3b15a897bde2dea5c3ab77bd03dc2e8d4ef786bc82014dd4e1746b37bc39341b0617ff2cbb87cb412fa0d7d05e185f0c1c8e0a970f4b87ddc143e095f0f3f87bfc3f9a0bff3fbb9c3dc15ea0ddeb87bc305481ee16f505eb503de18625b56bfbbdf6dc17ae7777060a96d5aeeef0ddf06d0821744a2a58db0fa585d2cf1b60c4d21bb9886c13e14377842a8382411220d2b05958332c2d960b9b052d82d9417295977b2db8f6b2d2ef1fff067f8261c142e0e17053b859dc2dde1eef06cf826fc1b7e0d273db699edc15ad5a778fff87a9472024567053d879ec3e9616cb05b582b2c10764477070b859dcec2d44778bff85b8c188e1f17044b82ddc2eee1fef040f8317c18fe0a7f0f939edb413ae67b78f7c9525a8f6f1775215b916dc7b5a16e3064f85984144e1ebf32db5f6de100a1ea1213d8d3f440d278bb04f8596def3ae7416a2dbc5ffc3ffe1f7f067f8261c1b0e0a17070b829dc2cee16ef0f778367c173e09bf06df8349cf6da0ad7315b8e404ae766457056f58ade11ea52e6a15bdfcdc50c658b70b71992dc3e0e70b70fe3592de810e0cc70bfd942dab16f17ff05ff8297cb4f570b7864f942de810e0c8f3ceb9375afe6f0e4d0bff87ffc2f0217490fa4823241bf60ba7045b831dc2cee1777067b85a04105a08c70feb85b8cf3ae58bb0f5b8365c13424e37366b971ec13e20bab0fa585b6caa62084d30eb838d45e694e3786bc85c94114a0a050ffc9761cdc765cbb39a3822449bc2713b042a94f5c1622603704f882eac2f56086b0fa58332c1796082b05f5835ec8c760ce0b01bc360c1c12376d0b6d87b6c3e960ccb06f5829ec1b760b7b056c827f42d7a08bd1b0554f5ef5660de50f6d8fb4419960b9b18485375e810e090f05fb8203c3f4e4186bcebc30543ede49d6b4ebd021c1bed49d7844f82f9c2f6e74d6b0ebdb35c85ae09f105d585eac10d61f4b066582f2c3dd616db065d838ac17d60d7b2e1d918ec162142d78fb082114dc760b98b66bc2c2412e25886ba6bc2a1cd6ae4087058785f5c1c1e090f05fb87e9cfead50d79cfe9e21c19f21ef6bfabded5c9eae0d792f4453d5eceae16f52e3d8b872ceaf3c610b7a9836af6af1f572dabc7be4dd4d6b578bb482edc92ae17753aab85bc4daae08f50b535b55e577a0d3914ee5d55e11ea1f57040287a846fba7dc3162d8b4a292af5e57392b85d9c15de37dd322b8395abcaf0df5060b87efc58b67dc30b81835e4100a17f906fc9ca9c19ad7257859f97e5ccada7b6d382b97ef4a8ae4457322b8375aa8af16d7322bc7be4a1cd4457aacb835e42ff20df921a387d5ae0af405706bc9239c3ead4057b39a9238ceb2d5f978b4887a44162e1f7136cb85a9c100a1ea11d9885cc42d560dab0fa58272c2fb608eb15a89d9cadb2f0c310f7c9fd9aeb2f17b52a0b5565e143a2b5105ce9508447362d3b2ef08e16ae32f0e4d0bff87ffcb52e0d2d042385bfc2efe17270b71826d4a51664e70f6f56a5e2ffe1fff0b309525c17020e17044b82d1c2dc609b529459339c3dcd5497872685ffc3ffe47170532859943cde099f05cf8297c3f8e09b5052485b8cae2e74e7058f55c5e15ea085d3a9d51c5e2ffe1fff368b859dc2eee08c704da829242dc6528b287387adada2f1fff328b8305499ce1f3eb28bc7ffcc42e1ea51c80829ec3cf61f4b0b6582dac10b60acb041d9585c2dc67617bb338349aac2f17ff0fff87dfc3e4e09df1dcd8368415ea4f871e7c5885ea5ce3dad260b8209c156a528aa60bcee6ce82f528b0faf5505e1c9a0d83245a9ad1cc1ce7dc3339a833743f7a4ae738f3907b47132089121f69291ce88e778b04c4828241be21f0d0546821d418ea1f4b124c9662c2e361f3b053d8251419b20bc1303d8308c2d8a096d05e698cf2e3cf36630f9085d2c11960acb06e587d2c199616cb05e58336c1c561e7b051d9772cfd954ae7b1e59836c6cc552e78bff87ffc3efe0d27056f87ad4dd954ce79ed69d39e91ce0a26aa73d62ec198d64e78bff87ffc2dfe177f0b939239e149209b52873c22fcfecd60e7849597b4c66117f678bff87ffcbd4e0ca50f528269472020a7b0f3d825ec3e9616cb04e5824ac16d61eeb0565820ec2dd6456724b382e7c2dc60a5ea2b3c5ffc3ffe0bff0b71833fa92cf1fff333385b8c1b0e0e170b3b8349cecce58bb06875d99e6cc62a4b15b85999e2ffe0dff05238225c2eee081f053f85bfc3e4e527b0bb48d98c5d0208f50448838fc3cc230810f9a97c1c1832606737638287456e16067872685ffc5bc60921051087b8c1bc617e306099a89c13c60be30ff18284c2f5e1f130b498254c2fa617b304b987a2c3ee6168b0fc98374c10960a0b173f9bc3444fe506d043685eb42f32094eaf53cf6b4dd4f76a72c5d8283aed4f1769041c85c0c11ea5c270bfc837e4193e72a7847785afc2cc21fff22538305c18ee0dbf043f835fcc68e0926a253dc49c1aee0cf7069b824dcef0e6a2716f19a2cca64e6f0d0ff98302ca77a42ed04f187f8c19020d510b4987e4ce3c236a0a993de5aca676436d06409aa8c17260c533bad87e4413c60a133839935143d160a4b2a6d5c49e3d7e1fff231382d1c1a4e17270f638271cef0e6a2716f19a6ca8c4f28630bf3832fcc68d6a278f718304c13c60a130f458282cde1a3b8eae13c360c3ffe7fc70f7882c142e0a09070bb3822dc3cde1eef0bf78247ceca60c21124c5ff1e144e0c9f22e382874173a16870bdb96f1c1afe2efaade3c5f9c3d7e1fff36e3827fc2efe26e135d697b4c19756dc7aa108ad4495c6239b1b858b3ea8b8f16610fff9fb1c182e0c7706df821fc1afe7dc3162d5fb1e3d7e17e727635bb1ea67669c2a763c5edc1c9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x67ed0b7c87b7c113a66baab67dedb4a5161ed7207b87b7ab59f60cf06d2982ec50c617ff052483124c9760d470fa38371c2f8e1fc7071387c9c194e08fb2a7394a2c104e1ef93a735833e8f6e5f8f14319813cd09e444f0b719353cd69e08b70f379021c17ed6b4fb1a79f53c15ce654f0fe358d3e174e654f04635f53e810e46070fd39953a9a9f0c7704cf9021c121d654fb0a785edc193e79d720439a75ca1ae09f538275853e989e1f572c5d87fdcf3ae704f32768a60414760bcb06e58c58cc09e684f222787d5c2dc658bb0ffb9e75ca89e704ea627c7f5cb1760d96aa27d6b2ca6b62980a227c26041b0240870bfd5a13e2ffe17772c5b5c13e3d6e408704075813e1c9a172d0f969821abf1f0e4d0bff87ffce11e17a5045682c1c3e0e08e70573832dc14de1e6f0f4f8267c173e0a5f05af87a04145a1fc70b719623cf11e1ea129479523c2dea332f2e3d94cc413e2092905c282eac2f561f4b066582dac19360d6b0b7482e943eb20b68a947cccbc891e09f105d587d2c115616ab0b7a8ee4aa91f16f505e89c4c2891f16f52e3d5e23ecf6e0d56ac47c35e4100a719706ab5c23e2cc217ff2d3b9a5dccdee0d4705a387d1c118e0dc705e385f1c1c4e0927059387c9c114e0ca7047d94a2c104e4ef7377b997dcc4427e0f050e8ad442fb6083b268387d2c2d9616ab0fd585bd4d6d57e0fa9078c6cc10fa4a0f0fa582dac2db673b3041d85b2c3cf65ef6a507c29ec9a0e5ef6a907c3934179a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fc3041185e1c108e0d170b8b879dc1bde1f9f0bdf85bfc13fe177f0b9385b8c149226e1065d826ec3e960bcb0ba587cacad9e170f2c5d87b5c78c242bb044885dd413ea) (ReplayFast.packedGroup 0 0x14318289c2ffe0abf061c826d41c9a0d830bff87ffcb59e092d069682cb414ba))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩, ⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 42 (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 58] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 44] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 29 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩, ⟨(m.bitC 34 0 4 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 3 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩, ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩, ⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 65, 77, 84, 121, 131, 132, 143, 155, 193, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h65, h77, h84, h121, h131, h132, h143, h155, h193, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b8 b32 b38 b42 b60 b65 b66 b71 b77 b96 b106 b107

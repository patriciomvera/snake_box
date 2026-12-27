import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 97316511015049))) (.fork (leaf 97316510998665) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832446984199)))))) (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119307817394327) (.fork (leaf 119307280507017) (leaf 119307817394325)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 42336231399437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896928613806145684) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487))) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122610110881943) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (leaf 53332690051153) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129856716849) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295481)))))) (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 141303956283625) (.fork (leaf 136905641238745) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4211007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4309317) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023))) (.fork (leaf 4342095) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4276581) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4505989))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4506085) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38119047188)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5145195) (.fork (leaf 5210681) (leaf 5210739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5292669)) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5554845))) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 5636775))))) (.fork (.fork (.fork (leaf 5653161) (.fork (leaf 5718705) (leaf 46981849669))) (.fork (leaf 5735091) (.fork (leaf 47653020231) (leaf 5817021)))) (.fork (.fork (leaf 47787254343) (.fork (leaf 5898951) (leaf 48458424905))) (.fork (leaf 5915337) (.fork (leaf 5980881) (leaf 5997267)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 6144741))) (.fork (leaf 6161127) (.fork (leaf 6226671) (leaf 51143107153)))) (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6308601))) (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 53156618839))) (.fork (leaf 6488847) (.fork (leaf 53290852951) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 54633194075) (.fork (leaf 6669093) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x273172b91414049e2d9c214441c660744076901da80f420f4f07ab14df5153e5ccc077b228783ad56ce1b99285100eb55b3847ad22f2cb6708511076901e841e9e0f561eea172d176b23b562d9c214441c660744076901e841e9e0f567bfb5b38428883b480f420f4f07ab3122ad9c214441c660744076901da80f420f4f07ab01278a6fa8a9f2e44a2bdca24edc9c077b25f38e3e423fd18eed1d92d9c224680a220e33071b01d101d160ed203b501e840f440f4f07ab03d5c12240c86b8e508ff463bb4764b670891a0288838cc1c6c0744074583b480ed407a103d103d3c1eac0f570489032180e62dc652e3803bd9a4ca862e9fe95b384288838cc0e880ed203b501e841e9e0f560e3e22f2e9bd56ce115e40af302bd01e991e94db89077b3716d10e61d6a0802d1d92d9c238d81d16076a03d103d5cb8148bbf2e1fa28480a0c0a0f07ad21d691e5e878e483aa2518165c23b9446981be14cfa0d6f023f235b8de0d6ce10a220e3303a203b480f420f4f07ab01d69128c5c3345975c0b8200b4764b67085110719838d80e880e8b076901da80f4207a207a783d581eae5c1307ad241d548b8267d11dca1be14d32047e46b783c291adc3dcf0797b4de011ce19250f1d5b384288838cc0e880ed203d083d3c1eacf9a27cd03d6ab670dba04535814d813a40f0a43ad36fa516ced1d92d9c238d81d16076a03d103d5c14240506050783d691e5e878e4597136304cfa063a4639a313c0c30047e5c5702e1911ce9aeeb6708511071981d101da407a107a783d58b7be8b2eb77951d92d9c238d81d16076a03d103d5c9950b0ea46e5237391acc06b603590374c1bd40dff0383023fd18ee8b5b2d9c224680a220e3303a203b480f420f4f07ab0122819140b0f05ad16ee81eb48bcb7cd10401463bb6ce10a220e33071b01d101d160ed203b501e840f440f4f07ab032280c748c734307030e8a668533020620f73c0824d3780469878ead9c214441c660744076901e841e9e0f5603ad22518b7283e6a1eb551d92d9c238d81d16076a03d103d5c165c245c297fa941265454764b6708e36074583b480ed407a103d103d581eae098a04e9810e8a5c2db6245df81d69128c0b2e1006a94f4214e8f0a469724b3ca3b25b38471b03a2c0ed407a207ab9111cb6888d66035901bd844c824fb9fd351d92d9c214441c660e3603a203a2c1da4076a03d081e881e9e0f5607ab81d69128c0b2e222383d69b6888d66035901bd8216a22640d2b093ec656c0f0a5dacbe6c847fa31dd17fe0b5b2d9c2145014540c86064501b841c360cb614df5b33477183bac09cc049ea9d10401447fb6a2d103c081f043b821f810fe0440024601c400e28071a071d01c901c9e0728040b8122009cc5b0c070f224f815ee5127442796c4c1c7cd2136d54ae89c08588262153e071267d8218b80a205aac28158716822b16c05109e5b0744398712871f22bd8093c24fd2909a21c838b56ad01ca6849e2a1ea2a7c18ee8b5b28ec81c49128c5ad567ce22bc815e6057a045ba1c890e4086be46bf235fd1acc06b406b58374c0dec0dd2037a01b98216a5add02b522b59b5b48c9b05958b4b85b3b476415549a5616ced1d90559a2b59152cf902a3b25abb038b2274c143c25f6435f235f91afe900f46b301ad01ad60dd3037b037480da8099e67ce22d9da3b20af20579815e80e44daa00e410bcb050916ad9157c3e689f39072042bd3122831716aa0093c0712428816aa5165c5aab44c5500ca8ec9407038b550c2a1c42bc815e6057a057b01c890e408e3e6d4c8712ad4e02e19152c05dc15dd0b67454302e7856b42d9da3b209460597022dd0d7c8d7f523d235981ad60a96037b01b984cc02e1ab4fe871c03a403b580f400f6703da03dbc09cc5088457b9554873342d9918ecd1d92d26a2dc816e60c12060981828182c0c7b039303a981f2e04e62d34a24f815ee51274427912490c5d460e1cde849e2d2d83e39b2100f8642bd08f3db4be5a590ec10760508aa21cc0bcc3dee15e65a55479f4492431701440a8766aaa343c0f7b6a1e01e0517960f9f6a7ca21cc3b0568c009cc5a41457902bcc0af40af7072ba1ce81d7c0ebb6c720eba824f1594cb478075e0759d241820022d99a3b2081302520252812960e26073b01cf00ed00770a3dd0401447fb67dd117c08c604638245c1c3e073c074503a3c0e9c0ea70273168741cac893e057b9546e872d4764128c5a064579015e815ec0e964749a21cc892485100597011f10d8886c646c7235980d6c0d6f037b0383c1b9c0e0e4d27049e2cfc03aa90a2059fd2cff8e7e0749c2cb8a5c35476109e0873043903a4d4a201cfa0c5d4996b326449244278139808008b6668ec96769102604a404a50252c1c4c0e7603b401dc01dc40eea04038202c0b6c59e0024f4e868579815e815ee0ede476db6420396567351c6e0f3f03d903d98b39c8af302bd02bdc0f608f5e6c840732824f5238acdf83e680f580f9b03aa03948b38a049e9f610af302bd02bdc0f9087c46c840e72acd7a115810e608721d13911601df4d7ed05e5966c115e40af302bd03dd9afd01eea093c98e6b35ad9951cd759a1457b02bdc5b9497540ff821cc00e54070e039b15fb4093d546ab32c0730039501c380e6c57ed1e99a1278153e08762a8d196b849f5127849f02bde893c31dd0c5c05102cbe2322c1c9c0752077501ea81edc0f960273165fd08ac59804579815e81f1ed9081f0f049ea0610738449f02bde818564fc09cc597543b801cb1127c0af7a5e959482cb90241acb541cc9b220893e057b9449d0858084f2a1d8f5ba8ec9656515ec0af716e521cc00e54070e0597150ed296297540ff828f9c1cbc8a0f024f5515aca8a12180e1c893e2893a213ca87639f80e3d594d039816530b22a396e127d6506093c53846a1da213e77042ccc1c8e0f66039b21398127c0af7286a2213e97441158128c592445998391c1d360ee207a703d9809cc592844c5164b915ec07bc45970127aa8ec1278b2568b2eaa3b07bc6a182213d28843bfda8780872024f5438aab51642cb1ce8af60273164710ee0049ea5e959102c8c01de81dfce7e6b2265915424339f8a8ec8120a852c31d90b340b36ab1551d9071b81d181e7e07b2b1cb098a04e70127ac8342b6815f56392ab2051d92ad0163d514a458ff69ba5096a9c001208a6ea0e922c7422bc815e6057a07bb3626c3dd41001b1e4880fa701537407a303d6c1d2458e8457902bcc0af40f766b1507baa8ecceec8ff81494477d5428477bc2af8afd08a0a052b82948b1a6877003d901f281f2c57ed07cd21d79aad40f77457b086758c5c120808008b6668ec962f514e60a7602dd038dc0e8c07b607b701010080c0b6b05b7942841dee8a12075b23dc9af63425a0800d8b6440701c98afda0e526abe0711a8ec962a4b1388eea297a356819c8a0ec642830283c14240eab6c1c0eee85b3231d9a3b20c1203050305cb13e862e03b02251ab18d12491f3e8a12422b57ed2bfab6244b124d8961cfcd569854f955a9aae48bd70f055653a12351d904c501418141e5828454f960e00ec20eb243ac350edad0204360d30a1ac91ace8d6a46b728f9d1acc06b406b5835bc165405580557815580d7c06c106db01b840dd00de7037f01c100e140db2036f01ba81c340d9206d7038480df04ee348b581344b09a84da2c2aa4b15180e098f06972197019cc0d270a2415dc0272a22ea18eed1d91fd495dc0aefa8c2e0647a291ec25c3abd13a55a9e16ce8c7768ec813687f5257702bbea29bd0b420c6b030c030b813c40b5f45c32323d0a0485a602ee0cb285b3a31dd128c08732ab522cb818340c1b093fa1e7911ce3e335f00a29781acc0dbb140d51d92a182213caca889460435010c041f086b246b3a35a91acc06b406b5836580dc20d9b06c903848a7088af60799a1e410f7c116b15a62297813a408b3078735fed258a8c0704c7896311a5c88f6032e033981a4e09b342490123816bea3a948e53fa902470168448e4a67f11d48b5fa8ec912490fa007624427942bd10e624fd1efd062e050911249744e1ff0a123049e2bcb91249109e57c0454f821cc34c28d6746b521ad01ad60db206d703acc0ebc0711075b01d801ce60eab10f1a1d89179640631f860265d132c84b428ec8134412ae09562b5a848501d5e8eb244e90229c0a44138608008b6668ed95ec114e60a7602dd01d181e7e07b602020101816d60b6f07ada2bda77bd5ead131408721d419594cbaa55e990e4c0f7b43c0a17993be4e918748855a01e9b95e7c1e0cba271df51bfe127e90b01484e875c44a315710ab4ef7f60c5c563b2b3e22a7c0e22579043b0d68183b003ad808008b6668ec95df90948094a04a5839d80ed0077007750202c0b6c52f46722938e076355d56848c2d9d18eed1d90637a1898189e0c8f45c3228d817d60a6f464fa474120fc2d9d18eed1d9045981168aec20c6f43130313c191e8b8658a2a2fac0b4c14610ad90b67463ba2ffca3b20618061702e190bec0c8f45fd015b17c8415e218ec8c7768ec82628ae128536029a027481d66075e073981d841d5ed43b442786985116606b246b3a35a91adc8d66035a035ac1ade0704070901be020ea570d4962a88a11a5c8d2f434c234c960908556032e032e80cbc0cbe03010339819e6068103560357c0ce20d5606791527ca7ba0758475935c6018de860e06171362843e8323e18ec8c7768ec830e80c4c0c4f0647ac5150c9005a60ee88c7fa8ec8f73c1d64d6bd9d0329ec03af15a241d66076128ec950ed109e1a61421901ac91ace8d6a46b7235980d680d6b06b781af80dc207040369036c81c2406f808b5841d4ad20d2416b4fb476409a251d9073995b050bc405e40962a301c1a5c86984699219700cbc0cbe0673033cc0d020d270356019c41aac0cf22a4f81d61ad4ed6ce0537a147246ec31d918eed1d90515828d814b48c8f451f816840c4c0c7f52c021838637d5af41d5ed6a714f7075889d815acd1a5c865c066d8265d132c895604b5812d8902c31d9ab108cdb4337233790cb80cba032f0354c1abc0d5a06a34d89863bb47641d5e97a00291029bd138e8a3653cb0e7307593476409a256955ee7a4b151a5c865c0340d3dda8ec83abd2f4024fe6aac29e2a8ec88f9c9d020e73111403ac954e41d620a1c050c0759839cc545c92c54759337603ac429a8094404a02a1da10d94f25595514d40a6b09c9a363d1b248d6606b5836981ad40def2b3721c98aca61c7a16cc8c7668ec81d7115ec565351e7a2dc81824060a060b82efc4f04a1021265893ec62d0099e479da3ca91e2c84b4051d027cd234a6862aca4075c457b521485b3231d916b651d905b9030480c140c17039303ded4ef8a78245df8287c13a6234444278840943c086b246b30378c0b00937a16cc8c7668ec825180a20562a460901828182e07262ab509df11ef68bbf02f301e05422a8d16ac4e84860487557c85b3a31ddab2055f5443982cb8aad4860c060d01d481dd407aa07b709990aaae561445df82f5cac201e0a0802d57a455ba2a1cd5054764ac0286be46bfa35981ad60d8f06c58382c45e2201e031c21e791e56853655ab4aa5134c818e11e2e870447072f73c1acc0d6f03cf2363c1b1c8bc6ab3c898a2ad001208abded3741eb754304427810c041f086b246b3a35a91acc06b406b5837e80e080d9b0369036c81b240dae2ae4892544b1839ef047fb47641d2455c4028c029690a38048e048da2298ab7884720799afc1814740f0e4268a9e3847b14e1115ec0e92028c55bc8340a34190cb8065e065b834b819bc12c5aad108ff424701684123688a62ad724b151a5c865c03408349c14b48b5f428e23a9aad382d7d0b4c3a0d049d23c390a38b8b21a4e8d2a432e01978196e0d2e066f556883b622bda97a54764ab328eea07633391697a54764090455926aca21d1a8f0555a515ece8221df48ef773f3077003d903e58aad40f77457b51da98af284b05af54764109e21e2421902659132e86b2425a153fc1acc0eaf4bd0555c8727155aaab742d9d18ee85100439955a90ab8860c060d5557a92488790a1229fe6a877040044070203c73f21c7a10e750ee0f7d424ea3b2084f0218083e1132c89974359212d0a9fe0d66078725e1c0d7c09d212a3a93f90a4848e61b9cb407435b014d80e0c18e208028b67429c029dc0a78071c074703b580f400f6707b78127809cc508269bfa2bc815e6057a03d8a3d7d1d6e887304a3112490a200b2e0559a3739680e86b6029b0274c13a406c6038301df10f0c847e6a9095495177e0c73431d230e80c1d4cc27b9e0f32423914de1249c1418141e0f32423924938439814429b9c213e9bbd53b8a9e4d4fb2a8aa2bde7fbd47641ccc0738072b1354d109e0e574597052c51ad48d6e51f3835ac1ade0e5e470901be022d610752740888a054e0397e08008b6644b5812da0d2c1440a9f0395ea3b33ba2a3b20af7284414351109e0761a2f10e72624922bdc109f43520c5c407345e58213c484e857a7cd1040145b3a251c129c094f0254025481c4e0e2a073b839e81da60ed703b901dd8a8b20ec76a3a151e1153e54cf45e5828487ba83e6838f90eef54ee22efc258a8d2e4697a1a611a64865c065d01978197c0ce6067981a0419d6067106ab033c89f348af2057982bdc180e0602076fa3969a92007564eaa09efc128c51d92a4f81d994fa028fe076534f741d9ea7ef13edb52711acc0a36036201c10521c11fa54ca04aa028b5379a8ec89f40a7ba0ecf53eda35980d880db60382011f913d68c2e521d51d9052702948141e050604c7826380eac9d5403b323b3d4f7e094613e809fbc4fb6a8fe06b303b290d7c04e04225022dd088226ce1db4ba2702f30a770777c28280a680a6a029713e6915ee0e5a457902bcc0af40edf43b7351801ddea9dc428701430258a876666ec0ecf85e581d59142e0a1b0767a1d997b9e9edaa87c8a9f2a2aa28783ab5514d15ef3e6a11fe8e5a4c1d8274c13368da6436a235981ad60d8f06bf84e4c9f348af20579815e811768edf43b7222984d56246e73f23b6a744e38faa3b348a6a3b20a9f274d4dd6a9bf94df473f20e3e03df01ef08924862ea127098a04e7150b1a6ea3d1ea3b25384457902bcc0af40af6057b8b7291eec87ba471f01ef80f78071e074901eb88924862e29d5a2efc258a85e202f20301c0c040d2e4697a1a611a66865c065d019780cc00668067301a041a4e06ac0675819c41aac0cbf29f92293814a40a0f02830263c131c075c43c823ccd136689af44a31000c088243c209a108ff463b347640eb8894626ef01e41a7988a5e04e903c39a7b653dd0799b4f7014b48a3f063fa12380c904ab29b150a3a35590a32749708ff435f235981b1e048e028c0168412368a5a45afa2298147405a60799a11c9125c100111fed1d9085821af91afc86c046b301ad00d6c0d8f06cd01b440dac06d807078365c1b8c048e028c104e409a2116b15a60246d14b4840a4799a22980a38041c051d0a78c78754e85141e538529c3a1458507a09d2052d23c3914754de20f20d38528ec94e510a0c075c4799aaea58006053602990274859c23c3aa3b25387429b029780a6409d207872b3c40eb88f3356a50b6800a30b9eaa3b22ba90eb909460eb95207071f01c781d253eb6a6ea1c7a0f5c8af6a1110f47457b0e89ca4863d6a13ad35460a2d2da28924862ea5d10af69e6f0af6a40f08ff454f94bdca5f652f8457902bcc0af40af729aa222f8122e0e1f039e03a280e7c89ce29ae3476420ea86f646b301b10c25d476430969fc84e2c06cbc0a2c04aa26438e86847fa31dda3b24dd6459d02cec0b3c0642032201cd91f1687c166c609170a63a8a6b029b02748a6444fb84639a37291b968d66035a037fc1ba40ebe699a0999d2bc40a870ad50b6745ff94764176e2ffa18ec92c54301034b91a5e8698432e032e80cbc06ac06af835589b14326e18ff51d905e782f4c899a8aaa89a7040168ec94c15179e0bd3083aa1bd91bdc86f846b301ad01ade06e80375035b8a612888f2266a104915549986a3b2045c42b521145affd47649f708dca46b301ac8a5fa3afa08029c3b4587040144a310bea8ec82ccc0e9d1e66a5e94bcaa3b20e8f07b34dd6871301da274cd4bbd0e7c89cea5cf51d926eb2391c1d360f4e077fa273a80654766966c22f81c3e073c074503a3c0e9d4032080288ff68ec82628a5228916048b8387c0e780e8f03a70103010364492431714b30a48e89ca04e983959a307435216ced1d9057902bcc0af40af6057b81d311d2c8e93472b28b1413a652b246e5237391b9e8d66035b035bc0dec0e0f0383036ac22d6236347c70b67463bb4764156e905d054b02e190dec8dee46f7a35980d680d6b06cf836980e0806d206d9036b81c24099e44cfa134422d60967431d231cd185c0c8f4657818980cac12f5098908ff463bb49710a2205140515038cc0e880ed203d083d3c190c0c8a293203d69a4ca8af302bd02bd815ee07a647a523d1d0e6289d3027314764a4e04fb85a01089b09fdab2b676b30bff05ad94764216a86f646b301b841c360cb60537a25183ad4139a7d8418b8a486857a057b02bdc1e8e8bd71006875aa8ec912490c5c4e9a2928a2bd8a3da048229210f4d11c6f48e2a3b207bc272301c781eee0f4607ad81399d134287c0a203aba11fed1d9048b9453c39f4139a801c389a74cc1c44a466898a04e714220a4700e7327d5a18ba806547641c740746074783d9a853d4764a4548538071d01d181d1e0f6607b713b3877bc139a913410e88924862e9d350401684414859a432881e038801c599f5cd0b12815a213c087451271c3d52174739cf9d873dcf65871f03a4a7b742a7ca3da52092906147ac1dee0ec603bd3d3484a383b4c1daee7e2139c0756020022d99a3f68a73053b016e80e8c0f3f02020101816d60b6f9def040045b3347649e6e84a404a50252c1c4c0714073b01cf00ed00ed6077150d583b801eca8ed4120816ccd1d928efa14e00b740e37071d01d181d1e0f6607b750a1820034771101ce7e29d32e7e20f94e92a425ec57a16ce8c7745bf817000b8205ee05ef02f7c0be006460647039281c960e9f03a803b980f500f6a07c901f3816f406410643946cd15e40af302bd02bd815ee146d43e321f091ef48e6e44e5027382724843a0f0104e6024f0e7e01ef4cfae431703afd165c51a0073729db910e61c7c45df940311314260c03e329504d21d42c9a338957b4be7518583c022f5ca310a250626284b7d1a4e86944695a197019740cbe034501a301a8e055e05f5088e030828b4664d312df52d8896592f44982c4c0af0e6a2b25178445f03a6ca2fa5155a29d098a0216039cd1d2485109bad515a44c5010b02af68cb7465fa19700cc006810699945a91d140ea609629c7c85b3231d9a2c28c13060b03e5c16d40f7b4cd74d628962945791e9c57b638f88f464c402282a6eb48bce8a743a380e9007a007b7d0829179a22f812140e9b03a8942dc739c96d0c25d4520a2888ea607b783ded9d341e06117c0e8e074933a6873dd45050e9007a0a10508ff68962245c1d26873e51628287c0e748b2e0c25a7f21365e25b44e2c03a1909d00e7f428b028e814b4ba140d05048227b2a287c8e2607bca14b09062891a12180e4cc5aa16cc8c766872a2dc816e60c12060981828182c0c17072781d441d4c0eeb07ab03dbc1f2e07ce11e7b4409131405e605e583ded1f3e8760428802cb89b0c94b151f383ca9141f357a0f02d0fd22492ea0d10ec1d820c5c07606873a55200800d0f102052168435c6044202d08232d12ac15180b4205b24693a34ad0cb80cbe03490199844602c6a1ef688768e27040045b3343511026094702520252812960714073b01cf00ed00ed2076b03b881dcc0eeaa14904820200342c9102408be0388039dc0e880e8e074d83a7c0ea40e73685ba2628a18631000ea9062e0288142fd165d42529e6e0e9266eb252c547ce1d5e03a024b15891c39ed143c39d62852a18b9d23542ba8584287e7d84e7e285354294783414e01c740e8f076b81e841ecc0f6a07b74f2aa2609c489ceb3a2684038202c0b6d3a1aa13e049e9e550af20579815e815ec0af703d823d791eb6ce3c0e650f5b4439cd86a79b8e9287bd0e89877d41c480e740761075f83ab90eb8a1e322d82287e249414e01c760e8e03a401e88093c4fb04317141d1a0f20e6667b6b3cdc1d6e88730f5d0eb767fb8e7e0a01488760f5d500c44c50287c73f044c00e3e2100516ce8bbf2820229dc0a7807b407b581ee00b7c0e6643d72274c9f3a9dc6058782518156c8dca4373237391b9e8d6606b581ad81ade0d8f07030383c1afe06c60383036ac22d6047e447f2267918e6906442800316d15f6057e032801ec5745e3d7e11fecf6e67b4a2cb8a0708f9303e60244e263540b164be50302767239b94c1807c652a09a4285b3a31dd0c180c1a9ec11fe678570401447fa207c10fc087f02460392c0e5008170244038f90e248b2e280e313058bd4387913a6094602c0022d94b6806be46bf235fd201e88fe46b301ad01ad606c20705a4608e3e3354873f0071603c101df00f00073e077fceec847fa31dd12340e36074581e881ea40f570489032189fe814cc1ded25f44962a5f38a3cc2628143e39f807a3a2f5c9fce88760eb5320311360d0081e148f2f5366878e83ad22cb838f88b6745ad816009f6e200d47a52838913b444bc03d3215f09f708dcb46e72373d0d6806b606b781b081ba406f406ff01c080e0c0dab05a593f1114dc0a6b031d2267d0ba0187208028b6745ff8c3a908dc8a870af1020cc0ad8899f429b1109431d415f2654512ec0e62cfb144e98251815f712824ea01e9a9f5cbd391eb54fa49f570e9303d74f6b98800394c0fa00eaa07cf03e6c1ee73bda9f363d3903e803aa81f3c0f9b07b9cece875bcf69a2492f4e4729c100516ce894e0715039e80ed4077227bf93e0573f00eda6260039690eac8a1e04a313e149f0e2fd21ddf0bd70597278b82bf02bec0edca7501dbf0ec766a91c7c842793dc41d8ea4274962a93f40eac8d2e4699a3b6910e6065c033013b4872d4e7e01db488760ead0e939ed7077c5e9a176e87bd01efa7b0c1d840e740ebf075f4ece83c101e000e7c0eff9ded07bc9e554f2f4317014409e6c14cc03c12e7e00f7c8b2e05eb831c947c007044707235981ade06b206c78363880dc22f10795a1e7938f892df4693a1a511a56865c065d032f8196e0d5e0669019989e7226124ff328ad1d17d12ec6370c7f20bccc57a109e4f2b52880909d0f7c8bbf0597210da20ba1f416200898a1cfc2040820022d999d9c4ef64539029cc0a740a7602020101816d60b6f077ba27389dee0f5b6789a284817963c33096fa349d8cf6f0821ee4cee8475b2144029628b2e0359235a91adc8d6606b5835bc641412df4382038480df00d2748b5841d40cb8119d431d21a481874060e0f152723058353aa463b4f4d09ddc89ce04e783be9641a0f0650f24ee8a776218b988053b7d9dc64ee80a660efaa6eb2282814d4050e02884df7842793b8044563bea9aa4909e882e8f0647bf2213c484e92c543b1234b91a668873032e019801ce48cca0693832fc4a0016ca131404e6275d9105d9d8c2fd21d26a21d83b14100116cc8a73053b01010080c0b6b05b783dc93daece9b7525062e050f93ad1153e3275674d221d875b4100116cc8c765d13229cc14ec0404020302dac16de0f5b674d8952d1a248d13432e019781aa60d2a06a3016c50b6486084607a329cb82c2efd395c2a7e389c100116cc881304a3812901294094b038a039d80e780ed2076b03b881dcc0eea04038202c0b6c04e6271c03b199d00884f0f6421128c30919da249218b8143e4e464273139e4446a1cb208ac09d30e520120025be8d274695219700cbc0cc7067501a281a360cc60689821689cbe316f030422a9d1dbcce4712ba01d9162d0053e1db70bbf02d09393c1dbc889b272b03b6d0a7c0bea62f131681172093e445b80764513209b404ddc2d3815160552429f02aec384a8ade45fb889a9d4a0c76a389876c857902bcc0af40af6057b83b791db6876c4396210e845ac4492450fbb5a84c5027389c568af6057b81db10e58ce2f44398eaba249218b89b0c85101d570eab6700a282814a40a1202830283c1ddc8ece4765a97e00ed885e6127eae9ac18ec9eea0e520303d9c068d27434a2197019740ccf03490354c1a3e0d4b063fa30a8194e065104d7212000b42091e0238016190aa02c6e0b648492135d4d3a45e5866ec0bcc0eee43b633759109e252f4e2b0cde83af03ab90eb099ae0759839cc1d6c071104e7137a49bd61bf81caf045612c6aa2e857b8395d545c85e202f204b15180e0d2e432e0349c0d5805a105afa2d3c37b28a2f06138c9786972a9e034c51e649b0c0ef70763038ac1cf6077a03c087710093c4db9027304b7d3abc1eea0e520349d0d28865c065d033bc1aa60d5e0669019e825d6b1b505df881a475742bc815e6057a057b81df91df68e5b533e813989b1e8a6b18b2b367d1d5ccd1523a323bc920ea8a0b06f7a1be11de68d6b06b7836481adc8bc61d5ccd1523a323bc9177e1075428b037bd0df0ae2c46b5835bc14740d9206b708bc4779cd01c49f222dc48ab0704533d870682d025809ccc831fd1464b68616cc8c7644e71354d16e40c13030503058182e0b6a05b71358915e40af302bd02bdc1f0c8e6f66b0899f40ec0cd1504a303ca9141e1bb54679a33dd0cf8865c065f019801a1e0692068701a44d9153581165c1d829aba049e36171b36376b049e03b0334541e548b3f02d921a5119740d1f02330584a680cd5093c512c5823309db820022d999a7284a404a50201c1016049e0755a2cb89a2a0ecb450784b7d0d288d2a465d0197819a40cc6066f0c74cc35c8f704c9d343008008b6642410c1211c6e0404020302dbc1d6c8b2e268a83c790a2c04aa1e138127825becd22069528f700cbc4064132f12df4693a8f7037ae26e313768197013268c0f58fe029690cd809ba12ed20f451f3841d50dec8def46b3035ac0d880d9241ef0a5702830283c9a0814cc479723acd4bf03c6e1d6c8f1e52fc0798820022bc815e6057a057b932b9101c080f021e021e810f60486071fa1c390e42ccd345df841d50dec8def437c28b711acc0d6b06b7829ac13a406c406c9035b81c5cccdd4507877080e22c06e1c5f4cd24295077080e22c06e1178838bd0e3084aa04b511d3a3a30711863b3331d1a5c8d2f434c219701974065e0673033ac1aad1b4e18ec92c5265ca1498147e4cbb42fa02f9818fe9bd9435524692039426c921e71fd216ccbf1e05bb301c119cc8ce7432e032e81aa6068203514853a442932950f48873047a5b1d18759c1571156e8a86715d4b8a024f12ec098e40e6a439a21cb00e64072e472bb2e31165c20f405078145809544c87072fa14883632243108b5931e934788d8f46b3037280e080ab7491238aea64202969259ca91e0a3c4c7c42f101790258a9bd94697269e58ea4a0f4882531ce3632047e44738c65d152c0c4f02603199a3e70c76a5d8930e998da0ebb661c078885b3a31dd986ec746028e03abd13a408a71a0388b709892269960f32aabd0d7c8d7e4360217f817f60d66035a01ad8170c8e0f0817a37481b8c0a8608b58323d111e055a4537afc3c15cc0c9e15af0b6749c9a12801b1e86c846c9a35980d6806b6035f036c81b5e045c42688a81c91cc3ae91e1e89d229c50c76644391d181d5e8eb604e90229c45b84c1e25fca4b151a5c8d2f434c219701974065e03408357c1aac0a5a428b028c80eb0cbd018ff0b67463ba1418141e0eb243ac214889810269960f321af91afc85fe05fd835980d680b864707840bd1be60a861a14c9da89c9a12801b1e86c846c9a35980d6806b6035f036c81b5e045c4268848e512fe895a0a300b66463b229690d02868246832341d507a065c065d01978197c0758465b833bc19f40d2e06a9835781ab40cde06a3813a897a00c7f4324017d00b40316b12c02181916ec860e05f78175850920eb24291122d02727079a18ee865005a792ebd14be0a6609c9a128009440d8f43642364d0d948d66035a01ad81ade06be0360836c81b5e0e13022e21344191e888f091ca8959185c08db04bfc095a4448edba4a7872aa3a301d611d5ea69944e90229c0d7c8d7f43602a7b04eac0d6606b581ad809a206d807030383c1c160dc608b582d9d18ee86500647a30b8146c0c6f4537a30e80a440cab462da2fbc1776271a1caea4a11cbd04da24459255496fe072a0399012781cae8b2e107a12dac72f5253c96e40f5e075d22cb841e80791450781458507a049e052d2f73e5b3c127896cc07b0075daab0c41e807924507814584f1a2e2c451fc7fd847fa31d98e8c0eb6254ea2fbc17ec060105f992ccd0a3805260527028e809b82d6363fe83ac91a5c869843ac212380b42065c032f019a019b60ce60685034781a4e06a10356035581364ae80063fa2d7d123c1c8b4324016980c1c48b4048da2298931e86be46b30383c22d6b53218eecafa435f235fd1acc0d6b03590374c0dec0e0f03730382c22d64b194324028c80b400c8f57162fea416be850602d303ac90c4c0a473841040145b3a31d925e68c7f45c38255c1aa686aa45c32197019740a96069381a680d100d2602ad229ec150e0b96420921838083840c44637a2a4c0b4c0c3a05afa160458b4100118eccaa5256504bcd18fe8b8704ab8354d1aac865c032f0336c19cc0cbb2571a294859ca89974d3e826d8240a882709b104005f99226bd088209b602652209c0814841c024712b59114c04a0116f08ff45b3abaf91236a47246b303649150e0dca06b5815691bde6c320c900a3202d012b100eb08a0f507d048e047fa2d995c58bfa905afa14180b4c0eb2521b92ab816ec8d2e432e019a019cc06ac064bb263d0c1c08a6245a091b85c38255c64968c2606ada64700cbc4aa3469b49aa829b029b885842d9d5a98b37906b302e191b9493ce938e8be202fa02f98950c8c764527028f8147e0c7f4deca354d0d5484b6032e032e819b6066406758264d132c89a7135e407285b3327d094dc0b764deca34b91a5e8d324699a197019740cbe0330019a019b60cf30332033ac1abe0cf2065f92430935289a7739b0c7642e9012d893b6075864fd229480a0c0eb26506a12607f5205a825119295519d48ceb433b2197019740cbe0350834bc0d5406b15b450c76463ba138109bc844a02260269c94800c7f43280323d185c0b0f1fd48188816be8cab459f01ac10cbc0d3a9433040045b3a354d0d548d56432e032e80cbc0cdb0685034781a4e0d4a034e032ec09948c2a02052ed2c08280586459f02c3c94464a19430c02e191bde901091db0e0f47092384d1acc0d6b06b7836581ad406ca09c9c83688b5928582f0b23b618ee8b5b061d018980bb08c8f4545028d88760c51e18ec85a11fd482d7d169e0c7f46a9a1aa91aac865c065d019780cd00cdb0332033ac197649a944d384de9672a197019d404de5cce2269c96d4100516ce86be46bf235fd1acc06b406b581ac80dec0e0f06f981b981c16116b24ec21748096c0b86454301569152e041264ed01d61141e4b7a0c3004b20ba30b66463ba2dd937b28d2f432802d3c19740c8f46af832ad18740c6f461701d61141e051688250b66430321a850d448d4646a3a19701974065e065f032dc198e0cea0677834b81a6e0d5306af0334819ce067a06ad033781a0e497724d182dd912ae048093530a7b172d0400609c8102912d604e0535e04ca8200231d90ba404b602702137908944978452901418141e0eb243ac32624931e0c7f64860226d084206220bb1064802d00325d0c1c48b409c9c8ba85b3a1af91afe8d6606b581bd81c1e06e6070582e1922d60a86030c031bd0ab48c3a054505d88d330a5a820022d9918ec85260527028e8147e05a123fe83ac918fe991c43ac304e40c90316b03070102916ecc8b404b584e4c272a0996645d220f80d7c8d7f42ec235981ad60c3a07078382d11e4301c0c0405e202f2122b992988e9743a531d18739c2d9918ecc94107af03ae916ec8b2e107a034b90d30c8a40f23049e249502d990f600ebb45bb22cb841e809460697234c94cfa0792432e032f811fc8a0f028b012a84f1a0cf3067902328bc6c2d998e8c0eb605bb234b91a5e865c065d019a019cc06810685034781a4e0d4a0356033ac91a048eb2485814600b424139052d21504141e098f0615026cd123c161a093123ee0c900a3202d00325d14b4860e02830263c131c0eb244d9a138191680441022504e4c45bc31dd0ca00b530655a30e891da8d8f4365235981ade07040709845ac91c8323e11fe9393857106be46bfa35981ad60e0f0705845ae46ec311818de89d60307030b80eb08a0f376b0c77428c0168414b48b5f428302d3c1d649bd943240325d191e860e44990c774293028e8147e05a1075926f650c9031d4064ba1d610c1c48b409c984e54917486be46bfa35981ad60e0f0705c89a845ba11042890a6b344a98232a44cc31dd1b1e86ca46b3035bc0e09226e16cc8c76472ba1cc8165c20f405bb239791a5c86984507814580cb8065e034081ab01aac31d4024f34328709845ad9c6431dd27261d6757e1a14d80a640d6604f7a383c1b6e8c8f435a018981c1431be1db6872c476f31d18755c2ca86362531a08008b6645df841d50dec8dee46f7a1be11acc06b406b5835bc0d7c06c406cd836481c240d6e242ba12901294094b03b403b6d0e588ede516e24e4c13a4076464308264d0a0c0eab476722cb9178c31d919b6866e432e032e819d40d53067387740783631fe8fe40eb60241039ce42742d9918ec8a5a5f8f028c967ac100511fe8ebb475d2395d45b89393052f027481d5e849e2416229480a0c3fa90759212380b42091b45afa22980b4c08b763ff893a8200a23fd093005a8048da2d7d08900b3e045bb1fcd7f0cf73c1d64ad22420022d9918ec8526051f91ff490140c7f56852354d0d548d56432e032e80cbc0cdb067301a8419d60cbb034c0ba008fe88b764465812d80814899344cb220e8134f01ca080288ff463ba1920191e848e048da229816ae08b753662223c11d6104a18ec84aa22090a2a418fe85f402d00309c32382d630c0d045149350b2e0d1e101b808fc88fe51788237811941bf323ed21cc90f608f1e43cc29a641e1685160255028e812d40993466f219781a0c4b6e18ecc7c2072f2397d0e540730024f0145809544412141e868610a3c47c6432e019c01aa60c7f5532ac9b58ea4198819b60cf32202245482002120820c889d223daa11840e848e7e43a0214581474096a193b26d8824f11e990cb80d53063b31e850a2c04aa15940a0f414b485a105afa32a866b831fe0cc40cdb06798a77d8f3e0f1a56788f07828b1104809540993545990fd43c2431d90b340b36063f039181d34077003d901f281dfc89ce23a822efc20ea86f646f7a1be11acc0d6b06b781af80d88070406c9035b80ebc8b2e0d1e101b808fc88fe517883c9911bc08ca0df983cdd882a0e6b63aea2bc820c889d2028b012a81e248a3a04b50264d19b6866e432e032e819de0cfa033d0c76963b0860e061d242b85af2349d0d288d2a432e032e80cbc0cb70338033bc19ce067a066f4714a39b910541cd6c734457902bcc0af40f8a43e021d7908028b2e04a31047d823ca45c133e8c3a908900dca423f2233c116e8d66042399f2850781d7949423c9a8e50852a052b81d79165c20f4079322d791a4e865c069704b15594442851a4e86944695219701974065e065b819c019de0d2e0673819e819bc12c503af22cb841e80f264507814593e7431d913140a1f05eb913788cae8abe2375a1668166c0b3703d901f288e0804e68dff0af2057982bdc1f14bb5a1cd70b5e434a234ad19740cbe06858347c0ccc0d47024f02d998b608b2e1d088c7904e628e6b58eb81505390e5e2208008c76633311ae5139409d3027411b450878087a043d812180e4c070e4717224f861e88cca4665a197019740cea06a98339c2f4e26cf18ff04822334a24f816cc8c766363a2dc818260c1605b51b0b820022d998c1e84a404a5816d80b7007644f7504b7d4ab00d2a52ba21979282c2d998d20845602bf0e5a472b217f01a1082679096846a502411158009cc46a645b502db8479ec5621f1d0eb38afd040044070203c10f4087b021f01c988cc08e2e427302fdc137c8cea4675a33b90cb80cba033001a841a5e068e2f5b468a424301c980e1c893e04e7b16985b32139809044669449f11a0516d40b6e1396a3cf8200319a88cf43275420201018ef7c1972067c2d990b6c05b8227fae84441e80ecb496fa34a90cbc0d3e05e709b8c63f8465b58f78ece859744ff873781cb00e64c9d615e40af3057b919648cc004e68cbd070e5dad072182411196d76b5141e1dbc07b073ad0e6f5dad0f8ea3002272813a604e823051193d0af40af70e694648449f039bc0e580732038701cc193ad18c908008c76421e021e810f604860393038fd0e1c8e2e445722fa819948ccb432e032e819d40d53067385e9c281e26ca16cc8c7642411185516e40b73060981828182c0c1703a882da816dc0c7a07c328ea11cde8bea13a802f3908882577434f219701974068a034601578167e2b1e08008b666307a1290129645c61db70400593aa1010080c1def0e650c7642cd016700f808e6b42bd024f817d404440bb810a1a2d6a2bc809cc45b211b8917008b60ba11023f223f911bc08ca024f010018bc6880e0407810f010f4043e0243024381c7ec4fd459f82bec0b64977a62ba8721863b3174d166c0b3703b801ec80f8090a1629b8349d1f14865c0d3e24ac50d2405f2898f048222e703d780e940edb6409040045b33171064ea84a404a59165115f61eea1836872c820022d9914e40a768a050b66463b2304c182c0f8643b02e84411fc88ca059f816111a3e8cba034a1789859701d800e22075e0759c4ff8241115288aae456022b9915dc8b0004e622ca115e58af8840045b3269f117ce459a193aa29cc0a74689a0800887a021f01c3961e89c2b34bd0b66463b216d80b700ede476da8a2534f88d274695234ad17ce065c032f032f81aa60d3e06a3831fd179c91f208ac14e203888139a2acc3d781c7e074a640907b00390b2758579815e87bfc2d38151c709616cc8c7645b902dcc1826060a060b0305c0e4c075105b502db818f40f8e45798139847508bce4d430d3e849d824f80a58450522aca1d8129c439be89fe94e28a0f0c7642cd02cd80b38077003e503e290f808af322a1a24f80ebc94e21cd70c76629422cd8166e07c042bd114dc3af416c10d288d2b465d032f80d180d47027302fa820bea2381934a4ed8200a2cb874221aa211b8839ad08fc88fe449f02378372a8c3a08ce860d82182267e16cc8c76628722dc816e60c13030503058182e072603a882da81f0c857a027301d81165c3a11107a06a881e548e6f459f824f80b64a37a35d14500449d824f80a584505227fa6a880e64072c73ad1dc2038725380388cc828167e2c1e09cd13da1d6c0eab73ad0400421e021e81c7e870e42bd0c3c4457513b91c7e857a08a422cfc17d406944960187985b3313950b6c05b8076da15e817d41ca413962575820022d9973ac8a72029d03d790af49bce11fe8b33072383a6c1dc40f4e07b303e5c122644ca45970ebe85b3ad7fd170c845106f721ad18a2c2d9d17fe268d170d0ebe424f0139a26347334c20c16022624c9c4bf8d12a40e6c8af7898144bb401f44bb0eaf071f14a04741263a24b7e167e0c7642d9294084b6e8d274695ac97c0cb80cbe06638354c0ccc0c7f59260c9c4090008874b9709d304a31128115e40afb02bf03e2d0f828bea3487040145b3a421c213804124359235981b4c0dca133524105133c8ab742ef2f8b847fa31dd882e8b33059d016781c8e0e9b074f03b881e9c0f6603da03e4c1f2e07cc032103e6d88b0c463077fb1190093c0ebe450f01398887a8a0e028401e711e4eb20d457902bcc0af40af707c5a1f050e6c89d304a304338888e045e52602223d3434127a2304273817960a1288350ebe450f1117009cd10f6141c050803ce3115c793ce89c3de42ffc641a8af20579815e815ee0f8b43e0a1cd913a60946222389301216a8bd60557268d8200a36990da88d6606b581ac81afe08bb422f2114516151081177e0bcb0853a2f281dfe8d2e434c21ef10cb8065e03408349c1a9c0d56024f09e1115e6057a057b83e2d0e6c89d322120ebe82e705f6850f025184a7a3e771e27049e15018ed5876b23122457b3dfd84c501278540700f67b7a09068807093e057b86fdc2d8434b90d308d324699a19700cbc0cbe03300336c19cc0cf30338833c8197e9f3a87ea264e09044109077703dc81f3e0754072903dcc1f3c07d0075503c19139c049e87db040045b32262c083c096f042da2dd90828c6aa85988a0a0527029480a0c0a0f0dfda1d890f2cc3bf4bf7a6ff9131e098e0697234bd0d30865c065d0197819cc0d2706758355887a407c442bd4119a1e781f2115e6c3ae0af81e3b457b8301c0c040e7244a31000c871e42a904d9a1e31088204e0422501239fe0d0b3560a40e7244a3071f115e40af3057b01f211efcc00302c010e74875a05a1875d06b406f5b4a89da6439185b3231d91a4e8d2b5fd481970197c078c46970354c1abc0d4720f3231fd17de0b4f5a1f0c76431e016800be843914695afea4197c078c46a39079917de181a16be85a6871d054a81190b5b024710db10c9005f4217e307b11a5c8d3346b3019700cc006be0362036d81bce06a10356032fc2036a69905a5818194b00853203c622fbc0c1c42df56860fc6808f884f644ff1e59820022d9d18ec8c7f46a9a1aa91aac865c065d019780cd00cdb0673033ac0d4c0cbb209c810290838434a03c63079913a411b345fd88b707ec08d7e5aff82e19111e08d3035a012c8851425ac86863fc142208223c2472a67f7f010400447fa2d9916ce844a1686022987e3404e0448da91c917de06010979a2fcc1b1e86c846c922a1c170e3f3244ab818901acc06b406b582478099486b806e501b780dd40def07d3a20f8106e8b8647df22a580fc2855a4575a1f591f8c8bb305db01f690a0487d447ff813c80fc88ffe07e5a3fe81f9e8ff707e923fc81fac8fee07ed23f790fe08fe347f32b0c01fd68faf47f7a2b3962042d9d17fe0b5b0324017d083d88d66035c01af80d8806e806f381bf84d320b4b03c630b3d0cb80cb7216fab430114c04511f8d091c9150e056c441ba2e782fb41001116e84410447899fc08f8bf80046506ccd124e841c0669a1029197c0956033a09b3835081ab16d0ca80c3e250a44859007c442bd411aa162039c915ee1bf70b630456215e01f2115e70afa1efc9bfe4f811fe90bf79c7c857d10ad92fdebbb41a5d091b422413c693e003df90ec48946214090a790a3042a2428f028fc1e7c878c450b82748114e26c45a0388b7053d8401437990a5a4342219800d2c868243408c764693a34ad0d2c865c065f019801a5c0d5306a381a1084fc31fe0b4c05a8208e22bc815e6057a057b02bdc0b5c07c843e223df91ce4c1a403b12251a13fc1528809f0462169f09da146405f4052d218190a380bef16b1907983c6431d9091c05182133a32dd1976865c032f01a040d420d56052d231fd0a38420e5cf70c7660f021470841c425b466da33790cb8065e06a9835185cf631fe08008c76611c217d017cc0c7f4deca354d0d548d5646aba19701974065e065f0339819e606640675833ec0d0006780339061b84f9c09964d498264d09d426bc02052269c80e41855462385218200231d90c0c86a14351264710cb80cba0307019c019de0cff0697034dc1aa60ce7033d0342c1a3e27ce063fa1e594bd40648210e02659132e99e4351d040045b3306b83526099342052254c12ae406d041f1052016ec8b07458905d8863b22fbc0c0241e603c6228e813742d63426e03cf91a5c8698450b819700cbc0cdb067301ab01aac09934cc7026c918fe895303cb211040c900c974307107b11acc06be17e1ab43045bc23fd1b1e0d9a07078246d114d04ea13a408a713622a7b00d7c84d1492f0b66463b229690d02868246832341d0d08a83d032e032e80cbc0cbe033001e594bd40cc70677833e81a5c0d3f06a98339c19bc0d47034b013a818fe864802fa018198352a6bc20d70a12425b48f3e44ab9000c16ecbf1e03c622748114e26c45fb021af911a60d6606c7b19182002262c083c09b34445040a85b322659490805d60bf9228016ed0bbf0bf7a1790180e0d2e4697a1a611a66865c065d019780cc00668066d833980d020d0a068f01ab00cc206640340019c41aac0cbf0247031d9161e0b4f063fa192014660a5a464ba14700c1c076244a30309c0f2ca5ea208fa100117fe413902a081029083819e420ada13203ba094480268228e81e7cc15f46b301af81b9406e8037f022dd5a1808a617e1a91c9096405f65f810d8f0e0924e5411a6c6461324895320a409acd160e844102c4104dd08944130445ba1af91afe8d6606b58374c382486e60543bf1b847fa2328123c2fc344d92359809a08d8f06cd0383c1474091b49ca83cf908e4e8ba1196088a4d67040042c102c4c4d66888a02052679042341128089c8a3a04db83cf913648441045ba1af91acc0d8f06cd036cc1b760e060e09247018c8c991c156e905d715d1c7c53c517ef92dbaf0a0bf7c39c9128c0b2720460f9411e7c8a871f332f85d0a6809d2023a01e314c508bbf7b9f0b66463b303a516e40c130305030580e4c0b6a05b701e05139c0bcb0509018c91a9c8d4f432e032e81a1e069206858347c093c277c51e7a2a7c15e6057a020027dd50b5c6c1608008b666041a14e014e40a7602dd03a3c0808040605b783bdd139c0bcb0509103401eb68af612a5a34491a26865c032f034a8093c701a153f033218ec8d530bd42755a06283d790af41c97206301279d2141279e1b4127a061c114523dd02f9183e05a0031a296e4583423fd18ecc087063fa354d0cb80662066d834781a4e0d4e0633a18d11874060e030903c7925be8af3057b81ec10e64862103cc21428434085ae0583a123811940eb6442d82518132e899644a9812d05f868d6606c78797d123c406d3ace8a6a06c7a36491acc0d6b06db01b68c3642518164e08ea1f2822a1df0bc1878169e1e2a4f1e0c67820022d9980e684a404a503b19139c0bcb05090c1b919b68cdf432e032f81aa60d527a7b048180d90bf3025b09be84ab82f9826c4286d00f4cce85b34100180a088bf0230011881cf68bcb050940588663085b85b3235190cbc0cde03540265d132c86344633a2e4c175c6f0218ec9e401827031fd7a7a85a0060f86b886a7c127a026c15080b24f73a8094857a1e14b15e9f823010c7ba23100457b02bdc7cd4396e08ac403c439f2273817960a1213e03f109f8aa2a7c7ea28a0a052b0293814a40a0e0284028486200a76e03be01e081d5c8efb4779a3bc915e40af304a302c9c0efcc01d4853a1780178c06021db28317c700834be7f62400418b281de1680e22dc14f60406d114e06be46bf21b011acc06b4035b0363c1b3406d806d9836ec1c0c0e0f06b90371809a2fcc6091cffd614bc0530080da1af91afc86c046b301ad00d6c0d8f06cd0383c1b2e0dc6569908ff5fd48ffbd14bc0a4608f5101b847fa2d9d7f8288a602288b4301236a47246c7a1b211b2486ca4543835980d680d6b06b781ae00d7c0dca070d037bc1c260837480da12c80a6c0b8642e902a580ab48bb305d90168418ee8b5f42d302d3c19640c8f432406f6517cc06110c8e0bf1c3034100511fe88b7435f235fd1acc0d6b03590363c1b16091b4239011f1119408d310f3abb682208223c08903f1a133f8fd657f383f98463b2349d0d288d2b432e032e8197c0d2e06a9835781ab40d471cccb9ce847fa2978148c2470123708ff5fc00246d24728d8f436421070152e0d66035a01b101aec06ea023e22139119404b4024009acd5804866842d3019707ec615e20802849802d082d7d0b4c1c12449d235981b3686ce46cf21b100d680d6b035b011f11ace0d7706eb823280824a6b3420e02a5c0cd0884e42bc2197009680bef0663833a98bec93e448e026d1435f23598382485a17c83040158b281de149f229ec02092134412fea3fa7e7290a742f0034b91a5e8698432e032e80cbc310143408349c1a9c068806930355815e60c0a1efdaee45169e061e05afa16046334fc4118ec8a4f05298c8350c080c067a91095728b3040145b3a31dd0a44102f4270a271d102c088f0543813000bfc11c005c32323d4c5a3f0f02ad22b989c2412d817e612a859cb3f1816cf08a602289239854b01569176415e2744e0efa44e702f2c14243e6862010c77432701930537c336d19be865c065f034b81aa6e8a613a43dcf1e1d320d4200a2d9d15e40af3057b02bdc7cd6077c03c001e080e7c0efa475723bed0efc8e5b44a30faa5102c0a8704478fabc7dae853402970995945b8101b484722a58170c86be46bf22e6c172e0d66035a04e111ae40ae702b9020dd11e408cf449708ff45b3af8fd11bc3ebd45df8faf9139409cb132b28b702036be330dea21de1152c0b86435f29699114e0b9706b3024dc27088ae637cd3b597d7530ea42ae2233d323cfac11514304e1e9eaf7ed1a9c8b4f030f019700d242c6e7cda994e1414050807792f8b911a60a964cbf04015f0bafa7914140a0e028403bcd1de4a67f4473811a0ccd416007d3404e61dacbe828200a23fd0a68053104790f998680e24f9080da91c0082486be46bf22a5c08e20d66035a02acd12368dd306f50bfa91b2e044849e93e7445df8429d63c68d2e434c2c5950cb8065e06a7035587bf68a3f030f389e8200af9b808248a97023a0f9b5f15493e562cabd5518ed09ce05e58284876ac3b597bfb040145b3a31dd2036a4f9136ba1af908248a1706b30153808a2047403760377c1c0c256a457f0919d163e8bbb06570c578200a70754b168dca46e7214d01acc06b60dd809a5d0d6406c61f032918847f42cf80b4c2d7e172e46c211febdf65f00a11f9119e0d6606c5a363c1ad6091b46bf8229845bc6f31114c0451091c89698dea4409d11a604b208d830ea8200a2d9d16b62777527c8406d082486be4228811c424648d6602e902ec81ba60dea1d51015e14d00f7ee08028b675efd01049152e04511f00a35980d7406f61f03214d04eeeb4071d1582acd17342e1a08fc86c6435b037387bba2ade0d7c06c4080da14d023f4c1386bd83d4b18ed06b2527ca35980a68475208028b67447d21b111b148d8b4363235980d680d6b035b01ac80dec0d7206bf83738203697ed429a0f775152c0a9705c321049111e98b608028b674559a2e68150e0b86420922ed808a248da0af409ce05e5a5b784e70273c72dc9e35678c100511fe9c1d46e52372d0dccb40746b301ad01ad60a6b052f014c80d640d8f06cb835fd3bac100511fe898a1ea4a1040117c08c60463811901c3e073c074503a3c0e9c0750075303a9c1d54bda91d138e93854f8139816ce849e1ec8a2828141c0508039d23a190e82b20d457b8395913a609460e3d811f10d8886c646b301ad80dec0daa38bd3b591ea501ce97aca8bbf0853a34b91a5e865c065d0339819d63d8342bd3c29874b2bf4915e40af3057b8301c0c04074c472b2274c128c047c46c5a1b191ad606b606bf836a84d8808bb422f24aa5133c8e7f42250110412a604b40270214984d9c31d9629aaa03057982bdc1d2c874c472b2274c128c047c46c5a35ac1afe26c4073fac1387a7a8d4e4354219700cbc0d2e06af0351873323b8318ff0a1e0e7504e67a63304e1e9ea35391a9e865c065d035781ab432921af58c58463fc31d918ce8634430f313698af28600853c1da00f58ba271e8d219c62bd072c1d138e6785b3231d9767e8a9f1e5322dc816e60c12060981828182c0c17063d81c980ea20f6f03e702da816dc0f9f5e5881d81143c049e11e7a2efc79b80e6f5e762293814a40a0e079daf3c109d00f165e7f04b7d1a4e86944695a197019740cbe065b833481a160d1f03330c6840b4272ae17ee0897096fa349d1a56865c065f019b019d4066606a38c3e1115c89aa181d3ceb126583e393478f31a4614319a11fe8a0e028403ced1e54a4cb0f230930134780da652ef235980d6406ba1259af0d84e982518798c0f8e457d88d101f0c9148459f81a511a548cba032f0347c0d500584463322328141c0508079dac378795423fd46140c664507014201e768f2a5265879182bb08b4e0693a6e550cb808de066781a4808f899270234060d023842bc815e6057a057b83e391f0c8e6f516a8274c72b28a1e0ec104005da4af15878b03c8a1e460f249101e0e4e1e4422bc815e6057a057b81c851c7e870e516a8274c3360e566080084821e1e220480ea43c5973ad0e26073b3c3c838e03a39e1e4100178ba843c043d021ec090c0e4e0388a2878641a893b049f014a00a540a5703872ed5813a6315e45df8429d1a5c8d2f432e032e819cc0d170675842dc78c4072152bf246cc3f7e8e2e459f826fd0c0061e678c090aa3f7f31e3071fa2fa8d3bc120878788752193aa2878739c39281d3ef0f218ec859a059b01dc00f640f6707c903e58789607c042bd3c4a9e2282d791a4e865c06970429d8af42bc815e60af707c5239ad13a622d51caca28783af41208093c3c1975270b67463ba17b989f45f4c7854247c745f0c764e29016c92f180d2a4304219781924c40a410ac9d6784e10a749599782820022d9914e40a73053b03da81edcf06a1a56a574065f0e8f81a8e303e17ec9572177e9d4e15e40af302bd02bdc7814853807b503db80e648f5e43d828b5413a63959450f0eb68200a2d9d4edc3b621dca8ee5d14140a4e0529028380a103bab453b814f014f40eb7473323d7d0f628f3244a30d01c0ab48bbf1ddc8ef890b400c1f02fa0ca4932380d5a4303232e817de069405afa169815d6848e77810400463b231fd1aa686aa46ab219701974065e03340349c0d420ceb065d812380b420b5f42d30ef0015d6857645f781128114e060643c321381137e89aa05f30249d37b288cb025c040a847fa374d0dd48d66035a01af80d9070be169e061e1dd9032ad1abc865c0693a1a085f782fd80f0c85221362225dc22cc7986736e873843b0a3e1d1f1e879e4795a93e4128c10b0435f235f91afe8d66035a035ac0d740d8f06b90362da124ed5876b2ee3a0a6809d3073301ce1cdbc1001169e061e3eeb35ec063b2ee0c18fe8d5346ab219700cbc0d4e034c0d7ad2894100116cc85a0060f8120014660a5a5db2818d11a9c8d4f432e032e8196e0cff0697034dc19a40d0b068f83568192eb16b030082dd939168c3f04658102915246162180e10a74d3d3292876b03ba81d56872c476da3b7945aa0a1e04e9b9598340a341976a6341e1a4e8d2a4695a19700cbc0cbe06970354c0d500d4773910b4f16bf040044158541877703dc80f580f9a072903dcc1f3c07d01ceb228783b14ea0c74883a4a02410ece41ddce93616ccbb2445df89398179405e005e301db01ef407be03d70127816ec8d2e434c219700cbc0681069381ab01aace9aa752c076c07bd01ef80f5c0f5b024f0a80c0f748b5b02c00c57915e40af316e523dd913a622e41292093e475fc8a0a0507014200eb88f3343c822518216086be46bfa35981ad60d8f06c581bc845e2b135165f0b66463b2ebd10d428d46432e019781a5c0d53035426dc863b2ebb90c7805a0060f8962031a4ebb1143c1d7216cc8c765d5c0ea6975443adc46a721aa10cb8065e06970341816ec8be6030321950d5642d9d18ec86344633ae9b50c24061118b6830f8194c0d2e4697a1e410c0c8f33432e032e829828681066d033ac14b484d4187c03c3912ee052204cda12c012be0b864817a2ec81acc1e6b035f33fb85b3a1748170cbab31af58c6785b3a31d91a9c86a8432e019781aa60d06063fae97518760b9b1ccd2e92c1336851e10cf0f0e85b32354d1aac865c032f035380d30313f0c690c76463fa6f656298354e15ec049e75270c9674d7255d4abf0c765d13a952d093c0d124689a19700cbc0d530695035180b6485b143042192989e42d9918ec8b7205b9830481826060a060b0305c18f6072603a883dbc0f9c0b6a05b7031e81f3e8f7b457b02f28093c8ea20ed80f5b739105f421eb27844579815e85b948c0707bb21ee913a625241172093e474ba8a0a74af1a561132093ec1e1c8f3353668790863b22868142c07904799ae3b818fe8610051782d1c64bc3df915ece8d64ad831da0ee007b207bbae89c7cd410010810e8e60800880e74793a3d1d1f0303d168c5e32746831da4ae85e0a101e071e5d138e528200220481d24ba270ea90f7274013a30465381944255c16c62f2231da4a2e690e18ee8c8f54011ab885b3a2ed9d1443549ce44176842742bd98d44e871109e39f91d100e87d15ee5d52127c5d520eb89ff050923a089d06224f815ee39f80749071f1177e3a120eb90cba066931d39935a0468d1e281e11b24914933ed052438433a0916e50e7e0733c274dd03ce7e0ea94e7fd0af40bea024f094085406b25f64cb39f81efd39f7457987549169c315e4ff49a6e857b0e75dcf7ce7b873e2b9ef07bf21ee94af63dda73de39ea73cf0af662bd0bbf1cf422bc873ae07ba457d0f769cec03df90eb887ba47bb225184a483969127c842c149f6226403c823ccd1416049e56050af6107a9a6e854f8c9d515e40af302bd02bdc6522049e736f2da118ff040045fb05e9d4ab8842011370b66463b29449214e06345cde831fd1876065105bb22e3830342d9918ec8c1e064902dd91754181a73188bbf05eb842d549c006f646f7237bd0df08d66035a035ac1ade06c406bb036481adc398e039a239a91ce4b9954507014201cbe8e575ccc0e5e852d2135026f4c69cd56428fd689468f045e2a4b36a090c765cc8a18f00be8ce9a18ecb015182735ed84e984e4d7d5c31d96850390344e9810e872aeb4211cac81e2172c2396904cf212d072ee85161cbc2d7ac0c24360012dc0c669cb107c8863b21e4966ca0f36451d0e5880f90b894461f0188018fe9bd946a9a2f198a6436990da88d6606b581ac81b1e0d7f63911fec1d77395c03c92cd941e6c8a0e72b70508075da53883e44100568302d9e1efeb9475ca801e450a100eba4a7107c49ca581e69141c0eba507187c48200a932c49809393727b04015c9301e6949961393129e83c3d726607915260236990da8b3fa46b3035ac0d640d7f022f222ed106491a20a2c0c765c938d80018fe8d5346ab219700cbc0d4e034c09449c8d4d7adc8d4e46d0a2c391903e221884634e0a5a5827a14780bc00bc637b3391803e227fb075d418847224865c06a70319d0bc0e28618ec866c06970354c1abc25124853831fd609e0b4f1c532e25148fc3801046f8973839a239a92ea235e41bf80397d71500e5e5c5f031d91caeb8ed07392184818cc8d4e4354219700cbc0d53068326e6828f1a8f8200a2cb840f030ea5c6e22a58152e35ff02ae237291b9e8d6606b781ac80da20dab137384128200a2d9d156e8dca46e5a37391b9e8d66035a01ad81ade06f6070781b400d8c070606d5845ac08fc863a4639ae30d16ee05d0100c389c8200a2d9d170c8bbb117504ce861d01884188e0c46073926f65170e0e5745970e2b8156e8dce4bf221ad80cb4070618e70b67454b02a5c170cb5ff094b86f69c51a838c72bc33bc19f404ea09f50e724587b8879c4f22f180a3c6f664a24a8b51a5d35ff02ad237291b9e8d6606b781b441b564b0e7114865c06a7094491a5e8d32465d032f819f60cf271110cef067d013a84f9c2d9d0c4205801c1e8e1b070ec84b017c5a2e190dec8d6606d3026790978072e451d0e1a5c05c100516ce899f46d3235980dec0b8645430cf79102ce19e64e0b82f451d017807002319e16ce8b5b06c30363c0da20db3037b038180e1812c3427602e1918b40da746d5236ad0d6806b606b7836dc1ba406f40363037981b9e055a42ae22cc911a61a3c04f5227b908f88a67052d828d80a34244642e7011e11696359e15a70b6742e902ddc152c38191c178267d1b4c8dab46b3035bc705c8dcf0543855a9c05b2708200a1ac81b1e0db30209213b012fc04ce46d3a36a96cc486b4035b068f01b6e070203630dfdc13d489ee451b0c37863ba257c7016072e593802fec12f4099e46d3235981c0c1e6152eaa32bc316428e8700225124633a34bd178c0602065d06f651abec58618ec8d4e4354219700cbc0d2e06a9835781a8c10a75b4508ff472ba807911e6046812b52115048dc2d9d16b636025b750dd6512ee097b03972d7fc5f16378607392df451b4c8daa46d5ad4d067bc8d66035b035bc0dec0de606e782e190ab4855c42a502cc911b40c3667ab0401447fa2d9d49808a6b02990de980ab48dca46e5a37391acc06b4035b01ac81b1e06ec06ef81bd81b6e06c606f301049170cb796057f0dea16f64af8d44770235c48dcdeb94932244642d50591847fa27ad13de84fe046b870882c8cde3c403c395e08028b6742a50de511acc06b2037b01049170c8b8709798395d6bac88d3051f8d350decc2368186ccfca1b940de302ae2de3d1656395e16b60b325af58d8b10bc035d64633ac0540a4cc072080288ff463ba2ffc16b634c012602160014d60536052f014c8688834a0420921bd91bdc8def46b301ad01ad606b806db037280dd00de7037f0d28969220d9b070d036481c24055a42ae231ac185c0c8f59d2817d85f1a083744490246d1696cf866e72b4c00c2f82679099c85800535814d814bc053217c5ad11069408a97058781bd91bdc8def46b301ad01ad60d9606e501c100e140d76036f037ac1b240ab75a61231ada50c2d9d18ee8b5b1b86a12c05f16b6f905c322a5c0dec8dee46f7a1be11acc06b406b5835bc0d880d9606d3036d81b940de30385035d80dbc0d920709035b8133c855a455ba29ac0a6c0a5e0299015080a0885015abb82cc918a604f21a538c8f85b3a2d6c099c8da646d5236ad6a680d66035b035bc0dec0de606e782e19150c055a42ae2152816648c3667dd0b6745ad812c05f168b86454b823bc11ce06f646b3037281bc6055a455ba15085994100511fe8b6745ad8174816ee0a96025f0d8501ce4b6a802ad237291b968dcf46b301ad01ade06b2035d0363c1b760dd306f5037d867d08d9706d58ceac146c099e4267229ac0a6c0a5e04af810496d7088ef0423823ac16b4091b42bc215d916940bb702812d28413c6daa611fe8b6745ad821390a088501422a018a8176e04f204f18246d16b40aeb45a50d4d52b3c100511fe854205438d9311acc06b2035d0363c1b760dd303760377c1bd406f606fb0cfa108248afe19d5828d86cec084e422a0246d16943687452f093ed6a68366243150d854c39c2d9d16b605045b1381405176e0b5a0575a2b2c0acc367b5a9a366284cf2133914d60536027936518200a23fd16ce8b5b04778239c108e08eb05ad0246d0af0857645a502edc159605661b310267914bc365b0a050b5b06d5236ad0d6c0d6f06f30373dafec29ac0a6c365346d3a1ad01b2e314744f312af82672d28413c60c9f4497a385d1ade1b3208028d9606d3037281bc6185f04cf21339156e872e4535829780a64362c43150d89d11de08ee02c70104948e48d67435a035ec0dbc06ea0455814090aec89e3056501598497c31d916b60b325aeb228fdaf4410050c540504436f236f91b7e86b4035b035bc1ace0dda035e01bf01bc40412457f02139177c8aea0b2334c004cf2160014d60536052f014c8688834a0437b237b91bde8d66035a035ac0e080df707093433872f2d7f072bc2d3d3de4100569e22d9e16642ade6bf28a6b12659a3c863b2d7941ce486121af5831991a9c86a8432e019781aa60d2a063fa2d3d0d0431d90c3c0c3f063fa6f65178cc13a165cc7be149c0e575aed039790a100a0b07392397d165c207863df35d6072fa2838494239ca16ce8c7745ad897e01ce4b5340c2f893016a4e072e4535814d814bc05321ac7a1ac91ace8d6a46b7235980d680d6b06b7835e80d880d9606db037280dd00de706f901c280dbc0df7070d038480df0359d05c322a180960055a42ae2133913de89eb42e8a2a5c165604fe0469811a017d61b3344498ce70647c2d5d9ccc31dd152c04be19d581569156e84ce4647a2a1c6b22047c5a30a67f84798278c280c10056ac68d660362036d81b943577454b012f80ab48ab7426722a1c082488e7023e2278c0a0286de46df21ad00d6c06c8035e24b385b3ad5c86a08047c48bdaf1b8200a2d9d11a604680209299fc152e097b02ad21339150c09e305c321405487037ba08028b67435d0363c1b760dd306f501bd81bec355205c322e1c096012f302672d36d12f66496080288ff45b3a2d6c16ee0a96025f0ceac67d084ce44af8104911ce050144272141113c60454031502edc08f8891b45ad0362916940aeb435a0c51d1b2e0acf125f0da646d3a36a94bbc8d66035a01ad80d6406ba06c7835c80d8c1a3c6847040145b3a2d6c30be24c04397229ac14bc34f602672257c096004f4027902c3c69f48a961a83211c811ce041246b3a1ad01af606de0375037ac1bee08ab1a50aceac176e0b5a0af1047c4bda8501837b237bd0df08d6606b5835bc0d7006c406c9035b9a1142d9d5f168b864473a4dc8200a2d9d097c097b1a77a2a1c150c451e08028b6745ad8d34c170c8b87061b030cc0b9c12f31a6da234c08d004124359235981af406e806f38224d8b1c2d9969a81bd945bb21878169e17471a5f05e05f7b06f646f7237bd0df08d66035a035ac1ade06b80362037281aec0d9206b7092e80ab8a4b308f9040145adb4b485b3a36991b4e8daa59b9a35980d6806b6032d01bd81bec0e0f690f0c6f59cc21898694404ce57c5a2a5c0ab4b4a70280a211c11d60b5a628b08ff44f1827f8109c845468c504cc66fb1e5e099d0b675a482383d0e108d66035a01c100dbc349105c3212f8189e04ce4281213c8637c18619c6c2d9d690a8dca46e5a37391acc06b4035b037d81be60706686d040145b3a31dd68bc0b86454b012f8189e055a426722a1c0824b4714617013c8191e850259d5a36f90d6c1bf211fe8c6f4382238291acc06b406c7836ec67d08d97070b014090a0889e304758246d1694092f42b40c9f863ba2a180c3004b002672cdf51acc0d8f03860d128685e85d1470522fac0d680c8f59c5a37480de80626674b0df3437d21ad00d6c0e0a036e337b85b3a1ac91ace8d6a46b7235980d680d6b06b7837c80e080df7070901be068660b864543342f9a188c77929d8c7f99d58313d293431dd0c3004b00637a17450c4c0beb191f0c76431e019200be8cd6245e2a4b3125d047c8ecca4e4d1b1e8d9246b3035ac1b4c0d6a06f79a569292093e445c8341144cf22a1c150c468208028b675292093e445c8099f5a0381569152c0a972eaf06e6515ba35ac09440d7f4d570dca46e7a35981ade06b2037b036ad27dc274ceb3c1b5167bc8d6b06bf811791176888e045317a584f7acf551b6e956e674f0dab59ef235bc11b40dcf19d3b3d585b3a31dd0dec0df6070782e196756323e15a68b570573893a8200a36991b568d6606b781ac81b9e0412454b855a8200acf051b4c8da746d5a35980d680d6f035901bb01ae406ee06f98373c15fe0b0e42e8a156915a40a973dbf04015260213390a64097b04f7a36d90db88dba46b301ad81ade06b20376035cc0df40dde020922bfc106e85d145690b0e854b02fe8097c0c52177d059243d90a3265790401447fa2d6c0ab48a9702092235c0830091b45a582d5c0ad48ae619650b67463ba1c1018de8c4f03130323d1c248d6b06f782e190960cdfa243e31be16ce8c7747078323d0c4c0c6f470521ad01b6e09ef42580257c64e42e1a099c8db60382027ad09fc31be1bdc8def435a035ac1c340e1258410b67463ba36991acc06f606fb0383c191e8626112121860170c8a9605fd2f2e92658930127260da6436a235981ad606b206bfa6d186138c75109e0a4f01ab71751198b8cca908008b6642d00cce40e688e6a473922cb841e8207818752397911940a2f06138325d0d588d5b432e0197819de0cf6034301a400b0cb1da4417817282a0c274c29c4094603e221f21636690b0516e093e445c824f61132028c80f2cb31b1e7d0eba475da395d0ec489d318b408b7049f222e40757a93ec44c80a3203ac23ac9141631d4451d04b446ad4cad1660e0ebb472ba274c45b824f911720695849f622640757a28c80eb0b2b619610eb29975a251865940c1f02d0028c86578a58812c021420141c06ac46ad2356d0f248f36432e032e80cbc2fd1469701a500d2008ca085382d7d0b088b120c630c1f02d0028c86578a58812c0264700a100a0e0356235691ab68e5e472fa19701974065e0697034fc0d280690085382d7d0c62860642d3030e816240c3f05f7817f13cba32930b0909d3116e093e445c82264127d828c8656ccaf20c200a3a03108296918cc92ac1a0d0c1f02d00ca494b1006ac4c6c063482840283878d43ae90e688946060f8168016cc8a3212c409601323806ac46ad2356d0cb80cba032f034b81a7e069403480429c16be90bc4318a181916240508050702ea80bf8858443c8a1e691194bf26183e4bd2080088bf0230011840e94872a474ba8b5813a6043a127c88b904a48099f44cf2899034ac24fb04a9812d00e848e7e43a02145814740a0b04eda43c44f94c6a4093c326c64950bfa4bab1814306709d30274072e851fb1618b78867492dbac97c37aec99e16cc85c4649b32654300252985b3288e0181c9a430e21a2e2d8bc42d9918ec863c02d102f9c2f3205b2511c0690c1a4e8694432e032e80d140d2e03460157816ec8b8b0ac30bf64a530a3262d704005902222fc08c00462040302028120e074a4cc30c83c62928e7358f201ca9646a07544853a1a610cbc0d564abf0c76507a081e00e80a5c242d00c3c464468d27590a019701d2e8d5318f7831fd0e848b4f06231b958aec078ed1d2e8d5343552c7bc0cb80cba03a1219880d0206640217022bd4d9a227a18ec8d2758f12197016a45e526416075458af27578853c2cb8739c34791a3e865c065d0354c0d2878ee638e71f21b948dcf46b3035bc0d6406f606d59a568693a34ad0d2c865c065f01980198e066603420686114760a3a044325cb92ef06cbc4862047e48b58239c63ce8a5e633d24cb04cf212f926dc274c128c9b9216cc8d274d13a19700c0005c4034502aecba2c277d4b8a13c2141627de0800882b0417045882d03162823302219359c349d0d288d2b432e032e8197c0cb70669019998dc44e4d368c4b7d3abc0d27434a2429c4a041eea032e032e841e68cef06a98357819a4067a636b17e54b4e81684cc6481103fa27eaa0f889f760f190dca46e7235980d6c0e0f0383045ad3bc4185027842efd4a642f298af41a051a0c865c032f034b80d50944a167e044405f512be82be0c65d152c0c4f025f02add252c69260802920a126da10491b1e8a87252f08ff448da90dc08e4224b4871047c863b2c5f047e68b36059b8428549da8d274695a1970197c069206a389270607c226c27042f9837ae18220e34072438f912df459f8349d0d28865c065d01a280d18055e0ac315d84545a50885b32c58063b41680e58c24f861e2c3d24a4822e4127ca5b284e9827483bc42d2c2b64309d2c042d3c655c194417546f6618ecb14d42cd02cd8166e0b5e4693a1a511a56865c065d032f80d240d2e068f8351c09cc927e093cc52a0cb8061137f90482394d14df1720b142863ba1c212b0c2ffc0dd4070044a306a10607a78e8e27c18445bb431dd190e97a218ec8c7f46538303d14ac252025bf0c1f18ff08ea057d042c10d7c8d7e46bfa35980d680d6b06c78383c1b6e0d8b03790936808f88468168627748507a44985b3231d9621605b242d8a700c6222865c0350835380c108c0f4633a18d119240baa05c723d4863b234b81aa60c7f464984b4ce51c31d91a4e8d2b513d01970197c0d2e06a98351d132c1aa031a48600bf7cc3f1179617ef477f1d5e8e3e242851dfc8a12602b0400426f226fd084012ea0800843c043d08ae8665219990cb80cbe06a9834acf1dc7578bf7c100511fc95df436221b19150e0d66035b01ac81b9c0412454b8ab7820022d9918ec8abe02bd0c2e516e40b73060981828182c0c7b031f01c980ea23050059f839bd127c09cf08a42349d0d288d2b432e032e8197c0cb703490347c0ccc0b06453f810294b8e1ae8441f0b1a824f0c294615030b403d6308d9846a1da022908d274695a1970197c0d2e06a38429c20be89cf614f0f3f611b048218283080863b22cd8166e077003d9042851f348d274695a1970197c069206970351c214e309144e70273c1dfcafd11cd706084607a17c8493893b660a030820729039c91ee409cf059f82fa808881a43095f12df98360c1e00e5811484693a19701a5c10a712dba295980ac100116cc89cf18312129012961148434a232e819cec1b614248ada17d466f208008b664539014e80e648b3f02d921a511974068c256530554853a34b90d30865c032f0349c1aac049e182b01cd115ee9e120af45e0a60a20734449f02bdce3e415e981c4bf45823c1499812c354d1aac865c032f035380d3042f2093c533209cc3037078321f111ddc0f7207cf815e828ea30384bf7a1a610cbc0d56024f1e3b824f25b798190100116ccaffa17ed302a85b3231d91826060a07c321e050af40bea34812fff18098bff90a4c0a4e063b2c054603806344633a1844183e0ca6061f9bd986a72353d0cb80cba06a9835680b42bf3a1a4ea4a61a5517ef45e585fe11a5c86984715815e817d4065c032f0bff92bae0668068b834580a4c185902af02d18088c98e20a5004e617fd012785fb8bfbe08008b664252025281db68ec642bd02fa814240bcb132f060897ef05fe01df68a1212541aac8200a31dd16b604125333a1144152e0576432c0b5a847fa22dd255e8ae20af424cc5407040045b3229c80a740f5e477ba15e817d40bcb02231c318aeb92df8200a23fd13a6bee218ec8b5f45a7831fd0be869e216ccaf6116ed0c764979a31fd25dabd860d7c0db6112b90b0854384db115ce156a080288ff57cca274c5f5624c04f230932c1b4c86d4423e235981ad60472047381ac81afe251412370401447fa8b54216a8f7f437b237bd0df08d6606b5835bc0d7c0d9206b7022ed08bc845104531180839a230fc5f128d66035c01b101b4c0db6023e2239c5f162f271260214c978dc100522ae2d9e11fe8b6743590363c0dec0b86485a82a1809602f74023e211c84974891b46b9235cd0a3406b4035b0369c0db8bc6e1b1486c64f2321ad00d6c053206db836a81b9c09ef4267215690c1c04b40545018c50bb08d4e432e0d37863b22e1c17cc060645f782fd85d2a0c7f46a9a1aa91aac865c065d019780cc40ce6068f035380cc20cbb05b3a18440c628c3a179cabaf05e34077e477da23f90d8886c646b301ad80d6406f61774a3738170c8bb62fdb0b67439a239a91cb6af2d46b301bd81bec0b86485a82a58097c2efa0d7006c406d3036d808f8af20485aa37bd0df08d6b06b7836481adc92ea498085320247099fd12be25f7099d08ff45b3abaf00efc8efb578602e190dec8def46b3035ac0d880d92098a047c85b3a2a585db88aae05db0bba51acc06b8035f01b101b2c0d9f0858211f10a6408de02390239c247208b742250bb0908008826041ba102910be095304d7a26cd136c091e0423216840b1416121b1e0dbb1772011f108e4bafa11fe8d8b46b5835fc21608a5e02470797c282410055d9e047c436221b191acc06b60359037d81b9c0bbe42ad213089bac11c811ce1239175f235980d7c0d9606cf837282160855a429902a1c4cfe89660957a2d28a07423fd1b1e4ad213a62eb007bfa8b543c8c24c0423e21b5108e408e706b5848e48a0c10055d3c86f646f7a1be14a480d6606b5835bc0d7c0d9206b7022ed08bc8451045301049111c5e9616ce8b86485a812f8152c24c045df236991acc37da16cc8c1e16d0a16801ab48d5b4357296201974065e065f018c50d280690033a02d7d16240b0642c221728123c26ce12ae0be604c9a1819136c26be0be8181a0c5c2e68443b81c400e3407241736038f9165c1c7c457b83879128c23b94b130af613e00b9484bf47e2e16cc8c7652fc0b8a85c7e8af616fa8b911144e0e320743812105c922e520509829690d028d07432e032f81a5c0d475c970b66433f233f90cb8065e0697035180c10a4a0181f24fd52722215c085804c622c914df097ca1a850cb80d533c770f4607bb83a480e3c2e2b422b071f115e40af302bd03dd90f74aba9429b029780a6409d3077d2b3845b5e296a5b94b85214dc0a6604a3068f11b1e8d924365235981ad60d6f06db01bf80e08070a06f78384c5b942de8170503ddc1d24071e0733a97e82bd812f94e24229691a8c957b032f033f8509cb7d45bb225fa097ca29691a8c86a4432f0198019fc0cce0509ab7e04f808e9743952225c0858867e0800843c0970870e872303a6821428d27469521a590cb8065e0330032dc19fc068412819f8b863b2289c1c640e87039823d1922e8112108bd219700cfc06810c402284d0858909e29be2dd643242dc885b3a31dd191e862616e702e1917f424dd3cbb0b67430c027bd173631be15ec0af71ccf0b67463b231dd17fe14df097ca16c90b6286a1459f016980cb80d53063fa1940191e8c2e064fa27bd173c0b8645f72313c0c70847a483b0c764340a1a091a0e865c065d032f81a5c0d5306af035681a8e2da116890c7f947d0b668293028fc147c0400463b2b60c5a148c7f46a9a1aa91aac865c065d0197819b606a10332033ac197608cb0205225ac34fa899644ab89af025e609be44d3860685b3216800be82d5b432e034b8091c2d630303235191a8e991c432f032f80c1c0c26066f034ac16ec8b5f425b016981326895304f7a36d91b6e8d66035a0363c38248d7e278f0b6645f9826e809b80b7644ab826bd23a2264e19b60d27035081ab016be8606464ba16981374060e04c9a254c13de8db646b30383c0e18b0821194046804698b4305a4485261685216800be82d33432e033981a4e06a105afa18190b4c04dc0e09226c91acc0441035f08b7820021005196e2d29422082228116e840a435f21070aecc9acd19a48cd3465d032f80d44067427b70b66463b2a2d10cb80d2e06a9835780a300a5a43412341d19740cbe06ad0351c51f68b6645a782fd819568606431110af822882298d99c100118ec8526051f831fd1aa68d56432e019780cd00cdb0685034781a940cbb02d089acd1114040a4d3ea255d27bc31fd16ec8bf605f30606851d025a859ca865c065b833bc19f404ea1424a33790cbc0d0635590cdb034081a845220264e149c0a520507814180f208f33560ca363d0d908d924365235980d680d6b06b781af80d880db603740379c0dfc0704070d035a81bde0e13165a211040890088f133f811f111940c765359ab0090cd08cd242d302d3c0cb80cba06a981a88584031fe0800840145b3231d917fe0b5b045ba112808a208a60d998104908f888fe441301658394e848e02d08b22d0cb80cb70675034b81aa6040a44b5813810c020bf605f9831fd16ec8648061302e1c169605f60c8e02b5d0ae8b0820800840145b322d9d18ec8c77466d833981a4e06a105afa1698169e2c20063fa1aa91aac8cba032f033ac0d4c0cbb0205225ac09c08bef030082fcc25e6862405c38255c170c84ca44d9a313c107c091e065901f691f4e8c8f47ff83ef9185c0ffe03f0a13d913de8c6f47fd03f1913f6083602ed03fdc0fa887d647f901f911fdc0fcb47e7a3f491fac8fda47ef21fc11fc68fe647f5a3fbd58600faf464d81f611fe68ff603fe21fe00ffc07f607d9a1fd0172407f207d5a3f881fa68fdf03f707ec85b323fa81fce87f203fb23f880ff08fdf03fd21fb80ff887ec03ff03f4c1f668b921f570c774324017d0191e8606431302fbc6594123811fe891b424c0229808e42c104707ab0343844aff90d648d6746b301ad00d7c06c406cd822dd08f8893a4220823280b4c05a11359a2d7d4af4334a08028b67463baaf4408f886c446c52362d1b1c8d66035a035ac1ade224b4368036dc1c2c0d7f07070169816ae08b74647a223c185c0412427b227bd0838109e04b3231bd173c0c3a027f0327d4ad48b3e054502d7d1a4e865c066781a4808e02c6e08008401463b2232811a60412420e0aed91acc06be045ba11040b4226b355d9a19a119a68b4f032e032f8196e0d53033a0102918fe895602fa09b39125a16980b42040045afa349d0d28865c065d032dc19a4040a44450927927c88b7045c810b0435f235f91afe86c046b301ad01ad606b606c30363c1b3406d1036b01b601b660e0f03610365c0da00db706e90362c1b8c04d108b58ab990b2c059415be2ae040f208a0f050583be91e6699f644c92b4c0799a14181df499f64dd108ff463baac081df4ab3b44ed0ad301e6684ec15ac0246d114c2b6245158296c146c0c8f45ab824e9372808de14f183c391474096a14318a5a8537a147050048524061703c3913d6896a04a984b68d564100511fe8b674487811a00a34047c427b227a908f085d0040b0966847fa31dd5684091b4234011200a3412af4537a2d29172c31dd114c04720523024e914de8b5745bb08ff43c82275c0a2c2ad502550a2a41e66a83d052d2147014deab2815928246d561e84720447811b823e4349d0d28a83a1a550401447fa31d918ee8a5b0495828dc08f88c8f4473819400c4c0412463fa20980b4005f4131b82d7d0c0c85a605f79c208200a23fd18ee891b4239029183902847c4537a11b90c9c0c9e020d056c863b267d82552899e4eb80899012a62330078723ccd0f208a3a028b068610d0286824342219701974066006a9819e80d2c046602d0813c116be8c27456b0401500f08bc408fc88fe43c823ccd14162ada077d267d821824aa6131422f1100f03ccd55241e4209f02a0313e00aae8559aaaca47c7a2bcce3e43dd915e617d34d552a711561871f115e40af307bfa917156042cb838f88af31d772a02422f29aac165c26700447a676856d0aa481f0e07ba457d89e34548e8f0f428e0229c54e2040145b3a22ed0d7c8d7f46b3035ac0da206d6036c01bd81c0c0e0f03730382c09a204e144e3a41d422d629e34260810980bfc253a05c32316c0ab48b9f18df0afa153921ef953d804d1025509e34548e8f17428e0229c53dc86be46b301b6009c284b404c9a4b6819b6866e432e032e80ce00d530673aa65832e0197819cc0681033883559532ca97d109e2454466da19b919bc865c065d019780ce00d5306738341818ec84aa13c68686109a0051e4ab322dc0858293e40d7c8d7e46bfa1b011acc06b406b581ad80da206d6036c0383c0d840d8b03730371822d604d11522829bd0a380516141e9a1885b3a296c547e9075122aa9b75505c100518ee875c53c683c392f0e29e344e3a8959102c05fe04250323d08fc847c451b81658237414d00a5c050e0286014401d7e0758475923adc0ec22a03075d2a8090d7c8d7f46b3035ac0d6406d1036b01b600dec06e613e001d7143c40b67454f815f820ea245c4e3e22bcc1d7684d113c683abd2f4029e344e3a2a5c17f61b230ab5057a4b6f0abe14fc81d7115ec24fd5281a213c4c1610b01d770a9f02bf012a84f1a0eaf54f703aed15e626aa531c894f13544406d4f5c93fa0dac8dae46b3035ac0d7c0d6a0d30901b82ff0c8f8219247294f0a25692a3a271d17f6261e132c89974255244c8200a2d9d0822094e04a7812a012a40e77076983b5c1dc60ee7077581dd81034040e05bf0a7190eac8b2e076d212793e04a420520829b145050295c141e050603ab21d991d9ea7cf072d29efc4fa027ef13eda35980d880704023f280c94874a6bc5096396a11fe875642880a54c529a0edf424f09efc531c890f13e0071f11db4857a03b7211204d569bd4435f235fd12560d6606b58a2811b0c0d8b03730382c0a60047e5136831cd13fe11e252e227c2447fa2be84ffa27c0076d2a3f84f4e0eca54a5a147052fc295b13352a42845dc27684fde09eb4767a30b812d4280246b301b105244847e466da2379431428ac14ce0a5b13e003b6938f88afb02bd08adc0edc9c49142fa2768146c295d46b301b100e0808fe44f3863a93ed8a1d0767c35f91afe86b406b581b081b1608fe42c0046e852f014c813a40eca54a583b7d15e6049e38f90ada14a381db90af48b7a15f4048e024f09efc4f800eda53d388ab0525a8d660362036d80e08266a5491211f913d689da066da2378185c065c148703b3d1474096a50c30c77470309f6c1d9ea78d03b32146050e8864006170316d11dc1b101b6c07041335211f913d689da046f030b8521c0ecf451d025a850c28993432e01a040d420a5a451928f5847fa31dd4ef4047234c70d6604531a4a82c00a4150a201d5a5200893b13e783969128c1d5a4ff428f20ead09d21476a45988d9c31fd0b4005f403032325d17e6621612ae09ab0979860694290a15c50960e5a424f28eb847fa363c8b6c9f001db4a8960247071f115e40af3076faa34c4ffa285f44f5a27a90c6c0a6f4370a1b891b8c8d6606b581ad81b1e0d8b03601c3284e903b29517e8d6613ed83b3d4f1a096a051d0146014b486814683219700cbc0cb70677833e819bc04ea509306c41335211f913b427ee046f03b3d12d40a3a1430a19700d026ab219b60cf303408264d09e08a5a425b01850184e0a3f37b3040046a9a355944ba865c032f0233819b60cbb386f1c7c42bd01db94d5686be4360235980d6c0e0f06e3116e847fa28ac0a640a671447224ac125c1bd44f851c7c457983b7d50be89da13f7028d81d9ea87446b301af80d88070408d9811f911fc8eca446f0279c12d40a3a031c2296918740681487289f7847fa31dd1b1e0d9a036c0383c1236a7b70647a22981d948b5704b5028e812748a5a446f01a050cb80cef067d250183b3299a91acc06d813ed89edc1d9ea78d1d95084f142603969127c0af7484f051c052d8297850960e5a5425212793dfc24f93e7c1279421c1001132c9a9304f92701c1076992a4f80283153e801d990a2c0a5a4340a1a091a0c865c065d01978196e067006778339c0cf40cde4f9d08ff4e3e22bc815e60edf5412099a91acc0d8f048da2298126e1607117727d7047fa3b6938f88af2057983b7d4ffa09ea44f5a30b818d4280246b301af80d8808bb48d9811f9126c10644364236490d680d6b06c381b800de00ddb023c2292d15fc054a02d50b1e847fa31dd1b1e0e0f0e13091b847fa36d9386c36de14ae0a0f028301d590ecc8ecf53e7839694f7e27d013f72296d3ebc23fd18eea7db46b301b101b6c047e42390246d0d9086ca435a035bc0dbc0e130281231a80c4c22dd13d708ff46c7836ec4d30246e11fe8a46121ba246d185c0d8f4e2609eb82342630857ba5f48200212a813269a7d04cba102908280827136c226b913ac896a09a1076e42bd1c7c857b259e8427821cc49fa3b6a17ec0a3f052d232ad309c1a06114e895a1d9488a7112b21b611acc06be1362222e9109e0441025501458132e8cdb4965066e847fa25180a2008730cd1871250ecc8dca437323739141e0d6606b581ad81b1e0d7f036309dd908fc88fe44e9023481d94891b423903b3d1474096a25bd09d34c390d2e434c219700cbc0d2706ab031d93dba7fa615ec05e603bd01e041d8c0efe43390f7b457b23cf865981898639c9d5031d49959344c9aad15bc9b0d3aec23fd117686be46b30363c3844892e16ce8c7745bf817000b8205ee05ef02f7c0be00e4a072581d401dcc07a805bd0190428da95e61236844802d2022dd125e845102360412857da53a8d108c76830b257f875b266d0093c9d3e17d469f24e980f724f0d92df863b22cb84e6c8a6e0d1e2363d1acc0704031d231cd0c1c0c3a096fa349d0d28865c065d01a481aa60d1f0f152755458344b7d0d288cba068f81684160e8b06446501838cd0c2f3938ac34fa153e05e6127323bdd143e049e027307ba84e3c884f12862344949d2344e18ec92df4693a1a511a54865c065d01978199e066c067501a481aa60cd706ad033181a26250c442d29c0818fe85f4051901680192e8c2704af022184d9c31d9169e0b16458ba30e80ca20c4606530237849548798425d024c809c0250f1e170bea0bc121a511974068c05a305618340a1a110cb80660034b1ed9927a92a9841992c38d0c2147863fc15f8a70431d937ae06084607a17d00bf4957a20ea5fc218ce863443088307d294412a84edc23fd15f410b0532ea243c08909aca458e100614743b3a0be80a3213650a3a34310401447fa1120111e091b420922918113e24ea15f446ca080288ff44878229816ac224b514908b792bc04008200a1bd90df08d6606b7837281adc137515670518295d045e46bfa35ac1b1608fe423f211d12d341120bd14182117cc9a7a0d4286a2432e032e80ce0068a0673813401576255834bd06084607a17d00bf40bf237b309d2236704720a03054a13290ab3857722e68875c2d9d4772116b055ba4174384e31ce0dec8d66037401bf92be41005387615da156f04014867042d5117686f842289bf483280b5a8473811c923941b110d8c8d66035b01ac80dec0dce48ab0401447fa58104cda0412486ca455922f26f8d4b2e70aa0d64a3e706b301b040d88046e11fd040143590374ca0b41ac920da8d66486704510aed107520bb1bf911fd12e3132708ff435f235fd1acc0d6b06c78362d325c15f8150e088f12c7845e847fa37291b9c8d66035b0363c0d8c169e1237040042052445c42dc23fd1b9486e646e7258111acc0d6b035b057881b1e0d7f0363022dd2994246e4c5497124a0e249e080086a146a3219700cbc0cb7066f1c37850d81468387823fa16ce8b9b05cd083784278909cff84100544da854a06e52373945568d66035b01ac80d8c0412446788fe8954a36990da88daa46b3035ac0d6c0d8f06bf81b1883342d9d0b840ea7039c21d851f1e89d34afd0cb7465da32fd0cb8065e033025e1865ba32ed197e865c032f019800d420d560699818214b6c303e0d0294dd1a0f0b2e47e509fb13d50e1e44a310049213a55ed196e8cbb432e019781a4e06a106ab0713c607c144014361e5a16ce8c7745ef02f7c0be00b7a0320a5d78350835581a665a0e1b4c8daa46b301ad80d640d8f036323e883e126f9c3e34100516ce86b2037b037d808248b86485a82a6c12fc2efa080088ae422c220e844f41001107688c21416275a109e242743c70b6642d921a5119740d0b068f82c1d0b088b920a8311671a3f1c0b1a9d25b122910b664e1c8c768362293bd1b8c67d8d2b42d9918ec8d274695a1970197c0d2e06a98351c0c109c39181f0401447fa117920da06be420923598119e692a4a068cb7465da955d0cb8065e06939cc4823892378693a34ad0cb80cbe06970354c1a8e5a0e1afe907615671d5e258b0bbf43c1054a12790ab38d9788fe863b235391a9e865c065d0354c1ab40c7f45191ee0861797e4850f02519197417d8569c9490cfb432e834a4918463bc20e844dc34ec0d420bce0c110c764693a34ad0cb80cbe06a98351c4ab631fe18fe8a3f35590401435901ae8d40431dd1b948dcb46b301ad01c1e0e16064f8c8f85879f71863fa4bf46a9c28fc26f4272c17ec303e18fe84e63ba10c76465ba32ed0cb8065e069381a841aac05b242d8a302d0c948ad608008b664539029cc2a8c359d1ad486b406b5836c81b5c928a18ee8646064702fa9128475c08d9c112845dc28fc52d410050a940b261136a91e848e88dca4251035983876251108bd040045b32129012940ec644e7099285f50c0e85bb230ec63fc323d185c31be0df0a2dc46b7835b9081431d91a4e8d2a432e019781aa606a8063fa1948633c31d92f048be747bb04124447045e88538c67844719f284e724fc8291025dc2f98617e08008b664539029cc2a944be869542d18123c2b1e1a7c2f3a252c1aca380e93f60b425e3209d427ca2af6049208b109d2488f0af602f3242784cf28cc04cfc1ac945b435aa1854722e201ea330133d0aca125f0a960ab506e64cc390b0832f0cf686b301bd8cfb42d990f6410a149598b76832e019781a547b661ee48bca1eb718805213a1a05355a701e216a9145348d0b0f0b3105a60b6310e308f9120a498308ff463ba2d6c14b60a4705230323d12368468023e213f011d404f6430d0b2f859f97638200a2d9d1b1e8d9246b3035ac1b4c0d6a06f7889804cfc6cbd178c2d9d133e899e4a60a12c0097c451a080288ff42390239c12368412444914c48200a23fd11a608f30234010491236897b022a24408200220ec23841a051a0c865c032f034b80d5042f209a21386165c83d217e642be181e8608524d8b668e418b668e439c84846b84128629818a9223435980db0271e16ce8b7b37e30401447fa2d9d14ee053c07afa3c7d0afc0ab346e5237391acc06b606c781b18d80c2d9917e60b7644ab87741136c132a0bf00c3b195705fa181f0a970af106be46bfa35981ad606f603731bf5915b88b0455bc1005202623fe08028d8f46c9235981ad606be06b5022ed08a2104a080286b206ef8104908e81642119e69ee191c8a0647c684f408dd08ff52281b70835f235fd1acc0d6b035901bd80dcc10752fdb099744cb225680958485220eaa3b946f7a2348cfc43c6912ae0956242904aa121f8997845388ba85b3a31dd0dec0e0f05c3230cc647c2a5c4274336d19bc865c032f034b81aa60d4625d706b40dbd08ff463ba2918148e698e0e0805360c710e124709a35ac1ade0d6a036523e8831c231c922d69c7d20eb040045b328f950948094a03b401dc047b8132a14b609fa09ed0b67463ba29b814be0a660d1e223dc1b1e86c846c921b291acc06b406b5835bc1b6c0704038501b781bde0e131200a31ac0c4c0c4f0647a2e1917d6327e16ce8c77428228fdc18de8618061702e19191e8bfa3cbb0b67463702ed8236227be090471f247ce14b1107a241d50dec8def46b3035ac0d880d920d1e22f186b7268a502441208120c71f20dec0e0f083a91818537068f12f0818e23816349e19b68cde432e019781aa60d2a06a3088d0607c2d9938860b764607a46d869742d9918ec8b7205b9830481826060a060b0305c18f60e4f03a883a981dd60f5607b783e5c0f9c0b6a05b7031e8476e8ea220ea887321c9040042d0855200b6486944695232e80cbc0d1f0689816111196040a497e237c82d3093a83c0a1d81143c23a244278532508ac8c34465aa38845358251834788e6f46c7a36491acc0d6b06d3035a81bde099f44cf2254c46600f2a428b08e241f3ea078459708bcc7bdc1420892c8c280c620f9f51a7083d01e54a37a44e9839bd2a9022f002d085e3020be6c2e46c00e6f4aa408bc046e208fe446506c2d167e6a420d88914305b3a1b110d8c8d8e4cd0235980d6c0d6f0707836a81c1c116b04cfa267938a031ce222a099f44cf2254c366c235207bda464c2fe00f3b47c32282c167e1ae309dd1aa90d0f03e1946883e3a165c1aab0d4a83ded1f0c8f8e4aa408bc01cde89d3085828b7045c806be4eb80267d133c8d66078b212d00d642264079da28e846600f2a428b0282c14b491a513e7040148d10b67857d94e0918788c280c620f9f51872100113a6231607bda16840b648d27434a234a90cb80cba032f032dc1a3e0d1302c222a9911966cc2165c1bd648be083d0133c8f2a48c9a2f284a305324737c8c241f3e86314e2b06a885eb867d90bd405e807bda1bd91bde86f846b3035ac1ade06c406cf836981b240d6e0d1e08bd913a68bd645de0e6f4a64a55211784282c79dc6f0c200c71102004100545d2201e047f267891066259e35561a9507c328b707c74291c647c36990da88d6606b58363c1afe5e86168c6ade146c323e0dec8def46b3035ac0d7c0d922f43057e0200a274c087410b5437b237bd0df08d6606b5835bc0d7c0d9206b704e4c08bc908c4585073e45eb8eaa822f2223c209423fd20ea86f646f7a35981ad606be06c906f3d114c246e452223fe1796264e169e31fe16cc8c76431e0147816a41a274fc681710c20c152811fe8b67463ba2ffc15f6226d46e521b991acc0d6b06c781bb01bbe0dff1144235fc12369393057f02d58114c0b1e445da2edc0cac8a0a111e6a121b9486e646b3035ac1b1e0d7f048da4e4ce174616476dc23fd1b1e0dd3048da2d58114c15e213a42ffa190e89fe12b6102a16ce85c002e08392c0ea07dca18ec8d274695234ad0cb8065e065f034b80d500d4708538319d0ca2303e15f683da1b948dcf46b3035bc0d6406f606d5a2648e518c7f8200a2d9d13a612a944cf212f812f65d5e1aa68d56432e0197819e606782f1b053213df09d209c304584493a332d1974334a17fc15e216ce85c002e08392d11cc1898637c23fd1b1e0d9a049d091b847fa363c1b76091b4523050486d3236a91acc06b6070781c1822d631be13d6985b18e50750410b0b66460722e9830447ba8f6dc31d90b6485b145a39519820021161433e8442041f840a90f222bdc4312879a0bc812c5469721a610cb8065e033401a041a140d1e069381ab01aac2219457b9d5e90f121ac91ace8d6a4bb60467540900d66035a035ac1b94070407038384822d6063a4c308183837e61d5e42d08100118ec8af202bd0301c43e60586453d8150515648826041705f5c124e8c5b45198194063fc31d90920091f064b8296918fe8caa16bf0af20579815e81cd4a0fa0e69041c082521e4457b92df8cb585d50757452c434c2395e093c219342f20179837fc8f7b07a303d6c1ef40eda07bb83d1c0ed812c5469721a610cb8065e033401a041a140d1e0693835580eb8851010dfa283c0f20a048107c0399d15ee83d6436c21b74517024980f2085b2502402bdd0d7c86b852d412400b648af70733a83e1409004660f2120f81ccf0c7650d0232a818fe8b4710d2883e01cce8af74231204803c827579184e057a391705a116bf0af7115f09771e670770425f0c764d37234b90d309fe9432e019781a4e0d563dbb218d077d21e041d8c210f457b218090c323ded422a8af629930d2b465f01998a3b485f442241754457b085fc34dc92fd1a5d0eb644390732820022bdc42ea880e0407810f00e3c9c2d34dd2171075583ad842361d7208008a1e10b4210201024090a048583a493abc69ba08008b6650a3a251c094804a6076903b980ed8985e45e501ac91ad48eee46b3035ac40900704070903b2d22d612df431d21a511a56860e065d032f80cf40666022c224780922277e425e212b428883b4c1e7e07a807a32617917941a6e46b521eb11a5c8d6b1024046750cb80e12078da1a0422d6188045058618479741ec81eee90a149599a6e909423b5c42363b6a42460f5b07bd0811935d04b7e08008b66508da29c814e612df42a9244a0695469b91a5c865c06650349c2d5211620ec0878144390e6f876323aad10e41cb21df48ef734dd210103df217981794078243e8231c90e088d660359061783b0c6994200c2a7c0ec2a0404a58a2f2c0d64987d0fa1054202a50ab28d3604018d1e201e82a50ab7824f1d5e90318b679071222f80e200e7703a203a381d360e9f03a901d511cf68e73474921d01330c0a1f05972087904c81c440ec4875603b083afc1d6e0ebe03ae23ab90e74075a038903ae90eb08a1f0ee78833d4090691a16cca0a7449d829ac39481eea0eaf04b7d1a4e8694432e032e8199e069206a98357819a40cd706858347c1a960d5a102207f443f7c200f0eb4861051cae8eaf42e2017180afc1d700ee801361344e0441075da229c22e48110093c200f02d8a7fa439481f874693a1a510cb80cba06a9835781ab475a6412c8510050f0f069043221dc1c3e0e27071981c701c8e0e4a072701c791ca48e2b4717a770810ec207840b120443fbd0b67463ba17b817bc0bdf02f802de80c820c8703e125c101cdc893e407d0b674537029ac34788d8f46c9235981ad60da60382037bc133e899e4639a714031d42d9d1dec0716078321e001de4a0584537068f11b1e8d924365235981ad60d6f0382037bd008480ac22d62017101102d9d0d880704100f218e91b2486ca430c030b81ad60d6f06f79ac986b52483100bc3d1c3a821eea093c1ca40eaf0759096fc1e0910ec1efa16ce8c7742f702f7817be05f0064702de80c820c8703e1280c03c041968185c18ea1ef4967842be01f192e825b961c1e8e124709a35981ad60d6f0362035a80d94807a1acc0d8f037b07fb8080288ff423f223f911a604682ab1084a099d0b674359235b91acc0d6f038201be038b418ea39481d5e3a09040145b3a38d81d1607a207a903d5c1e948f4747ad23bd90e628b2e04e9825180afc1087084e010490d648d6e46b3035bc1b4c0dca037c0267920ba1c3d156f17540cb58efa86c7235bce2e4274c354417f01eff0d2e432e0349cbc9c1ca01d4e0f8743c121ce10f7c87d044e997f0824f072903dd41d5e02d8a1a513fa20cba06690335c1a160d1f06a59f998693a1a510cb80cba03380354c1abc0d5a0eb484d083a801d051d54984b4362236391acc0d6f037b1c5c8f131d52820022d9918ec85b405d307335181c85f4063fa30a83f1a852602900147808e085a102010722d12bc091e135d0b66463b214583f140b7645d3030390be80c7f4fc6a29380a3c09d602d08119813b684d6124f0b66428c016843f140b7645d3030390be80c2a0e45a24781196459616cc8ba62de10a1314b50b6642e2017184d7c1d890eac0761075f83adc1d7c075c475721ce80eb40712072ba3ae91d5e9751050f8274c0afc7666162c858c42110a938e0d87c2831707ad1177e0bcb05e30178017941ed7024f0100118ec9ee44f9ea1020102408bf02300118408c4080604050575c214e85b142d9257601a5c8d2f45a78197019740c7f466b0339819e60681035081a201a4c06a002fa028c819260a93060722c690bf88c5f052d2277809b8095e3ba11ca40f7504b7d08008b66463b2349d0d288696432e032e80cc00cc7066781a481a7e0d5a034207c3514e60a76020307c5d169c05a805a7859e818fe851802fa0325d181c8c5e0318017f116348a5a451d0470863b278a9162e8c5f030f0188418fe84704519024cc52d4100116cc8c764f72a251c0948094b038a01cf01da40ed6077103b981dd4080b0763266ec3ba01dde063fa1d91169e04e80eb8012000a301edb04d7a1cb111340bea04a305ed01db690b01dbd0ce64673a1970197406943db31ee118ed0c76475583ad82bae7b7a0be8325e106e104a0b6285b245a793f5828c022184d7416c5391816ca109e1ec1075727b481d6c7b42127c17510eb9040045b327b110948094b03b6210e80e588518044301161259826ba16cc8b764a3c975485b327aec1df48ec6077b87ad8cb5c2d9910ec175447ad81db0127c147916ed0c76424f072900c108c0f42fa02fbc18fe8b4f030f02fd80b628d274695234ad0cb8065e065f01a481a5c06a80333078a825d68c6744a381c500e780ed2076b03b881dcc0eea03b22282814240a0e028403b191d9c8ecb4755a13a00a44097702c006a343cc28d660362036981bc61e6b0d1e079d1109e08720c2f21cb11ace88af435a011281b64139216ce8b5b0c2fa266d216a04b0059782e19176679960d908d93435a01ad81b640daf350f08fe423f2614008e46cce0dac06d8350f0472123704f20a050c7745370297c3c9868f211fe8c774535814d814bc1c2046b301b101b2c047c4957811c8123686c8436521ad01ade0e1a0709983c836221b191acc06b60359036a8a60c2d3c0c3c0c6742c6268646a74755c63b42d991aa686aa46ab219701974065e0350834980d3006084607a2f9816ec8baa05d58b1a820022d9914e60a76162d040045b322efc3c108a720539829d81d6c8b2e07b92777d18ec8d27434a219701974069206a98347c3c1a0b1645a7859e818fe8c1f160d0c76430f0317818fe85a0160d040045b32773d128e04a404a581c500e780ed2076b03b881dcc0eea04038202c1d568edb4cdd82cb81ddc8bcb0763221d809cc1de6449f04b7d1a548d2b432f032f8198c06660217147683962274c0afc09460ecc81d913bbc049e25bf0c764693a1a510cb80cba06a98357819ce1dd0063fa2d3c0c3c0bf6051f8cab82fa16aa824f07578258a10a70eaa076fc3b841ca402731dc087b9a2cb875bc3ab9165c3c1a0e228b2e1ca51d043b7b0e73459707548eb3016c51a4e86944695a197019740cbe033801a281a360d5306af0339c1ab40d47055d87651165c196b0bf7a3dcc1f3c0e7243e803aa81ca60f9b07ad01f1113a60a1e04a3015f83ad2078c4eb8022ed08bc84520228123985b321d841d7e0eb7039d01d890eb40ebe038903ab91cae8eba450f85d5013a6057e0ebda72c016ec85c402e303039344e8bf7026816aa875da75a42f400eaf4eb80406d08b8939342500363d2f9448e60d7c8d7f46b3035ac0d6406f6036a1a5685b32747c63b44e4c80dc4b7d39480d27434a2197019740d5306ad1d0e863b234b90d30865c032f0349c1aac05b142d922d3cb8341d59165c3bbe0e3c07ae07ad83de81db407bc071f01d711e8e07ba43b603a480f7c0e930e53a2efc093c1ca40e6183dd925be8d27434a2197019740d2e06a9835781ab412c5077d2287809cc0b66463b274101cce975404a30274c216086be46bfa35981ad606b2037b01b5034ac0f0e4e8707460181c85f402e2031fd16ec8a3f2de10b66463b21800174c0bf605bb231fd171405a005190c9785b3231d9169e0c7f4b3d028cc0be8179c060722e985bb42d9918ec9cdb096fa349d0d288d2b432e032e8197c0cb70667819c00d240d5306af0339c0ccc0c7f45a7873a10c000ba605fb02dd909a005c6044304d8820022d99181c85c405bb22e9c399a8cab4e570147808e08886041d845882d0016c91a4e86944695a197019740cbe065b833481a160d1f06ad01998e66453b85b342d9918ec8a330bce02dd939568ba606490c0e86ab1c4f85b325761169c0d27434a219701974068a068d834b81ab40abb0e5802dd90b8804e60d13a1680cb642f8cbdc42fc8151c2b7a126409330d4f88af82002722d123c08cb256f049e096fa1398a6fc7248bc642d9918ec86084607a192817c60c9202d922dd91a548baa032f1c93863b218f017ce17990c1106a80c6306a146a3a1970197c0d2b02d8a2d3cb3d410010b0c89274417054185b322e3c171c2c1a16ec8bab05d50b16863ba36ec1c1e121f140d11491c2514df25bf0b6745ff8274c10e40946023e21b111b1486c646b301ad00d6c0dbb037b036dc1b540dfb085a87190140e899b45d9812c02f642d9d17fe04be04cd017b10b9827ba133c9c4b133f0b674cd0230b80c306b260a100a0b38a9065e069512df875526cbc743431d90c78702a0ba0610e18ec85b24a8d05b186b30db68258012f85c341508df4451e4290e12eb4a3c0d53842b16b685b3231d916ec9bd946972329cbbe417785c3466204f542a5c08a241e60be40be725cb1a7d08150d66035a0363c1afc70be20c811fa0c109955158d091b445308bb822c234b90cb8332a3850051036e1051034770bba170d0a4a191f0adf42d8246a868dc2d5848dc22a849d431dd1c1e070c3079054a02be0ab385b3a31dd0bdc0bde05ef817c016f406410b820e6e8200a23fd0d640d8f06cd010493728246e376c31fe18ec864a0bd606088d53040082d9216c52cf48c76465381948181e92d218cf05e605e58f7e86a7063482830284879f45774559c4b7d1a4e9bea29d91075156f11a308250a0f02830f1a85b3a31dd17fe060c060d016f017b631ca0cb80cb72af7057c0ab9057c2cf106d1036c0261c2724100534761b70483aa1bd90df08d6606b781b101adc675e16cc92ef18ed14c71a8f094604399bb382bf021cc11fc845e4cc38d8b845da2add248e4e4e0802906d045da1af91afe8d6606b58363c1b16047e48ec8239c2094100116cc86a146a3219700cbc0d2e066f02dd90948265e0cb8354e0954051609dd1af30db922efcdd04100511fe86f646f7a1be11acc0d6b06b781b101b240d6e047f211f911cc04740d81091b8dcb22d38343c0f7b483aa1bd91acc06c4023f22378dcac6e48d85c69302d8c11c408a824ea08008401447fa6dd40f0299f6437b237bd0df08d6606b5835bc0d880d9206b7023f908fc88ca046f06d310cb80cb7034902c69091c0546048da102908e248ea0b4205b24d719ac88d8006d94d85c100511fe8b674d1a86b4811fc847e4235023480824847135c11b31429306cd8367c0f3b451d03c5936a486c44363235980d6c06b2037b036a834ac078142f306b2096fc23f908fc88ca046f06d290cb80d1e02d085848336033e80d240d3f04fb22c690bf805a102a305e3012e685e6181f1b2f047f211f9119408e702390277836663caa0cf48cba034a12df8200a47dc47fc1684d724151820542d9d0d888d8e46b3035bc0dec0e0f0707045ac18e6922406278b8685430b868200223f908fc88ca046f02c291634854142010a9385b3a1b110d8c8d8e46b301ad81ade06f60707837381c1c0ab7491202a585c3416840b648694465d0342c1a3e058445832232c2a0c233c2094532c48dc10010b4215d84693a1a510cb80cba065b81a481a3e192702c22232c20546b9d167e04004b77a349d0d28865c065d032dc0d240d1f34ff1a831a570b3f05f50111895fc6b85123e6a42197469be354a296a12368d8f46c921b291acc0d6b06b781c101bde0e1308b5818e9185e061635930b6743622363933408d6606b7830bc0c2c06f60d1c0b86834b26b100cc0068414b50d274695234ad0cb8065e065f034fc19bc0d4704cb2303d137417f216ae24ea17d4105f4350a1a890cb80cba034501a300abc0446158f065c196f051814b50b2e07bda2cfc0a7c1a580b65085330990684433001a582d942bec17ae538a152e104a08008d274695a1970197c066a033301269115c883b2b410b2e0d0f0f7b8200226591054264e349e16ca145c296a12ac102a1bdc8def435a035ac1b640dae026884e2832f034a8aec411d8209432f80ccc088708b1084e08251928453f8b0689558400824f1a43823a04128697219703564307c64bc2d99167e1a6d45a702d790d2899234d349a27868f85848be80b6689589a6a8435010c020942d385af432e817140d5a192f04d21327086b02188412848da60e0647c1005086c043208250c76468d8354c18fe85fa05a90ae2834a269345834100516ce84e804cfa267912f404bc2eaf0584434a232e868fc349d343216321b1e246e1b660dbb04eb85028200a10e00868104a167e68420f5007ce34550bcb05090182125a418ca2a7023fe29628d6e4d149a35863ba38381c265f6a16ce86b246b7261a9233a8d6606b7832cc18940704037c17c88d13985986b781be083ac685863b431d9169c15d84693a19701a360d530c268ade85a702a2c2bb08b164693a19703494282c0a2c296a1a4e8d2b432e032f81aa60d47320519d245b32682916e40b73039319ff8d02a62110d188cba034a05b28cea8100133fe843c0c3ca676cc4b467d431100b66430425e482ee285e1224f0d6b06c9091b88288b67863b218f8169c67c60d64104a0b608d27434a234ad0cb80cba065f019c019ce0d47060722fdc09a0662e12dc096b0a43040145b3a416d133e881602f50444c5c345e4914fc06a2496005648209211a847f4100116cc99ce18ed040045b3231d9336e84a404a581da00ee007740c2ca349d0d288d2b432e032e8197c0d5306738351c181c85fa0b550c7f822204d88288028781ddc8bcb1d8d188945df865a0cd641440143c0f7245e58ef78388a2878715c1d810a203e7e16cc8c764cc4a2dc81826060a060b01c980ea26666186408d6047f21b111b1c8d6606b78383c1c1c460632d223fa31ac04004b77a349d0d28865c065d032dc0d240d1f0cc69928825518448c3e0400823315db828c011184d946610b77c53bc6dbc35ac6bfc39cd10ec39ee16cc8c764693a1a511a568696432e032e8197c066006a981a301ab40d47034206210181c98800c91a17e817160561455d031fd14645e7210ec08731cb715d90d89040045b3231d914140a520ca42101032a8195642a002e280b8c1914451385bbd0d288cba067398428c9196ef896006a2820022d9918ec8c13060b029fc169c05b0434a232e80d180d1f30f718e90ca2a6358c4242d9918ec9934448701c9830f28d17434623469312c865c065d032f817140d53035101ab8c81c649108008b66463b21828182c07510b77a349d0cb80cb7034901029169c0a8f162d08d30825176332030b664693a34ad0cb80cbe06970351cc47c31d90d4286a2432e032e81aa60d5a064b8c7f8c87815850d188cba034a17f1863b22ae82f0297f1432e01a511a568d53065d032f81ab40d47064b8613460742d9918ec85b24693a1a511a56865c065d032f81a5c0d53068f835681a8e12c50607217e817e4184145c582e282f380b06459b8c7f8200231d90a220a27071901c681d0e0e8a076983cfc0f400f4e07a983d191d6698ab0c6b840a889310a78c69a1a31197406942ddf0b664c61015852f02865c069704b14214e0b4e02d8234ad197c0d47060722fc8308285c6311b0b6645c5862cd157e176303d6262e1131e18a2443b077a85b32629016ec8d2e432e119685b322b1d2f02865c069702dd917e4115e181d0cb7465fa19700cc00d170350834ccbe342fc83114303a12a6098f03bd2610530ec0bf202a401cc1181c88960350a58202b842d991a2e868c432e032e81a5c06a205bb22fc86074622d22fc1a5230c0917e0d45060846a3a32f81a565bbe184c2dda08008b664539014e82b0c31d90a240a2614b5175518e50a7f02b221058585c10010878043e158f09d304a3045f0954c2d9d0dec0df605c3215305df425bc096c148609d813da10b6264a18ee86b246b5235981ad6070407090323d22d660e6189e482a2dfa303a09d061160802886e04330412870521ad06dbc2d38c2341761097009720a430400441d81078137c09f60a43097f047397b7832e0d5e82fd0c7f842b840a8200a23fd118c08c7047d873a859f85b084bb899e828b09af85dd8b86844584d885b322dd9179c8d2e432e0d3b86590c8f876d210e872d4185831d4384d1ade1b2a1b4c97be1b5504981237040045b32349d0d288d2b4ba7a197019740cbe05a9032dc1a360d2e06a98357819a4066606a3830390b8816ed45bb25d15112c169d05d381580081484584655a1050b77417e817e406000c042349d0d28865c065d034b81aa6068c044396b585b325ff816ec8b8b05c505fd90cb80d17035082d18be3434b90d30865c032f035582d265f020f888bcb1df70c7646a985bec18fe85a22e050b4e2e91057e29c510a709628f068200a2d9d20ba055c455ba2e19150e0a9b082516e0115d0b67463ba37291b9c8d66035b01bd81c1e070605c32323d22d60c4a18e7040145b3a2a6c1774467a1a8e8cbe069597ba85e3817845bb44b15241c55ee0a0897a91b4d0d66025e10f7831d230bc5c342d992f020c0e42b0a2fc817162dda19940887115d0d66035b0383c0e0c465e0b628b522f590c26192f047e428225ea4362431d90d140d1b06a982aec18fe85fa15c516a7181f06a14bc621970b3d435986ddc2d4863fc2fd8147e26fe11fe87c107a5091b82bf045e89c990b08bc3a2cb81d5e88a71d770b6645f185df4304431d90d42978c432e016881aa631fe093c16c60be45e0e0bf88c7f4350232e8355427584edc351d197c0d2b024f05b285c5860887bb2229c787431bd2eaa363e178e1822168c16ca1a4e06a102d822b6c60742e2864bc19701a4e16c616cc8d27434a2197019740d2e034602dd90be42b1e1a4e16ca158e92c00d2907ae421d0e668359235a91adc8d6606b5835bc0e080e12037c17608853a34b9235416ca16ce8c7748cea45ac189c0c4b031d22e191856323e082484b1170d0d660e09175103ae221c8733c21d80874395e18ec8d274695a1970197c0d5306a396ac85a305b0865d0357c655c2d991a360d2e0b530ade83e125c6c25be840045b3231d91a4e86944695a197019740cbe065b81a281a360d2e06a9833480ccc0d47055d830390b880b7642f0817502e080ade473722d48112c169d063fa59e808148458464b01050493c2d9917ee0bf202b701e2909d005b14693a19701a5c10a705bb23e79178e0a1f07bd25c101cdc88960b52a10d0b474168063fc192863fc3de90afc59e20b608adb0563a345d0cb85aa20b608adb0ac30c7646a9831fd0b4405b0456d8158509220d1a464ba32f835742e9c655c2d382d841498493c2d9918ec85c405f382dd918fe85d405a90ae38b6205b88299022ba110e12df45b3231d91a4e86944695234ad0cb80cba032f032f80d140d1b06970354c1ab40d3e06a382aec214e16a745f9017e80c000bce463fa2e282cf40491192f040045b321784178e0b764697234cd0cb806600665032fc115c88af44138214820542d9918ec8bf202fd0180016ec8c7f45c5816882b24303917ce31fe146426be092416ca2cf416ca2d0e2d9a0ba82dda08008401447fa32dc081488260247169b8473047e820022258a5b410491ace8d6a435a035ac1b640d9208a1167d863b217e80adc0c7f45a385b082250225c0f1484bc04e32267921ec1b620ae08c0e42ea017105bb42d9918ec8c0f430422fc80bf4567e0894089704e3878a863b2354c9fac52d42ba084410b38a28281d7e849e2a5d0ebf424f0100125be8d27434a234ad0cb80cba065f032dc0d140d1b06970354c1a3e066606a382aec2cb088260447810291cdc95e308b10401447fa58b8082486b246b3a35a91acc06b406b581b101b9406e40375036482c8c8494049f891b847fa2d992c58047e447f223281254091b449b0239809380aef03e322a7815668ab7453d82efc0c108c0f42d082fc80b0c8b8e16ed16150b1522cb82bae3e7a091c0401447fa58102c2c8a8a02120212c152e047e43e321b11169c0d66056f2363c2bf48bf7048da14903c5452f055bc23fd09280a5f053582518127e0e6e448da22b90d9086b406d901ba8a5dc197068dc35fd08fc8d6b1b170401447fa37291b9c8d66035b01ac81b1e06c6086984128200a23fd16b606b206c7836681bd40412448da212c15340a9702d6093a8abda32dd19768cbf432e019780cc006a106ab034cc975c20e845741005150e041802ae223f91b9c86b60d8d0a2e124f0dca4854041285a705b18693a34ad0cb80cbe06970354c1a8e54c2093c15184a988551c2b3a8a6b075fa10052998078044e9813a01cdc878a496fa349d1a56865c065f032dc1a5c066606a384be5177e10a707cf22cb82ae28a870ad8256a8362411f911fc84014aaf82b5d0dd08d6603590374c08248400420e01029104e08ae422514b88413840a85bb22f8c63fc3afd2aae0e6e4ac2856340f00957b465ba32ed197e865c032f019800d420d560699946e896fa349d1a56865c065f034b81aa60d472af108ff45ad824fc0942091b46c7a35980dd00de705a58ad78200210a00854102a25d68bbf085383e79165c156d454382b590ab88dd2435a0dcb8200a53e808fc88fe4aaf82b5d0dd08dd246b301ad00d640dcb02092212c55bc100511fe9501424b035980d640d8f08690412822b0251808bc8d7e49ba21ad008380dd2056ba2cf80b6494750695221790cbc331a25fa32de0a840ad64374237491acc06b403590363c1b140dcb075fa23fd16560ab34a9b224fc0942246e0802847e447f2212c08d4104a141454be214e4bae1d7e8c76450f0286c0a20078043ca23e7917960612031a235390d50865c032f0354c1a540d4602d9216c5181e85a006538c7f8200a23fd16b614d8056b22b5d150e0542024702d2d1bce86f446b301ad00d640d8f06bf01049123694c90737253a0113e22de11fe8b5b03620379c169684a1024b08fe8200a1b110d8c8d66035b01ac81b540dce020922679084c2ade0d68362a0ba80ba716370d27432e034b8258a52b616b604a209c9a2d2d1b1e8d661bcf0b2e04a30421c9804349d1a56865c065f034b81aa60d4725d706e846e9235980d680d8f06bf053241cdc9393022f2274c0f00947525bf046811fd093608fd14764333232f8a504150816541572150e095f046b88378200a267d133c895f04bd841285df92eb82250271c0f1488970a0a07c68221040a842784e581cdc893e293f040144378219c20941684493c2d991a548d2b432f032f819bc0d4704cb2265d0c108c0f42eb017205bb434ac96fc100516b614790a4601e0108680438020921ac91acc0d7a03740379c291a0ad6456ba1508091c2d2e091c224e258a1484432e0354c25d686a4433003338a3b42d9919940cdb0350811610c108c0f45f30135816ec85d609950d2e432e03328110c11621a4e8d2b432e032f81a5c0d5306a384b14975c2bc815e6057a057b02bdc0f8c87c247bd239b92842139309cb1460859f0b5f89c9214d013a409d303c521e01093c516217cc26ce080288ff4a2304dd028a01413441304f142094301c274a92c544ab034b90cb80ce609e3211040a3026ce11fe8451054b82bb91ba68dd646b3035ac0d7c06c406e5035dc116e8448048da50c1142413d9475fa3e79177e0b2e156f142b45df82f2c156e933d1f3d13f444ab03afd08e2084e423f212d0165c099348e30f9e8200a363d0d908d9246b301ad01ad606e80375035a826d80412422882a5c57744f6427e8137409ca940785190c7f8362036d80e0208fe44f7a2cb8165630de080288ff45ad822dd111e0448091ca10490d648d6746b301ad00d8806e806f381ba815de93b615dd0b4718ff0400463b2107008a20a97020522bb9196e8cbb46e9a19700cbc0d66067301a040d420d56035f022dd08820518052d228fc18fe85f40303213704d94283c0a0c0a12075fa3ce91f3c8b2e09e5a1144152e08e70577211f921c4374e080292a6436224dc46c54223c272a22de16b606b246b3a35980d6806c403740379c0dd413950577a2bb9116e8448091ca12701d7e847e45958155016962b4e16cc8cb7465fa19700cc00cdb06998265d132c8957025b0b7685df81808180e0fb243ec23fec1fec07f803fb01fd00fe40fe207ef84da8272488731d7f08ff445312b489c308ff847fa4e1108a20a9705772374d0dd48d66035a01af80d90101b42500128848dc100511fe9374080da128009441239048da363d1b248d6606b581ba01ad40ad6454384128200a1af91afc8d66035a01ac81ba4041245438223c56b4100108028a6b029a0274813a6078a43c022f2c258a8f9e4697234bd0d308d33432e032e80cbc0660066d81a0419d60d16065f812780abc040a47d72107012d60fdb07eb81fa80fd00fce099e01049086c0a87044782b591ba486b406e581571165c3afe0d648d6746b5235980d680d6b036201ba00da406ea06c9026180fa88fca07e381f880fc007de0992a116811660ad645558aee898e84c4d141e0506075fa2cb808fc928311fd0400447fa20e809c08ebf451d02cb808fc8f3a423912b483e8a26491f6c8fb743ee03ee91f760fbf43f0a3f190fc887e607d521348134c0a5a43e9226dc11643e9a0802906d084e0412832e12e0842981518553444a055341821181e8be602fa12f3845389c782d00c9785b3231d917e60bf605bb231fd0d30865e1aad0b66463b21821181e8be602fa02dd90bf031fe1a8c865e19bd042c08b10d2702d085b2828b012a825b4296a093c296a0d028d06432e019781a5c0cde09628993831a24ab06a34296919741a0a0cb81a06258a91260d030ce7465d0ccb832e032e80ce00ce7026809ae85b3217888f44267d099c84e809890cba0d1905b24693a1a510cb80cba034501a300abc2b1e115c8458441d040a8247091b88d50d2e844385628693a46a4695c1468497c34a918ce865e0d510993420f099784e9899f832e033a82704100508fc88fe494184990252a04124469810681e348796490f2476515f60d8f42ae235986e5423fd16ce86b246b5235b91acc0d6b06b781c101b240e12037c02e19247c922408b5818e90c303c6a080288ff43ca247e079d4100511fe8b67463ba183018340c1b03e823cad0f3c9272023f247e047f410050d888d8a46c7235980d680d6f0359036dc1c1c0412431c2234c14ce13da08028b67492821b111acc06b2037b01049170c907505cd81e59204e07c442bd0417d1a8e8cbe059f834ac2d94100508fc88fe49230104911a60f1a43cb2476522d041d611fe8d6a46b7235ac1ade0d92037c041d41e7c87964239011a048dc209820941005202a23fe232a41d608fc884e43622359835d4100516ce9072445da35981afe86f606b582e191b1606e605cd011f910962ace18ee916b031d231cd18560626191f11e708eca46d41b1e86c846b301ad01b9406e4054f0ab6820022d9912de096e05bb210291a668660197f0d6b0709116b85b3a35b923ea0d6f037c0b86820022d9908148cb7465fa19700cc00662066d834cc10b60b7644ab89978239011a011a6404e18ee86b246b5246751acc0d6b031301c101c240c8f4615863a835f2436848dc17905bb41b110d8c8d8e46b301ad81ade0dc70707837381c1c116b055b231cd0c502a7a11fe847e447f211c8119e246e0d8811fa132689ae48ae866e847fa31dd16b60496048da11b916968a46051b03268537c336d19be865c065f034b81aa442f211fe8c7744798234c119e09d7048da281912748cae18ad065c0d4308ea0593847e857d8229c45dc2e6c5c342d9d17fe0b8645ed21bd91acc37ea0cb8349e0cb80cbe06970351c868c4394340c32e8675c35bc6b7412c012be0b8644bf0412820921ac91ad48d6606b581c101c24116b18e70ce6135f06f64871047e84bd812f808028b6748be02cb8133e911305c3212c40ba004124359235a91acc0d6b03820384822d618ea0824888e12370cba067389af8597111582580b86820022d991a5c114045bb242c8897c2f980c1090f54350a12b80cb8450222d629be1236845221d50c77432d032cc647c40406f7c32e86a7c359835f425784d7443842280915c432e02f980d42182221e626ca1974339e16cc915545bb233ad197434be12be04b0228f0b6648708434016ec84004697234bd0cb80cba06890199019d644521ad637be167e16ca08248b8646b7235bc37c4359837b4149048dc35fc22f4100116cc8cb706970102922600b7645f30182121ea8d4642e5019781a260551441f0aa7825c10e185b32438517e60baf0607a15451a8c865e1a270b76432e0d2e831a213b91a9e8cba0cf50b6646732339d0cb80cba069701a8816ec8c0f42eb10e1865ba197033144370883c43bc4ddc100511fe86f646f7a1be11acc0d6b06b781af80d880d9206b710fb8200a23fd1b4c86d446d5235981ad606b603590363c1afe06c60209211f911fc841821d90da6133d0d661b4d09af43042339d19741a8a19f4865c19e7089b4210820e85534233c85242ec85c3423fd1b1e06d8048da1490270c197067d423f90dec8d660d890bf30607a13790d42865c19d50da64827a35986c7c1bd91bde8d6606b581b101b24047e4238891b88570b6684e582fdc26f410050d7c8d7f4807a35981ad606b2037b0362c0da810b5023f223f9133c883304250412884e0421c20942d990c688c674308830fc5bb4403d12a626ba16ce8bd605e90b868417820b84d742be880dc2f985bb4303d0c108bf202f90b7685a702cfc5af4359835942d990bc00bc616ed091b449b08b686b90837863b21668166c16c216ce8b9b12cd04014848823f91b1686c646b581ad81afe0dce022f220c82ae410050830041a022f241dc2ae423fd08bc88bb42240227c48dc100520f8047e46c5a1b191ad606b606bf8373811768424156f040144238212c11768ab746bfa35ac37342d9d17a60bcf170d0401435f01b101176884708fd06b246b5235981ad606be03620364808fc88fe447fa11791176892a049b091b82bd02fa8304415f8150c157208028b674820a35980d640d8f037b01049209e099f42f5017a05c34100511fe86d446d5235ac0d6c0d7f0363011f911fc88470238822d91254246e080286c406d3011f9133e899b42f40212808248b674359235b91acc0d6f06d301be0133e85ea170d0401435901b580db004124268825fc08a01386111e08d3047f22d9d0d888d8a46b301ad00dec0d7205c32151041bc100511fe88bb422f21144114c088f02240104912368d6a46b58d9285b3a1af91afe8d6606b581bd80da8099f44cda2ed817ac2e1a080288ff443f021fc116c387a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19679 23774 == pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19679 23774 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scIncC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 2 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96)) (b12 : f 12 = false) (b13 : f 13 = true) (b14 : f 14 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 27, 29, 45, 65, 85, 87, 88, 97, 106, 113, 128, 172, 193] := by
    by_contra hno
    have : (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b13 b14 b22 b32 b42 b43 b44 b48 b53 b56 b64 b86 b96

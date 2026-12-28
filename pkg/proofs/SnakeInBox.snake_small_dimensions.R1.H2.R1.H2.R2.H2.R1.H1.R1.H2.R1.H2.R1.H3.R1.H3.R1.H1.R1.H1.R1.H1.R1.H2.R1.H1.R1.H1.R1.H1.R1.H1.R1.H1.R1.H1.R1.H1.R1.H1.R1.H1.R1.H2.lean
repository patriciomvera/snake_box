import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 44531361898505)) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47830836371463)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (.fork (leaf 1253401) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128104984289445)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 1433647))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 122609573945487)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136903762043033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 123710025179345) (leaf 141302345490649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 2039929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393785)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8523833459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4588023) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (leaf 38253281302)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39864483934)))) (.fork (.fork (leaf 40267268206) (leaf 4964915)) (.fork (leaf 5046837) (.fork (leaf 41478251061) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5145195)) (.fork (leaf 42283655735) (.fork (leaf 5210739) (leaf 5227125)))) (.fork (.fork (leaf 5243511) (.fork (leaf 5292669) (leaf 43491762747))) (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5325441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44162933309) (leaf 5390985)) (.fork (leaf 44297167421) (.fork (leaf 5407371) (leaf 44431401533)))) (.fork (.fork (leaf 5472915) (leaf 44968337983)) (.fork (leaf 5489301) (.fork (leaf 5505687) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5571231) (leaf 45773742657)) (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161)))) (.fork (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 47116083781))) (.fork (leaf 5751477) (.fork (leaf 47250317893) (leaf 47787254343)))))) (.fork (.fork (.fork (.fork (leaf 5833407) (leaf 47921488455)) (.fork (leaf 5849793) (.fork (leaf 5915337) (leaf 48592659017)))) (.fork (.fork (leaf 5931723) (leaf 5997267)) (.fork (leaf 6013653) (.fork (leaf 5939787) (leaf 6079197))))) (.fork (.fork (.fork (leaf 6095583) (leaf 6161127)) (.fork (leaf 6177513) (.fork (leaf 6243057) (leaf 6259443)))) (.fork (.fork (leaf 51948511827) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1d05818330a62930b230b864852617ea174e9f24c7b1c2bb92e4990c88270a6c9308591d688e9262c0615dc9524c796c118d32498f568a6224493171d18b08334a589308030aee4d12619da0c489224c2bb4163938498bcd85e9a50930b1b17384c1262db20cc31fc4cc9043e952f89862e8330c5fe21e6a9dc4c30842d012b898f898286c2c360d730bb982c6c15360bd30fc94a626105a1f151884486265d621f129f44c20044cc216809b44c2fd43c5d26898f8e8275470120b2b0b9587cac16060d730479833cc16361deb048d8b9045a621f129b84c36e41809270985cd8316c2f360a5b05a38219c41812d0986a287ee26a131f930fb185c6c2ee60c1a9884ce8244b8237e1052d85e1c148e34089d04c34ec2e76179b052d8211c2f0e34098b0685a32481326d10bf54e02613aa3e9104e14c0262ee60aaa9004c5b143d913ff19cb087e4a5fe30d7304f54dfc614360d1b06b985bcc2e160b0b1af84f7c6616236b11af8c92c413e125f18f8e87f742fba31f18f898bd4413853ef18574857025de31e7905024dbc61a2a16809378c2c8c18793af1850d8ff4255e30a21041c4cbc63e8a0a889178c7ffc17560c6b0b568343249e31e93069d822ec2f360d5b0b338299c58020cd31db8c2eb43c652b7184dc87e4c1a4608789eb8c31241482173b12b8c296c18b539718f04820942e4a0a890f2482f4a5ce31f830fc94d9c616661f929338c25cc3ee60d7304798286c67621f1b19984d1c63f26166305994e1c613d61deb06b9823cc16361e1b0fc98598c2e253bb184b9835cc676309eb066148ec6178a09b9043c4b6c63e260bdd062e496c63cea0cb49cd8c309453631e6305994c6c63cc62eb090d8c2bd43d853eb18591831725d6309230fc94dac612160d0b0585835cc11e616f3058d877ac1a362b309258c78241a521e2905444c2c62e160c8b06b985bcc13d60a1b044d8acc6198633318b8987c4c2cc62d318b6987e4a6a631f3104f8494c63c461f929c98c23cc1ad5293186b9823cc16361deb15d04b8c6113a0b3d17e8498c6100216a106d085a026463086f042b8327c3fee0a2f0f8f82adc3ede22d10b47480c618ba3fd1859187c4a5fa31f3d0f194df46133216390f6c8296257a309fd11684cf4610de0857064f87fdc145e1f1f055b8e2842d1d31d1860885a0243a30aad049182f4a5da3177d0f74821624da316f305054eb46113a0859053e8266245a309f51c504f3463cd60c5c9668c5fcc14160d730b7982c6c2fd62ba09068c21947ea30c250fc94bd4665221e1a9ba8c258c18b92751849187c4a76a30915062e4ad4646a2161a99a8c35cc143523518bb982eaa7aa3089d0f3e859f41ae92551852d85cec189129518b8e82eb479212151852d858ea7ca31e9305cd8316c2f360a5b05a38219c402237e09e28c227410fa1fbd04d9491463d260d3b045d85e6c1ab60c0705a38299c3dca171d058e82eb4742123918484828a454221ee505d68781c2e3a0d5b0663486463daa3e918ef58ba4611e6172a9b48c5bb42c512691864c8270c3c9632918479877aa4523224106244f24615da0cd29648c24243d26173b0b0387d1c10ce37e1062482c7414521eed0f728ac462c660cd29988c296c462316070f724f4463dca0b2506694d44657c20a5b1bf04e4461802089d0bf2820542f5a171d12b0832d24c23085b05434e8463d660cd29508c24243d261eed05148334c3dca17a70bcd8301a50230a5b0b034c04614b61f469008c2c74175a2fe18f768334a6fc31f4704338b0042e392be1844e87b1c134e15dd0649821f42d2525e186008227410d216e704ab831dc3eee1eb905b08ee0413320a5b063d48b8610021e090b4082a242c4209290ee84a3863c12094906a482f4a7ec31ebb0b144bd8610021e09057085b8413a12b618fc982ecc46c30c2505994f5865c822aa104e14d5865c821f9292b0ca684150d396186b5823cc3e3531618bd3885862f360b469f30c7e4c15da0ad30669499863e3a097316308c48264c31f1d0b858f08458c30d7305818820248c3089d051e834f42d2530618612820e240c3092b0695835cc2ee609eb0b8d8ae865c822ea099d0c200468021e089ed0c200413422a409ad0cfd04152525a18f1a830d273430d9717504a68610b6174698d0c216c13f521a18bcd82e6c14812ea18f8e82b0c3d860b031550c5ecc3f2532a18ae182e5c3e6e1df70fe782c7c71433c2118908ac842fe60a0b06b985bcc163617eb18104ac8610021e091d1085a042d2209a10ee88ab0416520a889890c25cc3ee60d730479827ac3e3630209d10c78242f4222c1156082a227843170b0645835cc2de609eb044d8c0865c821f930bd987b0a5f831e090ae782a224f831e090fff85b3c151133c18b768312247830b1d0b8e8b7062dda17ad062449706121208a905548312263830d3b0b9d85e6c14b616a70f638eb067e8216929560c24a413221dd09160c2ca410220bd09660c30ec2c76179b052d85e9c3e8e20c1960082c727e83089d050187ff42bb9274184008b5042d02169104d08c5043ba12d4184008782415c216e10ae88c5063f4a1ec290a0c5ecc130609c29720c2ecc3d85364185d8829024c831ead0efa85c72548317a10b404c9062ee615ea9120c5e6c1a753c418b408b1062ed616f30579491062d8208589c20c23242e392841840187e626083179b052d82e6c2c7637818520823c414113b8184338b0045d0133818600858ec18f639810b0485b041331398186008316c2c76218185208fa063ee20a089740c776c2e761f470fe885f4412120b1d0b8e830a415920c489240c78941891388185208a2061876179b05cd4820613d60ac29f80c24f413312f018582857f41931270186008316c2c760a090b0487dc45a030db105204d40612121fbb053d85e6c3cb60d3b0f1d8312416e20a089300c309414713a018fc1823142db13201848c8290244030b830b6c4f0063e721f589600c90043d253401940085a0248030c730b398334a50031f7304798222c1511) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd730479833cc119e37e584b985c2c10161f2b19f2c5a047b423ec90f6a858843ba125e5844e87a4c10460a2305cb87cdc163e09ef0bb7827d4668a0b710602877ec2f360c3b0bf8836c4768a0a4e9872c32e46aca15c305cb87cdc3bee1fcf05d782c7c153e176f15e882a3a6acb0c010f4985d0c19a617a70bcd830ec3f760c8706138bb1450ca177d042c82b0413820ce90f748590c3d692865840087c74646233a50af2877943c5e0d8f04fa8f412674b1e091952832242bce1e17068287c8c13ea1f13050d8786c1ae608f3058d877ac5c8239a09952c8494494a1e370b9b8df141aad24a59f928c4942f26084f1f6287c3a7e4b1f1d0ee182f0c191e0b6f0f09827d414361e1b06b9823cc12e6080b0ef589d02624b29c51a624849610021e090f8e836a43f520a570bdb836dc1a0a1f230f898286c2c360d730bb985c2c2f960a890558831e26f8b1e0914e2822242eae1dd7068287c8c13ea1f1312e2c286c52621e1a94e2c9b142e9e0b8f1f62c341468892ec586d88db1616e217f09362c8b443d1e08cf068287c8c13ea33450f894d3163d6e0d5704878343c13ea334505b885fc41b620c0f1da2c34143e461f1299a2c286c12360d730679825cc3cd61f2b1ed088262628b090916488296c2c760a09041487f24548b0b1d0f728331c1ab61e069622c7f243dc934458f0487c8c3e260a1b0b0d8786c1ae61773047985c2c139617cb051582a247d920b45055888ec410c93985844e820d4560a0a3d0aee4fa1612120c3b05a387fc4750b0829058e4aa163ffe0ad5059585cac1ae608f30b0585eac14d61deb10d88b9042eda178d05c68358c12e12b05844e8775418fa08349e82c2d34125a0ad5043787cac1a0a1f2306798246c3e252e058fa6829ba6c0b090905cd8316c2f360a5b061d82d1c2e76160913ec85c72700b160910a88df82600b0c3b0b1d8b3042f360a5b0bd38b0e277f308350eea831f4749123f9848487a4c18b62709052d823b42e7608671bf08b8a418912ef984fe8e2826df30909062d8296c2e760867111c8312279f308010f5082e842d0124f9861d858ec1276179b052d8356c158e17a70fa382e9c5db12b7984008782412e6170b16bccb8642d0135799d8c8e2824af3311904004e5e62d22168094bccad643d853179868385c1c3e0e179b052d8796c158e17a70fa38369c5db13c7984fa878ba58f308010b408ce8443b20972943ccd6e42fe61ff30505835cc2ee616f318ec87d2c2fd60c11132c87a9415b135b985e885844633139b98f8d89da2537309770f018bae243730d5b04e38fd025d730c01044e821a418d209770bcc858b479731fbb063d829ec2f360a5b0f2d85e9c3e8e37e106d38ef626e730a89139cc26443da13b398f8e826f4103133398bf98302c1ae60cf3058d858ac4ed20864949cc2e0c79a13139844e8256c57b20d5b060185ff4747309c70aee4a8e612e60d7304f9488e63d262709161ccdda46fc13439848482e6c18b6179b052d830ec2e7637e10b0489f6611920c489deccbea416392bd985cd8316c4e12179b052d85a9c10ce2fa91bf04a7662f360d0698eccd364100121d986b98584467d12ed9844e858b42e3a0b1d17d48cb662ffa0c030aee4f366125a0db10b044d36612e62b490b404e36618ba17e9051c4c3661a1a170d0f6985ab25eb31ef104f8829c45ad13b5985c18317256b31f1d067e8c7a246b316f30bb5831725ab32c411d8c4d5663cd60d6b06b9823cc13d61f1b17208b9c47ac1365984b485a024cb31f1d058185b0a54b31f1d1d8c89da413aa1ed504e185f744e3138598aee834642f313059855c8243a40b3080104ea87b5441320d150bca8f10257330a0b0b7985fac3d853d999930899841586240915904e666714229999c0c8ec6263331dd105e88ab042d220c1119d049a663c12326105448ab042fe60a0b1b0c835cc2de61f83058d85fac6ac120998f8e827543daa0915138cc2e5418b93b198f8e85bf411fa0c5c918cc20043cd6176b06b985bcc2fe60af3188cc774417a2169118e84b86615220a889b0cc5fcc14160d730b7982c6c2fd62ee89e0cc3004113a086906348266270331e6b06b585dac1ae608f30b7985fcc11160af315904afa67922091c99f4c5fcc17a123e997f885c2a7bd315d106b985fca6bd30a5b0f63497a6141a0a4c9cf4c7db4123929e99c248341a63d31efd062e487a6148209e9067c4bba64ed209c29b74c296c10cd26e98bd38334a75d31eb10b048c3a463420a3a9e74c219c19a61f471224493a619960b1b130087e4a61d30c01044e821a42cd20b789bb4c7eb47921276985d98aa8276d30d730b4d4ada63f32179b0fdd48da6143216389eb4cb9c419852d698b38822c4674125698fdd87f1c52d309030fcc4c5a63f261f8304918ae225cd30a5b0b834d9a611da0cd29334c582414122a698f588a8a264d30b4705338f1a652a20b1c9634c27ac2bd60d730bb982c6c15361f931fd4c7e0c5a512fa98f4985a4c15260c3304598334a67530b49054448ea61ae608f3058d877ac3f2639a98fc18270a53531e1b0b894c6a613d615eb06b985dcc11560aab051a8c8a255530d5b04e34caa617f608a70ffc830141a3217e29254c7ac42fe138a98b8c85d54194130a985d18310c3c653f29848485cec2b76369106244eca6124a0cd29594c7a4c3d920d1d0ae28f2425a531e9305698248c118a0cd305e982bb4195a0d1c9714c7eb419a5362986d885b142fe22a2985b88312264530a15049a488a6187a1f6b0bb9857ac1985242997c487c7270530c01044e85d0c18b6163b063d857ec104e0a410574836c410b23ad104cc85fc4120615f90b1e823e26393179b0f4348726108609c29f64c782416520929054449b262dda0b1c9d64c36144bc12ac9861d85e6c3bf522c986008d40414120999061d8e32615d221a09464cb304101130c992788312241930bad06694fd26179a2f498fb6833c44e932cc105044ed264a92080095a4c20043e3a0ccb0f35831743e0625499578830e27293) (ReplayFast.packedGroup 6 0x1f230fec831e419960d7305e54ca0e12120c4904e48c6f46d793483848487a4c620609c910818cc0c7e070c49069d822ec2f360d5b19344ac0e3e460c789981c5eb4700a37e10b588d40e14b639809281c34141a4617450fdc4c40e5c0621038f168f80e13ea1e769701c78246bfa27fd05448292459220a5b0b1d85824166220030fc98c1847ffa0cca9001c2c6c7ffb0d7305e589c0444f927fd8f858322c2ee616f305658226c5bfb30610fc94d7f6132636fd06db8fbf43d6217ad1c024fbf659222efd852d89c026dfb1e0906828348c2e8a1fb905e585f2c1ae617730b8587f2c1036161b054487c4c12260a4916488296c2c760a0904388d5f4178a1ef89abec7d343ec5257d8f048e1f44e7a09eb06b985c2c19960b1b05448c1843f260cc5171e489f61b6e0d0505a285ee268fb0bdb152485c7270fb0825143ec26443fb20ccb0565835cc2ee609eb0b8d896f2577b170b0645835cc2de609eb044d896f613862e4117384a6f6141231bd8bb8886f63e9a0d769f5ec2b343ced2ebd8648857426d7b2c010bd38219c2f360a5b061d8316c497a30bd1092492f6179a1e2d050e8a8b2617b0c010504858241ae22d009b9ec25145c79273d84e18b904567b1e090fc187e4c1636089b06b985bcc2e960c8b0544858443e8a1f58971ec782413d615eb06b985dcc2e161f4b0544858447801343d844e87a4c69ba0a1905b88cf742f361dfb0f93858143e66167d0bf14cf7618761fbb060385fc4133209790f724e7762f260a970f1b8e5243bd6215d047985e841a2a172b04ea4cb763e3a170d0f09824546ea134dd850c8fd7249bb0d45043c4e3763bd6385d04798798c53513f5d93ce8e0a414b6097b047d8581c3c72379d0f724f57610020a1b0f0d8246c1ae608f306798df9242bb080104f5877ac2fd60d73047985bcc12e6170b0b958282c67c9345d8fc98e58418b9385d84f5877ac1ae608f3058d8786c4311379d8562829624f3b0d710b0c829442c520d390edd8796c19f5359d858d87c6c1ae608f3059587dcc70693e9d84f5877ac1ae608f304b985cac7069329d9f6487742453b1f1d04b982bcc1ae616f30595827ac2ed60ad504e185f7418b9371d8f0487c742efa1f1906c28c07413fa08fd0b7e8215c193e1ff7055b828bc3e3e0c5d0f35835ac2ed60d73047985bcc2fe6088b057982a247d923da1152a4c0763c121f1d06b7824bc16de096f0f0b8775c2e9e1e770bb787dbc12ee1fb3057e87df418ba1e6b06b585dac1ae608f30b79827cc2fe60a8b064d8222c3e360af305448fb243c4a08010f498b1b42c82168115368f9b414b616070fa38219c3dca16ed04a28bcb41a3a22ad06694f9b61802163b063d821642d8236c49536c2ae42c22090f0b488574258db0801199685bb4535a0ab90b0887d14121e15d105e885a441922086104a082d24195a0d1d05a385e6c16e23f6094d6c7a4c715a0a5b0b0387d1c5e5a1ee5068e8334c128a22ad8656824cc3f2609230fc182f4a715b0c01062d831ec148209190fcc4bcb63d2616070fa387b942c660d1c9996c200418021fa704338216c14b609bb062d829043b820d710b40820442ba20c911b484a8b618021e9306d9859cc3cca08e50572831cc183a1fed141a832e4679a0d6f049785dbc12ee23f499e6c20043e3a09f51b66857943bca0be50b6b82c0410de0d2f04fe8aa126d9b0c010f8e87a4c589a177d04fe823f42dfa0c6f042b8327c3fee080f055b828bc3e3e089f054f8317419a61e6b06b585dac2f4e086706b9823cc2de6179b052d85fcc11160af30fdd8316c56421f990520858642d1d2c4d860087a4c771a0c6f04078227c153e33d1066987e9c7a6a08669dc6c30043d26258d04d4829dc2dee1df711fa4963610021e931a86858043c0217a11dda8ca3417ee17af0b8f8edd2651b3f0d0fd38216c1376288d0f7b87abc6d69288d9d868324416e216289f86c7a4c19a60d0318ba8bdd2761b38b5109a836943ba2080b1748881626a1b0c010f49827d46c1a0ce7060b85a5c172e23f49b06c200418021f1d0f498bfd47bea15c30ee182f0c17ee17af0b8f8784c19a626f5050d4bfd618021e930b2b87b5c126e1f3711fac9ad419a53df58400830043d2634f5068187bdc3d5e0b1f1ca48334c13d626f58433835cc14b60973062d85a043b820a409a7aceed446ea2b7517ba89dd410ee2ef904db4bdd62b9e2ef9044749dd63d263b759b5a8334a56eb094f177c8783a46eb1e9318ba8334c2f4e179b0fdd8f06478e93175844e87a4c2e860c830b418597416ba0a190f1c8bad42ef53c75844e87a4c2e860cd30bd38dad42f36095d0fae87eec3f8e0a1914b44eed6113a1e930ba18208c14461e5d0bae8ca8416e20a8f0602828643bf62eb58bcd895a26d6b0c01135ac7e9c10ce085b052d826ec18b60a4106b8859442c5138b5860087a4c13de16ef05978233c16ee0cd3177c87e9c10ce0d0f1e9ac216c14b609bb062d829041ae20a510b14484d63e3a33450b8987c4c12c60b23062e879ac2ed60d730b7982cac15e638359ed088162506b0c0104c0836042c823cd5068185a5c126e16f70ae785abc2e3e089f06b7827f413ea0cb9177c8223c16e22a150627836c42fe20c3b0bcd87aec42293cd58f498c3945caa177d1daa827f42ede0cd30bd385e6c3f762755850c87e6276ab089d0f4982a7c19a617a7043385e6c14b61fbb0f6387e645da21e190aee4b9563d262255192a82a7c6e292a558b0882f4264ab3b951cca4895610021f1d0f49857943bca0baf0f178334c13ea17a71e8285e6c4b2a0d8e9dcac7a4c11ce1df710928334c2f4e179b12cac30ec5d893995840087c747e2a1dc305e18365c2e6e0b6f0f778784c13ea0a1b048d835cc19e609730f9585a047b4217950f6a4fc563d2625e51b8ac334c2f4e1fa7043385e6c10b60a5b061d82fec114e16fb1762836e47c29211584a8858a27c2b089d05b8830143ff2097d0bf14a8561a0a2214990acf68454b12215840087c8c3e260a1b0f0d8246c668a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a9b844285d5a65371f1d0f3582c6c7a352c9b840087824186216310bdc4a26e3d0a1756984dc2db41665209b8b5682c327e370d9505b64bc6e163a371b90b0834ea4e371e930bd38359c6dd5331b91fc833b44e113d1b9298831725a371fad0f194d46e13d60a1b0f898588c3c661e8306614f86e2df617fb06dc820124c37229106034e86e5fd6170a950dc27ac3d85321b8ee98274c63e13c1b84848914418920d2511c88a91250370a1904024c06e19960b1b16fe4ffae16362feb97f887b0a6fd7087d0aee49fae13863f89046c4afae113a0c7b0f638d9227bd7170b0645835cc2de60a1b044d87c4c636217129f75c2a242c221ed09b75c26cc19a526eb869d822ec2f360d5b05a38299c69d52ceb8f3187e4a69d73c690f49493ae2de220ab1e358a38c3e72356b067a824243d2609f50f3b878b47e060b710b7689d226ad7316b055c8b9ac70fa1eb698b5ce50c75c636331f394b9ae3c120ab90f5b88eac15121f45171e89cf278d70909065c886ac72560c5b052d85cec10ce0c4916008272463560bcd06bb8e3744e7923ab8b8589ff41ae635ab84f58286c138616d30f894c6ae3bea3e5090d5c300412120cf518858dc2c14820b9b062d85e6c14b60b470b9d8219c18922c01108189b22415709090b44829244c560ae5160085e9c10ce179b052d830ec18b6212b1c95c30043cc20c610520484ae4aa60a1d0f9c8d8ae66a639429315c782463960b3914158af2c19ea21030f498d0e4600a25529415c300477960cf518858dc2c148221031b7c4ef2e3c122bcb855c87adc70fa0a890b8589ff44b970d730fc1827ac138531cb86008242443161eb70b9c8e50c1542394b05e6878b41aee1e771c6e827d44d1209c3060a87a0c3cc20c610efa85eb414820b9b0bcd8301c190e1eb506648962c3dc9394b860087a4c68960cf518858dc2c14820c5b138589c2414b61eb31e25c219c58972e291bf04d12e180209090f498798418c20a4105cd8316c2f360a5b060382d1c10ce258b0f7285b242b8a2be892c5c78243b8a287d15de82a2243173b0b1145858946ea617f10b1d8296c2c0e208a9145c589418021e610630829041736179b06038822e50461ee50b62836da6e170a611f0149c2e461609089d85c7dc477e61df1108548c2e17360c5b0bcd8296c180e37e11485c5b243dc9310b84b08f80a42170c010f308290417361f9b062d85e6c10b60a5b060382d1c3ef6097b04338589412121e930f7285b242b8a09c51c794efce6be63df30f9c8d8cc66a53df3867a87ce466a535f397b9824243d2616250f7287d242d9215c504e2858241876163b0bcd8296c3cf6177b0bd387d1c71e70a5906698247415663f73850c878e25ee70c070b0385e6c14b60b9b0b1d8954a46e71e830b11878ca5ae71f4b19208270a4ae709090f4985b242b8a3669048e4f9ce12122f3317d9836dc48e60a09061d85e6c1a760c4904e48849248e7090905b8831241a76179b061d8908a5f670c0104848c6cc3ee20b710624834ec2e76179b052d830ec18b62d010b044c6ce12121e930504830ec2c76179b052d834ec2f4e16070624827241a4a1ee50f628334c1266373d159e8270a5e6709090682836dc143233810b128d40414b6173b04bd823ec2c0e0c490f7282dc46fa20a5111644d8ce12120bcd0f16828742fda081d06bb8f74c5e860d0506db828642c4a3bd319ee85e6c1a76343d06244ef4e12121f7105b88954470513dd39ba989b4c6da617f10b1d8296c2c0e282306db85b14778536d38fb88cb4a4da70d0506db85b1453c532d386008e04c1b6e16c50b1287b94180e21a105038216c15762f538b8887b226ea70b310f58836dc1a0a374299a9c9e4c58a6210319818a38c52a5255386008e54e4e260a0894a9c300459220a5b062d858ec141216090fb8829041b620db706828d38a58a70b4d1c298a38c45453853848485a24687226930b1d8296c2f5a37e093c9c24243d263ae30b448f24c169a34391349830ec2c76179b052d85e9c2c0e37e116008a44a4d270c010504858242d622a2305204f24e18023513160085e9c10ce179b052d830ec18b62b13198989c4e2c123b138b588e70a56270a091989c2f343c5a0d771b61879da6a272fe306db83414702529138b6487eb47a212113860087a4c179a23f9052085ac42c123805061d8b3043f5a179b047689ba270271f230f898586c2ee617cb16844bf8e3d6216c514f1858943dca1607052d858ec2c120bcd17a1835da73c71e5106504a78e2c4a1ee50b038296c2c7627010f1688d0a75c728e316b14ab8e18020c5b0b1d829041b6217f09a71cb24414b6163b12114a38e12122c010bd38299c2f360d5b061d822ec189209c91b5e82d3453792d63919188a8c60c6212517318b24414b6163b1f404b98e179a1e2d1dd18296c2c760c7b0bfd858642c4a1f710ffc8266450c71e790bf84c18e43460bcd0f168849477460a5b1c144ee8e12121e930b9d8581c10ce0c4906928d0f43dda29a38f728c68e3d8a0cd290d1c300459220a5b062d858ec1482160906d88849245470c01044e82d3459220a5b062d858ec2e0e1ec705048582454460a410f6082b3477f21e769191c242413920c49069d85cec2f360a5b061d87eec180e0c5b1e1182d3464460a089511c23c4437932238fa6833c41aed3c2399e1836dc1a0a28229211c5824166237429411c7c8c3e26161b0bb985f2c3f7209451de1c58943dc92bc38bb98586a67870c01050c826642c4a0ae919ee8e70e3ee20a4094e1c265415aa21c38b958fb0e11e61deb0f614db0e12122c010bd38219c14ce179b052d8356c187608bb04fa8fd0c189209c9125e4fd0e46862f439c6e87b0a6e871f230f89831e45687161b0bb985f2a46870d0506db87ac470521f710bf84e50e3d6e257d067a8d20c580217a7053385e6c1ab60c3b045d8840c1412160905988f60c2e1627fd1941835cc3d620bcb1281836da4f070c010be887f4412420cc105204f60e3c123283052487ac415120db70412826441a0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9512874ba3e19e21f6d0efa89d22751f1f1d0fff82854186a208f0ade82e541b2a1e1305b68248c6ce1208f8fff8d43c12460c130fc9821342f7a0b330ff482db45a1f0b9106da4d43e65ba250f9c0b85f5a721f210f120b8e7ec7fa1210f93438264c73b6360f8b698574c3e26161b0bb982eac16193c0f8400878243e3a31d7057085b843dc209e1054b85804120208570fd98bddc193a36f704e1857ac3bd61773047987d2c3c362ef7055282b625def275113434dbde75ee2b9904e84ebde3f4224f706d282a941a0a15d1147b87fca49ef26870b698beda51ef1773042587d2c3ed21f5897bbc7c7478ee361904e1827ac3bd60d730479824ac2d561e6b0b958786c18ba2e7706d2857425cef25f114eb85c4c15aa1e63069982ed418a93c778f8e8ea1c3e3a17dd05ee896dc6f6e15d106d28bede73f61f129bdbc5fcc10160d730479824ac1636172b0f0d8c41c15a925b79cfd8a70c3c261f1306d2824142ba235070bf9834cc1ae616ab05da48ade5c6e3537151b87c747b4209a10bd082dcc3ee60af3114e8f5742ee608f30b79834ac3e36176b1883831726a6f2617129bc7c741386380904f5835cc3cd63b50971bc7c74193a3a171d1bcc4847b412a379ae38270c13d615eb0ef5835cc2ee608f30b858262c115609ab0535879ac11d60b1b0b4d82aac17560c6b0fb582a6c2e561e1b16734a75e410e328698ebc7c744eae0b03176bc2b0c13d61deb0bf5835cc11e616f304b985c2c2e560a0b146b4e35e7eae0800946bc20047b4209d51fabcfb2442ba1f4105e849d5e434e1fb3140b8985c7f0e2917138b8ee5c1002266112c387b0c13d60d730535823ac2d361f830fc98598c184a0b33142b82b542f7a0b41134d4a15e3c121f1d0fff82ef4172a24e90ee482db2772f2587189087b0c13d615eb0ef5835cc2ee608f306a5823ac3e961e1b062c8e25c10021f1d0410856f42d0217130f2083504154a1f589c4bc200415aa0b410b4087f042f7a1663173849c5e10020d9512c387b0c15aa09eb05a0835cc540e08ab12d04a45e17061f1d062e85dac2de60af31ed04985e7b0e3a179a2382004482e1f9512c38c4846de209d4920bcea1c3e3938178efa8fd22502f1f1d1ae38270c13d615eb0ef5835cc2ee608f30b858262c115609ab0535879ac11d60b1b0b4d82aac17560c6b0fb582a6c2e561e1b167382754770e3b509673c20043e3a3267056a828541a2a0915061a85a0418ba0bc10be087f043c121fff0bde8a81c2cc609630fc98e76c1ada092306d287c94154a0bd305e482ab4151132678400878243e3a1fff066a820842d021e4104a0835044de20c5d06ca82e542b7a0a35060685c4c126a0d0d1b4d87c942d5a1f9306848c26a434f08010f8e8a31c193a091515638275415aa082105c18d71c2d021e4104a083504564e0b1b06b985d2c13d609c30f5285b62564f276904e1827ac2bd60d730bb985c2c13160d4b0495826ac1036169b0fa587dac187a08a30fc987824753616d9062c85a942e4a1f4505448f41c16662dc711788c6a4132a1f910bb182f242df224e896e3c3634181935c784b987dcc738f0d730479827ac758d21c79ed085e843ee6215d04798eb1e737209c29563c2cac2e560d73047982c6c3bd627691b438270a518f1f1d1723831743cd60d6b0bb5835cc11e616f30bf982cac11160af313c3820047b4209d5068a85a042c42329c9723c2004588e1f9512c38c4842d022247868a8f68413a92c4792238d11e4b0e1ed49223c811c2f4225fa9423c2854608f2587056a4811e4ed23f878f8d823cc3ee63da093c3cf6843da93b8784008b92470121f951b784f61e3e3a17dd04ea8961e1656172b06b9823cc16361deb18104ba1e178216809b43ca4e43e3926879c3887b0a750f0c5d17f5879aa650f1f1d0fc98d6ac1ae61e6b194d831743e262f5110a04821e3e3a0b1b0f8d835cc11e609eb050d835ac5b6209c29e83c79b412da0c549a83c7c7413060bdd1a848784a620f1f1d064e8260c17ba0c550fc98798c3c252a07840087b0c13d60d7304b985aac2d020bc106da4a01e17920a889803c20045bf609d49ffdc97ec2f422a1b06b985c2c7d923dfb10e1827527bf7080116fdc7d0457320bd092fdc85743d8539fb9f618786a53f70c010504858a41876165110d04dbee12a21638937dc22743d260c830b418223c12a20938967dc57742bd23ad0927dc27246e3938fb860085f6c3f7624410fd84fdee12123a7b0624834ec1176179b06ad82d1c14ce171d058e89f6c3d25397b852d831ec7831317b8f9085dd242f7089d1a3d87a4a5cf709090b538e1ec45213a7b86008316c2c760a090b04835c46c81347b8fe18208c1925387b84848269c174e0a5b06ad87d1c12760b1d04148282257770c0116488296c1076163b063d87b1c2c121fb10b608daea43770c930549858f418c536bb9fa0821624d77090906bd82dec2f36085b069d828ec140e0c491622828225177090904e28ccec2bb20b7b042d828ec2e8e2b3b9c2085822667709090ba482b242c12171d1808858ea72771ec1065a4a4ee1212089d066e82b74113e1e7304968ba0414b60c5b0b1d828242c12278311ed8576c17b6179b0f2d834ec118e3a85062449f6e135a0c8d0669822cc192523db848485d245f352ddb9064834726bb715e50ef282b5273b71fb31c2e8270a63b71f1d136d87c4c2e2617231ba849b6e3e3a0afd0fbe8317265b708010f0485b843dc20c389a6dc5e6c3f763c189c6dc7c543d5a08b4986dc2d1c2e3920db9aad835cc13d60a1b066187c4c3d06162316ad48d6e15da0d430fba4b56e2b8a2d1a9aadc78243e3a1e930b85879ac1636169b0544831743f260a2504998598c16660cd3053687eb41a39245b866582c6c3f260c25061c4816e3e262b43043c4be6e1192347d0fe849e6e3ce20bc89dcdc258c3cc6345c99cdc300410b21f9905608c8026b37089d0ba18577412060ac70bcd87f1a7d371e090622826e26d3709230b8649a6e3f8216809d4dc2e0c19b1) (ReplayFast.packedGroup 6 0xc050b028577419a60db90b99879341a9a0a0d045085e8c2f6221e8a650c24243d260a7304398334c2f4e0867053385e6c14b60d5b061d822ec2c120a093790caafc73014f218fff92c848e4208972a6051c863ce61e2d042b9e3043edd4b218f8e8905c2b7a09630b3187b0c4b0e1f9304f5857ac3bd60d730bb9823cc2e16098b0455826ac14d61e6b047585a6c15560bab063587dac15361e1b2910878b4179a0a6f068b87e0c502d52218fff8225c19de17cd0f3787b5450922ce6ba10c22743d261fff051182e5c123e1e73054f93f043c5a0bcd0bb7827bcbf8328170f318b9c29f83241704b1827bc19e20a09156483012b7831f1d044e87a4c3ffe42c10f6e8308c16a6091f39608ea1c8382217b054f8258c13de0cf10504830ec2f3616470fb68793283830c01048485a9c174e179b06ad82e6c1a76093b0b049420414116ac1847482b142ef172c18f16824b4781e176ea160dc9043ffe312124a08225cb18254c1868f834b43cde78c1a3c08905ab1831f1d0fff8905c2b7a09630b3187b0c4b0e0cef0fc9827ac2bd61deb0be6835cc2ee608f30f3785c2c131608ab04d5829ac3cd608eb0b4d82aac17560c6b0fb582a6c3c361ed50fc18b39a92831f1d0f1682f34125a68811e079690414dd6e418f8e87ffc3bde0bcd0496823bc183e5a418f318258c4afe1f92b920c24243d261fff37c082cb42e5a1f770ef7824743e8e0a5b0b1d8282419e22701047785e3cbf020c1f120b85af47c3d5f8186828d67adf030c01044e9860418d216693dc051e0656fe25fabdc0c7a4ce3020cf105bb8905c16c61f93056995604100a092526c0c334c69b617a6aac0c77ec2ff6179b052d830ecfa021608a4c0c5b1475d1718185048ab2414096181844e87ffc74fe7881068f8c484f9020a09061d878ec2f361e5b05cd82b1c14f67481120b85af47bfd7c818fff833c419de0963120b5d206482e1f1d0ade8961c7f7d78818f8e90204750d68819e0787dba91031fad05fa8df82a1030b710fb88eafa810316bd2f805fc063dd20a40af80cf03c82021f6f2a808582414120cf105b8857bc16c61f9305699f40414b64d011cc05f4063d26173b0b039e0029a030c01310082422aa030c01044e830ec3c76179b0f2d82e6c158e0a7b1aff857728203089d04b18598c3f260ad318ff90004f4022fff05045e806180209092e0087dc416e20a413100c5b042d62255115f5570063d260b9b062d85e6c14b60c070b9d9e00610ce0cd3048482dc4124a0c490fa487b928003089d0b048bffe18761e3b0bcd8796c17360ac7053d8f7fe2bba0c011affc580c10b21f990f748c80263ff1e930537833c414120c3b0b1d85e6c14b616470bd387d1c19a608ed049282c741a9a17b5138d483fe3d2616070fa38219c3dca3a11048e4adfe10021f1d0ade8961c15aa0b410f6a495fe18ba25cb0f354a5fe2c122ebf0504485fe3ffa0a929f3fc324c5cff0bb106d88318a4cff3da118034e9fe180224170b5e8f87c14b6173b1adf89efc2c120a091ce18aafc12113fbf8fff8225c4f0e1e6e93dfc22741876093b0bcd8356c158e0ba7130f4d6fe113a0b9b04ad85e6c1ab616a704e38987a5d7f0c010484823c4707d3abf981f82902557f16b115144cafe127624bf06ad85ff4174e0a92925fc22741876093b0bcd8356c158e0ba70aee8300c15253b3f844e82e6c12b6179b06ad85a9c138e32d905494e4fe134e3e1f0bfe82a4a427f0c01048485e9c10ce0a670bcd8296c1ab60c3b062d822ec2c120a091c1fc29042ee2303f8b5883122407f0c010b538369c174e179b0f2d8356c17360ac7053d824ec148236bb0b608582253bf090905cd8316c2f360a5b061d85cec2c120a0904d885dc418913cdf860887d6259bf08010f0487ffc18620a310b18878c43e121657041b828dc126e1f37068085c247bde1dd70f168f17c3c0a24170f61877ac11e61e1b0b4282214156e175713438348c3e253c5f9ccf879cc58020ab70bd38219c2f360a5b061d82824673e24171ecf8ae7e73f6171299cfc34144e0217569ecfc258c19e217d69acfc258c3cc629d69ccfc7c743d8609eb06b985eac3cd60c5d0b5e8ac7c17ea2fef0600821343f1a1e95053682c7459821f470b048296c2e0e39810f6087752763f1e030fea4ac7e3e3a0a630ade82fd45fde09630bc682adc14da3e1f180882c727c3f089d0f638269c4c3f15dd0549858f41925321f844e829543eda1dd50fea82c743c7a0b470aee85e6c158d3fef8f2a829025fdf17d71bf7c7db462dd27ef860087c5417621dd50f90829027bdf1f1d161782adc3ce62aef1d434a7be113a0c7b0f638269c4d5e3f410aee8ebbe3dc60a929577c2e14795e09c304f5877ac1ae608f3045585aac2f560a6b0b95824b442de22af1db7c7a54172a17d70fb68278c19e2356f86a68282472df16470bcd830ea62df2f1b1437485be186a2a6f05ca85f5c3bea26eb14374a9be3ffe27af0efa89bac50de17d70bc689cbc2ed9286f848487db44e9208f10bb88844c189127af86da82e4419220d570b128286467020a5b04bd823ec2c0e16390f7282964138a35011be849abe113a36bb1fa0822f42d2522af850a82b52795f1f830f61827ac1ae617ab058d87e4c4e5e17d70ee68ba3a6e5f1fff104d49cbe172a0b6304264acbe113a17bd0426877a42fae09e30678828241876093b0bcd8356c15f61dfb056382e9c140a15dd06498268c1b712c2f9f278cd3c482e302f1b0789a1a605f1f25048282c1473f624cf0b698304c7fd61f930f61827ac2bd60d730bb98312c115616ab0bd5829ac3cd608eb0b4d82eac16662ccf1423830d4411d2ccf8fff82e547e3524cf8f098598c3d8609eb0af5835cc2ee60b1b05d587e4c2ba60b0c99a7c7814482e2687190d85b4c3e26161b0bb985f2c10f2289a9f27c7c74138609eb0af5877ac1ae6177304798312c115616ab0bd5829ac3cd608eb058d85a6c1756172b0f0d831746b1e1e050f8989a1c1a462a9a9ac7c843c3e4a090505828ea3c15aa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb0b539fa2294931fad1cf45c9263cda0b32a924c5d5473c5624986008596c14f60a41058c87e6298931f1d05ce8e77412dd6449a784891843c6616670f338259c2f36085b052d834ec147657a0afc4c242482a21ee522a885824119237e1052d96e2618f61ec7344452e263ffe0a1f0f0f8225c146e08f70b67822bc3e725e892ac4c7b94cb130c070b0385e6c14b60ac72c44526261736095b0bcd8356c3f767e8984e39cdc2bd130c0104849bdc42d6208c9294491a26158e09c70bcd8356c1876095b10c054a26e4126b09384487b8c7e820c013b8482a4ae9130a090f1d824ec3cb60d5b35b85622618f6688984d39cdc2911315f50fea5c226113a15dd0b5193c2448c21e331a818259a9e130c013b84c5a9c174e179b06ad82e6c12762180b584c3004113a1e930fff928242d660cb33d049582414121e6f1d9f829042e421f213f048577418060a9306d38796c14f61f98bf04c5ff415260b7d0b5385e6c178d56098fff82c948c1338a10b875e8261276757106ad82e9a94137ff10f495c8263ffe0cf539f89702413ea1e6eae04c22743d2668090bfe9bfc419661e7d06698a7a43fa96809844e87a4c2bba0c0337f8832ccffe30cd31a818219adfe30c01195f82a4c767e0a0906d3829043e421e5b0f8387f52e7e30c01044e87a4c3ffe085304fa879bca3e216670f3385e6c10b60b9b0f5382904dae242f10aee547c61802089d2d78857742ffa42f1052082e6c767e179b0f3e8341c3fa95af186019b5c45c620da7041a98bc63cb61f06a178c3004113a0b550bfe87f541a0e1f070bcd8796c3d0e0d470f1d8369c14120a930478824842cfa15ed047a5bdc62c124f71861d878ec1276179b0f2d8356c158e6b71853d82e9ce6e3089d1fa089abc15261f9904be85772dae316a3060185a4aeae31e9306598d682cae30801060087c74113a1e930fff967442c120c3b051d858ec3c76179b042d8296c3cb60b9b0f4382e1c2c8e0d47056385e9c157609fb0f338581c14f61f070f7299ac4134a0aa52b5883414e0620a1f0f0f8225c146e08f70b67822bc3f1e09250669946c46ab249b10f3485ba415d215dd052085af41a321dc1062e87e647d120b8304018270c3cde15eb129b85dcc3c8269b18fa585b629363099904fc82de2a363089d0fff827d43cde69310f648c2a45892339aab58c7fdca06166b1840087c743ffe64b106d482ea42f521fa904738295c2f6e08f7057b857dc133a24eb0ffb592c61802089d0f4987ffca0627031050f8787c112e0a370b67822bc3e727131067a827d43cde69310f6485c4414821e550fea877543e2a1735044a828342bba1fbd043e835d42eea1eb30af682484129969318f49831b4765171318f0487a4c124a0cd305699554474360a8906368200418021ec91a8d87f841ae6097306a585c4414823ec905c187704138636190b40857ac2ba217690bb9826443e960c59066c5c0c63bea4550a818c7ffc156e0a2f064f8347c10de4551067a87ce417ea6880a3e8c270c126a30090af55af463e3a1e6b058d85a6c68e20c5ca1e8c7c4c2e26172329c85b74614361e1b06b9823cc2e160a2b2c685e746192a0a40ace8c78243ffe0b310b5887ac4e1a21e1f044b828dc11ee16cf068f87e3c1a0a1f230f898286c2c361e1b06b985dcc11e6170b04e585f2c14560a890f9c8351410f209b90be2963467d920864b468c7c4c56a2170cb868c77d4dea150d18f0482114188a1e8f0f918816adea37751060053d4613ea0a6ebba8d05446c0a1ee50520915447d015b51a4408334ad6a31e93069d822ec2f360d5b05a38299c163a171d05768ac42eaa316031624555464d0e2416b2a8cfb244cfd45518f49830ec2c762cc10bcd8296c3d6617a7162550546121216070f038296c1ab6163b06638aceacca309090fa485b2470095a5184b38edc2d4a3084304888c122e4a31ec312c38c484448e215cbe28c24242dda0bf5058e82d1c3e8e179b052d87a1c2c761f750be482822e0a31ec305998eda413d540518f0487e0c138609eb0af5835cc2ee6170b054d82a24155a0bd2b5c8c2e6c1a7630bd062454e46113a1e930fff8298c1b0a3feb34b08237415ba1f530b4b8597414a6161f189093242e3230c0104848301c140e16070bcd8216c14b60b9b069d82c9c2c7609a70b048282419262e7f0520835c418921eb104d88318ad92326bb04ec5324612121f1d3ab09c8443ce624170ede87b0c13d60d730b858332cd6220a5b0b9d8581cd3c20c6538889144419e20b71218885bbad623163b0b938269c73023e7f0b0450c461212173b0fa3831242d92171d05fa8fa741add45118504830ec2f360afb0efd8dc22e2230909138085b1414b6173b062482dc414120c3b049d85e6c1ab61dfb05d3830142cf20c92b908c7c74113e4ee11e07835bc8fc20c651d438242412c616ef0678828241876163b0bcd8296c1a760afb0efd87d1c180a0db90b628312419da0bf5058e51f8612121f1d120b876f412c61ec30b77827ac19e20d73050485c2c19960c3b0b1d85e6c14b60d3b0b039a7863dca1dc50f12858941892088f0524828e413222fc0a770c200418021e090f8e87994482e1dbd04b18598c3d8616ef0fc9827ac2bd60cf106b985dcc1412170b06658212c3e960a9b061d85e6c17360afb0efd85814180a0db905dc823143f0639db0f928304c160a0a19048c8223c14820a390b2085a043ed217910b6c8a384151175618f1682f34125a0d6f0b7797f04113d6961ade08799416ca7421048487a4c3ffe3121213085cb43e5a1def3720879cc183e241704b1823bc19e2526185048e5bc3c9942618600822743ffe68610634859a419ee2c010fd38216c17f60804b430d3c84d7427061960085e9c10ce0a670bcd8296c1ab60c3b3bd0c22ecaf4316092dd0828228f4330bd0f5883122b7436f2104845ae863e3a1fff26508347c750e0c01044e87a4c3ffe16bd04b18598c19de1f93067882b4c14120c3b051d85e6c10b60b9b057d877ec170e1647056385e9c13f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b052d830ec18b61609052082cc41b6250d0b93cc5f5cf5d2359f0b89509e617ea7c7996488296c2c765fb8a63cc7b0c5fe26bd0aa3cc7d3471b9647986008242417623a7b0520831243e420d3b0eea85e6c111a30daafdcc9bacaf416fb9b5c8824229f7308010f8e8579417ca0d2f06c787c8c3e9a68d0a5dcc28bc119e1fb30fa694342877309090b4482924ecb20bb30bd987ecc3d4a0ba50bd296d649db243d9055b828bc193e1f1f0ffb8215c10de1f93058d87c6c1ae608f305e58572c1ad667390fb79d2e42c760a5b0b0382fd4cca245510f725d2e618020909044e85824141216b1046482fd4687237e105208296c3e4217070f6387f543baa0895162459ce63eaa27573ff4944a498d27ce9309c87b94ca72164f0f58858242c760a5b0fa39cf643d2565398f8e822749fb216230651831742d7a6e390aee584e612121f490b6483324d3b16e398f4987b94f8720a3b0f1d8216c3cb61e67053d908e45ab60cd305928c8c284735fd9044e5f0e618020909044e85824141216b10464823c4b3520a4105cd8316c2f360a5b0fdd883fc5ab65fd9851e85cf410b14fd9abec82cc4a7b157d98f49858242c760a5b0fa3895cc3dca73d9a5248eca2a7b30879057c826e287b31df5376c5f76616d21680aeeccf7a416356dd98f0487e4c2e36089b0bb985bcc1b160c8b14035a7662c120a3b0b1d8216c14b60abb0fa3895cc3d916ed9b32897e229db31fff050f8787c112e0a37047b85b3c115e0d1f13b49bdc42d627f590f379d364e9121f712aa45d36618020ac704e385e6c1ab60c3b0fdd8256c14120a410b908780c3f317f598fff95524eeb2512923ac5dd66e9121fff047891d6619de174d1ace56d663ffe0cf5272c8347c13ea7d590f3750d663d460cd2beacdbdc4180209090b58823243e9265890f729c824158e09c70bcd8356c18760d0704ad8282414821f211d8f53966cca245e8bb2cc24243d264819063287d242d9216c504e28571419921609061d828ec2c761e3b049d85e6c10b60a5b0f2d8356c17360b870b2382b1c2f4e0d670bad82eec150e0b270fa3829ec3e0e0ba70669824ccce321f39044e9766419ea4ea9064a8225459f55d99aacc9e6643ffe59990b67556663ffe1e1f0ffa99942f33369992cccc2fd4cca169998600822743ffe0a1f051b823dc115e1f8f394c8cafc11c615dd060185a4c3e7a08bd0bea857047fdd72998f8e87ffc1a3e0d053c4c90f4453ae1e1b064e823ccaaa21deb1cd45e266ae3209ed052a9b9a41802089d0526859342bc608f10aee9c9a414817719840687f42ae331fff397459c663ffe611912b98287c3c3e08f70b67822bc3f1e1e6f0f9c827d4b2326219068f8338c152627bf04f68f142b2331fff388c82b341a3d7119867187834d03161198fff9d064143e1e1f047b85b3c115e0cef0fc7879bc3e7209f50ba687ffcc4327371068f588663e3a0d0514eb8327473b61f832aa85d06615da091caa0cc35dc14de08cf0f7785f5c781d681990dd8227290337e49315494ba4d5d267e93ff4d3fa42bde0acd053753fa6afd2174d0fb755fa6199a2e04b3f4c2424fbd208c90b04830ec2c76179b052d85e9c2c0e51e8bef4c2fd482a2171d0f7282d1c2f3617a730f4517a618020cf520a88d0e43dca45511ca9547a63dca61e9a374858242d624ee8af74c215c3e9a0d16a774c7a4c73020925052d96d428dd30bf522a85eba6156e1f4d0beb5aba63ffe0d1f3974c7d3419dd52e9a894931a419e248e8be74c581cd5520a5b0b58858ec2c1154e9852a82932c9d32ebf0b04513a6108609113474563a67fd61f92b474cd8642ba148e98f498282418760a3b0b1d878ec2f36085b052d8796c170e16470bad8799c2c0e1f47053d87c1c3dca716922b4965a43d2608530f59883fc3c9a0dad0506515a63d260cb32cb4d292419a56969848782b342d1d71698fff8347ca5524e69052a82534dcd31e0d0506539a63d260cb306699e1a42d627c69052a82274fb527269844e82a542b82093d0bea5f1a618020ac10efc8266298d317a7109f85e6c11e24469861d82822f0d30c01044e833c414120c3b051d878ec2f36085b0f2d82e6c3eb60b870b238311c3e0e0a4106aa976a42c9a0a0d04d8821b4fd527da985f185772bb53089d05f1877e42bba0ca10fda877543c7a1fd4acd4c30042cce1e670bcd8216c17360a3b1bc05faa65c620da30f465baa63c322840a754ce6143d6976a9864f82b3416dd66a9851782b342e9d7aa98f8f82b3412dd6aa986008301c60821606a954c2b343cdd62a98600822743d264e49372494d24cc52512926949cca410a60ce305498324c2c7a15dd38c8831f43dca1eb32b948290411e2356eab94c7e6c2cb629df042d8796c3c8e1f8712f45cca6113a4a09349482a4c1926163d10bf857729a530c010b5382e9c2f360d5b05cd824ec6f016929844e85b8cc79215dca894c2b1c3d8e09c70bcd8296c1ab60c3b0b9d8256c52fd6629860087ffc19de43c925049af24e05216a706d382e9c2f361e5b06ad82e6c3e0e093b0520828243e42174d0f3785ff491117029844e87ffc2e9a1e6f0bfe82a4c3cfa097d2de49cdc42cf60d5b044392222b7932b6905635af261802089d31e491a242bb963c98b519912287930c01044e87a4c3ffe0853316485a9c134e0da705d385e6c14b61e5b06ad82e6c158e1607053d824ec14821ee5050485c843e420cb30b5985d343cde7e090aee8300c3f3162c9bda487ffc9e9216090f58826c42e9a1e6f2c648300c15c60a92ac64c22743d2615dd056385e6c180e0d270f728318c19660c92a7a4c7a4c2c7627bf052d832cc46217b498fff8238c152617fd0ba6879baa693090904649bdc28693794934a492524ea9222d12ca45d5262e9a0d16aaa4c30041482203f24c45e5262e9a1eeeaca4c5d341a1d69498ba68233a9293174d05775c5263c5e174d0697585263bae174d0beb5f926cae24e4925c45b9262d626f70a724c77d4bf11764985fa82dbaac930b9b04ad85e6c1ab6) (ReplayFast.packedGroup 6 0x5495244a9b25614b64c958b839d256e5ca2beaaa4ad1254180164958f16878ba892b166106b082902b12b08430b615a25679d21e92a44ac7d1c48926f14a84ac5cecb2c96095862d89c2414b60aed378adde9459214f158b549dc5662727d04ab8ac5e6c14b60d3b0b1d99452b62b08010f048774417a20a110f088b5e2862b46e51380974566dd22c00b68acc0441a394d1586009be941139551586c19c5e2ca2b0c2d2472514563eda164cbc8ac24243d260a450b2287b92e22b08e905629b242c22b0801065c8c4847b425a1512c39905413aa1ed50f0a9e8562c421680ad0ac7e944ed20b1b044d835cc2de617f305958322c17a21ed50f088284445c16415a7f29105674363ec8bc0ac7e944ed20b1b0f8d835cc11e617f30fb98f6843ba15fe58b538271cb3c94fe595cc87742efcb092d27b855f9610021e090fff85c043e020881067082b842dc21ee1064485d9c19ce0be7060b85c5c112e169705cb87ce4d3c959e59fa09a592d3cb16a93e72907943f4a5dd913b450796f5ca56e505a69db943c5a1e16bb72c24b4781d56e586c29c1848dcb43b924bc5eb9615721ee73c729a294b1d172e5844e9d6142c060cbd041a5f39615424ce515cc8bd8299cb2769058d835cc2fe62f60a272dfbe4152578e584629cfe43f062d72a472d52942c1170e58bc291412a1cb43b9213c583962fe60a0b06b985bcc3cd617eb14bc5dd96b10a171cabb2c5e6c190e0ab4a3b2c7c7418ba1ec30400827ac3bd60d730479825cc3c960899064c82fa46cb1756585c1835a44d216565858e82bb42dda5965bbd283122d2cb0a932b3285a4ae2cb0a5b0fa38219c69d541658b1d8269c14120a9304388298c3f195665844e87a4c19c616e33b7c5699618b6392b2dc4529963d2665890f728571419a617a73e528219ad8cb78650f72824243d2615c50b6488922f0cb1e9306038781c2f360d5b0bd38331c19a61fad0b8e57e96d5f21f98b7d2c58643c3262f8bbd2cf12c3d2557a58ba1831ec104e2968bdd2c5a9c174e179b06ad82e6c1a76093b14bf50e9698d22c00bed2c256c555215dcb6d2c7a4c2e7608bb052d8356c57c20a6721ac566965c822ff1385252696e94a1608b8d2c79cc5802086f0bd38219c14ce4c690bcd8296c1ab60c3b062d822ec2c1274a5059893ee2e54b092118bd54a962fd21680b152c34ec2e767ca58bcd8296c3f7616a72c525d2968f420908aa52c242474f609b106245e29618f658a58f639cdc2d14b2e4117f88916ae14b08010f8e82ea42f52301abf92d3dc49a4a0a08b792c77d44dd54f25840082f442ba20bc1042851c9649021ee4bd92c20043c1208a5051282a2415c216e10ae850c9618b6392abe92c58ec2e0e4f04b692c7eb418914d25848482dc44aa229eeb292c7ce4d24945258aee822541069592585fa91412d24b562506d9879cc58020ab70433931a414b617d719cf8d67c573d5625a86298894156e7cc519cf8296c3e8e08670efa8d3aac44b1f1d0ff192314e84a6cc513b491092e84b1f1d381282e94884b3559062e87b0c13d60d7335625c096142a090939e28b37c87724f710bd989da414120b1b06b9836ac10d6372f0b118c704545173c58f8e82ae41aae3559062e85af4d58a0d7305e5836ac10d609eb0ff58b9045d421ec3056185c6c2f660ca50f5285dcc6e5e0acb0fd5833ac15464085164d8796410716ac58bd5829ac76de09b50efa974145fdd7cc58fd99d814aaa16cc58f8e82c6c3e360d73047982cac1ad60ad51db783172918b1dd705fa9c212a18b1f1d064e87774b50a1df5044e9ba14a90a0a5b062d858ec18f61ec704d39d6142bba1dd73ea287eccfb097d45ba2291514122a6d8505d585dcc2bd61ec2a2a2d8e1415720d57103082e0c138609eb0af5877ac1ae617730479822ac2d560bab0b958786c186a6245055b8af842c4609150b86589162e2625f1173b8d67c15aa0b91062a5d1161b06161504e1827ac2bd61deb06b985dcc11e608ab055585cac15aa09110b04828241a6a47d10656828d42e3a099505a385f5c2f360d3b175f58e16e6e2390f055b5f616156e3f411d775b616673e67f9055b5d6161802089d062d831ec2e0e1ec70aee8ac1410061fd505aa835f4148209c10bcc5ba1672564e85862d89c2414b6173b04339a2146fc15a85867a827d43bae08e1384282adc3f665485052d85c1c673e74053e02552162e761f4704338df84b10b0b1d3442c24249ff21e92b842c23848a0950858624835c4148140858f8e82ef43b7a2b2eb782c2d5414814f05a50285824141209b1323c51c1612121e930b9d87d1c10ce37e1058e826b41b5a57f8be82d28148a095d058fff821342f1a0d330bb65541612c60b95042651416121224f918bc9b0142c120a09052d85cec3e8e37e1058e9b8161192082906245d81613261f831c2e8330a8c0b095506aa968162bba0a95052052816c40a0c00b902c2c742f5a3448b102c298412c20a40be02c2c8c97f21f12b602c7b1c134e6df8ba02c2274182a2b050aee9e01612121e93056387b1c2f360a5b05a385cec10ce37e1058e93fe62f5a0bad2bfccbf84189167f9868685c34195a16231a885afe66bd215dca5fccad44629173f98fc182b62a7f315dd054a8ffba87f3353117ac5f7e62d020be9062e5b7e6113a69f91c9f85a4c3faa08350f3e87cf42bb969f9996c8227293f31f1d0b8987c4c12c63eb0a0fcc209417917ef9844e87a4c3dc60ae33b7cc57742d460cd2b37cc78242e9e1dd70f0b82a22d5f30c01044e83464123262f9bf808577285f3089d057485ba4c49215dca67cc5bcc15e62630aa7cc24245cf62c91052d8316c2c7616091fbd9bde4fef230bd15dd5fde612126b5106245bde63dca3145130d5dde63c1209eb0af5835cc2ee6170b0b458cea296f317bd062e5cde610021f1d0af2877943c9e0aaf1823878ba9af30cb911238f572aaf31f130b898c76c1a4659798f318ffc2d2f309c90624525e63bea7c78b8bcc5e0caaa151798600824242ee208f10624834ec2e76))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x654d066e82b741a060883064182a0c2d2e0997059b8573c2d5e171f0b2e8294c2d52178539e682a84e65a17f30ff98202c14160d730bb9823cc2de609730b8582c6c3e961eeb0bf58f3e44ed21e033b2a9c0d486ea522d2a168770499ea1ec30447988b4a19a0d411d00893a4b65b09bd0b6182e0c17f9732d840087c74bf9a1e033b2a9c0d486ea542d044794334b85a522d0ee0988b418220d410ae8822942d4a3ec90b8587c2c11160d730bb9823cc2e960acb06b585b6414720b8304de83172a45b5fb50600588b610021681151c82182b85b326118908fb2499ea15d0aa16c300415725acd0520858643f321fbb053d85e6c3cb60d3b0f1d92152bf9b3cf904b987dcc15e60d73047985bcc13d61f1b0bb589da452f173cd84849fd348b9a4a053ee6c2e6c18b6179b052d82d1c2e7623c0b2e6cb704163945cdace68780c906959cdaf669fb3417a21dd10ff093ed43c0650ccbf66c7e9488295ecd8bbe9d95486ea72751f648222c11e61f732e6656b36173636050bcd8e1ec7d0a1fbb0b49835e410b15ccd840083004a19a09d1060885a043b820a4105cd8d8142f360b7122345433618020c913e28961d2fe9b17f304058282c1ae608f30b7985c2c3cd60b1b041585fac7d922769238687b0c2efa2b5904709d954e06a0bb9057c87c12ca9b0c01044e969342fca1fe50b0b8575c2d525485052d85c1c11c21dd4b726c21c417914e4d8f438261c2f36085b05a387e9c69d55a4d8b54934d4cd194a4d8bf98d8641ae62848b126dde343f4a3ec90445823cc1ad62b591d0d5513612121e93059685cb43e2e0c370fbb87cbc2fde081f0ffa85e142c3a0b47349a87d1aef1b16a933c655e363d8e5794b3c6d7634a31a0ce1067382f9c182e169705cb95f94ed2a177d2d2a576361802090904208310412620d3106c482cdc196e1ff50bc2893e41011518d860082424b51a17810fc085e24132e1f970ffa99a362f0a08e13d46dc5949ca95a8d860082274c91a17e50ff282d3c135e1faf0ffa95214991b0a5b0b83952363c0615d4b246c22743d26470d0f6e85d4c3fea708d8bc2885ec2d4e09a70bcd8296c17361f47250285c742f5a2e7aa386c24243d26440d056985eccb21a0a450b22831dc179e17850fc1984d4141e35b93286c282c2de617eb0b61564362f0a0bf53b06827dc9a69510d8bbd87dec2f36085b05a382cec3f4e7764bb06c22743d267715064182a0c2cba08e131068780c86ea4834b106d303417a21dd106488780ca8e94c0d850585bcc2fd6640d8fc185b0a881b089d0f4998ad415ba0883064182a0c2d0608d30b2e8294c3fea17850b2f85dfcab6a08e10f0185a7cecaa0d5f29da9c9d42fe60a0b06b985bcc12e6170b06258352c11560b1b0bf5830d44ed20a5f0f3f821fc177e09bf381a90dd43d86537524ba933d43d3e175f397a9f8d448b64af586ac85b0ae5eb0c59287a87e7c13be0cbf0fef82cfc2c7d4cf58400830043c121611060882a242d0209c90ee08d814148150f586008242419be0adf0f6f8267c17be0c3f2b3a8770414820b9b1b0285e6c18520b47058e54dd6ca6a6e7526ba50dd6192a3cd9041a9b5d6c5e21e3aa6bad01d4acea0c3f05ef87b7c19be175f0f4f925d6667608910b6d87b6c2f36085b051d9bee2dceb1e0904c88cbc4fc69567584478316476721f9f065f834fc1432179eb93ac2f443ba21fe10648951d4192a4fb5041a8b9a4a06954758600901d4b86a09c92c3acd81414821e550fea85dd463920d06a03ac30043b825fb585209f1446c094fb59e6c8325414762611055a51ed63e36089b047985bcc3ee60c8b329a54ed62d7228bb173d85a4ce22a503506318296c2e4d55b5b75a89da416361f1b044d835cc11e616f30bf987dcc19167eb585e8994d43ba16eb5b07282f443ba27ab515ac9d5948ec97ab586b585dac11e616f3044582bccca6962b5848487c743d26433505228591418ee1ff50bc2823849caa6135052d8283c3e8e35b9118c82c742fe60a0b0536835cc2de60b1b0b4d85fac4ed21f9315d083094166616c30f5e8ed62866b4d3505fa9e014d3f24bd4a69ac7fd42f0a08e114dc594d610021e090b08830445af169358bcd8296c17364a05272a584d611c20ab92ac45f8d66b7217f30605835cc19e60b1b0b15883428c6b08010f04835ac2ed608f30b798222c15e60a89116085a02b86b0c11163c5b0d63ffe08f704578ec641a5a1e6ea21ac2f443ba2161106088ade2906b7655381adc554a06b09090b9d87d1c2e3a0b1d0bd6831245cf608290b498282418c60a3b042d82c9a97ab58552d2a5cf56113a163b063d87b1c134e3e1f0504857742d2608bd32eac5fe42f3145d59c95877d49d0959d58fff91b5413521fb7047b85bdc3bee1ff704fe879dc3fea1e2d04708361481a946d58fff9fd5499aa26db1d8c8203c113e162f068f82a7c3ede0d85286a533563ffe167706a7822bc2d5e0baf0437827f41b0a1e2f286ac7fd411c240d5aaaa96952feab1fff27aa9b554115d4f558fff89b6c76320d1f23aac78b43edd7b5584fe89b6c14de1e6b06b5835cc11e60a1b0f8d8b3ac1a256d558437827f4c929755584729555615ca2c010bd38219cb2ab179b052d8341ce9297155852d85c9c134e4254a0aac24242e761f47390285c729cab170736025d9563d5a1f150b8e820d45cd21f46ad2ac7fd4f00a548527428296cc4ab17073dca5095618c61692be2ac7a4c14e608730669531563d6a445506438e124580144558b8e895843d695855a74295252d0ab0a852bd052156130a49a4b82ac22743d5a1f150eea8ac1414aa15dd0b06858f415195795844e95254eaa27b95860082274106a1fd5044a83254c72b6f050aee50e5612120c5b13848296c2dda173b344a922041891459584849281418b62709052d82bb42dda5094b0cac296c18b65494bf4ace4ac18b60a5b0efa95212ed2b4a050ffa8316c14b65484bd4acc584fdf15a9584f588722d52b086f04fe91b92e52b09fd39bc54a5671ba09c2b14ac2fd4c12a) (ReplayFast.packedGroup 6 0xd070f639ee52dd8716592761c3004113a50dd05509cb74bf9a48c30bf287f942c2e15d705a787cbc135e1faf0ffa85aa4e9871dd5068385c1c2f360a5b0bd39a30e58025484a461dd20c3f664b0323818fb242d524f42afa1c34ecb2aa173aa7a1c200418021e09048493a0ce10617810af085f842f121f8904cb87e5c3fea54431aac87b0c2bd617730fa59050c2ba20c110b088fa2415121fc104129e3f2828708010f0487c74113a09910b4885d441512622d0fa283504128216d93bbc87a0c17060cad062e931546fc216bd044a9afe2a88708010f0489b6c3cd6096b06b585dac1ae61773047985bcc1516174b061582b2c3d361f1b05799fa0c132216910ba882a24c45a1f4506a08250479be16d91d0082d242fb21e830fc9832b410ca16b5050982a1c1666085b053685d1c3c397e83840087824a87a15d0a741c30041212093106988362417120b37065b87fc43fea0d850b1d8b304700a0a5b05d682fb4d1297483860f8315c2d6e080f044f858bc153e74dca441d3a14f1b970838fd99a9f411ca0ae50b39831cc960647032981857f4ce0731211e7c51c0e2fe62cd106b9879ac4db54b0384459b57464c1530385fa820043c121f1d0ba19dbf4fdfa61fd0ae883244132216910544988b43e8a164106a082504a00635590f61827ac2bd62e3d3bbc835cc2ee60bd90bec832b411d61f4b18248e80417062849062e931e42d7a16630bde829b43d2a1e1d05a39a00e2f361e870b1392b72a0070c010bbe89b6c3cd6096b06b5835cc2ee608f3054585d2c18561e9b0f8d82d2474021f59065687e4c2fb20865050982ccc14da1e1d05a387d1c2f360a5b05cd85c1c148251fd8f2a87f52c3fb0801397e87822fdfb1e93063b87ddc2fee4d80bb7ec20043c12089d0f4982b7419060a83387e9cbf62ea20c110b08988b415121fc104129e3f44db6096b0bb982b2c147178fd8f61827ac1ae60ccb051c5c3f610021e090ae883244132216910544988b43e8a164106a09d5f43d8609eb0af58b8f41ae617730bec87d2c60923a0105c1999f4d7a1757d936d879ac12d60d6b06b985dcc11e6174b061587a6c3e363a011e6f87e4c2fb20865050982cccccfb398105368296c1b0e1f74b53ec22743d26753d0bbe857f44db61e6b04b5835ac2ed60d730bb9823cc2de617f30545830ac1b160acb044582bccda7a0bf529de966f415ba0c8305418234cc97a0d850ae885a44a19a1641311654ef6113a1edd325e836142ba216913236988b4195a16410b8e8d40c3e8d59bd8600822749d7a08690634831dca90a0d85052d831ec2f314ebd840087824c97a15d104c885a441512622d0fa28250416920cad0b8e82d1c3e8e179b052d82e6c158e6254b25ec200418021e09329a830442c225d6d0b4082a2414da1dc10fe082094163a1fd905a387d1c12b2179b052d821941736163b0b8387814148216090f60820d2da7b0909389e87a4aea7b355918908c98459a23cf90f61827ac1ae65a3cb89ec2cb42e5a1f770bf78207c123a1ff5271ec2d1c3e8e179b052d82e6c158e70dcad1ec20043c120ccb047582c6c574215eb0bb985a2c3e96483d329a950f6182216110b4082a243f820825051c520f610021e090f8e822743d2617430ae8832441322169105fa82a24c45a0a490fa2859041a820941171e8e8042db20b4905ec85f643f261e8305c1832b498f209330699831742e3a0a6d0b5e85ef4168e17470f4a85e6c10b61e870b1387b6c150e08910b5a82a0c95bb0b43047a5cb761a061e97069b87bdc3b9e1eaf05f782c7ce9bb16a90ffa93a141b0a78ddaaaa96376a90a7805052d9c3762e0e5794a86eded743e3e1fb3132c827ac2fd60d730b7985c2c14163ec9221a5ed76a6ba0c6f062b85adc2d52655ca9aed357416523ec9134c8222cdabb3931136d535766b722319136d8b342cabb715d1adc88c6459a226db0bbe9d972e2bb0b291f6489a641116177d0479835ac4db6765d860f91b52acbb09090f4987f8c3ce6544d2dd687e14148a164505f387f9c15ae0c7706a782d3c3b9e0bcf0417830bc3fea16a90bc2981b411c21e03309a93954141e0a5b0fa385c74163a0cad05369b474e53a09910b48906743f4a08a505948fb246742170b0f858322c2c820d730bb985bccdfe209eb0f4d8226c14c616c305998b9c2833b1e091adc91c34b86a2c790bf987fcc154a0d730bb985c2c2d16506d05445ca76f13a09d10bf98282c1ae616f30b8582c6c2fd63ec913b499034c569789d8f8e830442c2226993b8e87e947d92170b06b985bac13d65b2d28f65dc7610021e091adc91c342fe61f2506b987db412e6170b04c58333c2d02279b05445b47610021e092a0e85fcc3fe60a0b06b985dcc2de6170b04c582c6c2d36168b0fa585fac7d92646d13b496874182216113a36988b2b43b0801310e988b43f82640d1274588761002164106a09bfc474020a6311b087e4aa83b08010f8e915b4f7da16a51f648234415a2170b06b985d2c2dd609eb28f687f04137a622d05fe8350444017bed840087824c9da0d73054585d2c13d666ed0ae8830442c22622d0be087f04a3da0a89041282f2417160cf30f65828e2a3db1f0b064585dcc2de60acb044d898044ed256edb20687e4acddb08010ba885a44c8da622d0f858322c2c820d410bb985bccdfe23a010f4d8226c14c62b60b276c20043c1209730b858262c1636169b13b4975b42ea209910b48991b41512622d0f4587d142c820d4106799bfc411960a630fac85b642fb20b331424575b610021e090ae8830442c22746d0b40515b610021e0919308fb24ccda0d7304c582c6c574215eb0ef585dcc11e6168b0af9909b2ccdb08010f04827cc151609eb15d085c6c2ee60d8b2136d91b42ba20c110b0882184e8db0a890be0907e2c8db1e090ba8826442d220a89311687d14a0db0cb105a4581b6bf9a624d06d282e94c1ca0bd10ee8910d4f56a0d7315ac8a86ab75b089d2ed685b743dba1f97065b87fd42d52708caed6c2fd4db5b08010f8e822743d26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8391da4830628ae70c01048c829041b620b790afc85fc2a2e70c01044e85ba415d245c2af39c2c642bb96e73862d939ce18f61ec72d39559ce15266673bf7c85a4a8ce71e5b06335e9cef8aa1ee4ad39c7e649a2a0858a539c589446d17273b51189c02a4e717850404589ce101262230b1d5f1cefb9a0908ae39c85ec153d6c738f8d8f5a298e70c490bd6916cc3d91647384968215a88e7092d055b5e1ce12121e93057685bb4fd660cd2a839c7c4c2e2649f90491965e2bf6757b30f8e82bcc4ce22358abd9c7c7412e60d73050d87c4c17ba3bb0a5d9c7a4c3f2643b335e858ece14da2ddaa1d9c29b412662ddaaed9c2314e7f16db392d8834729b670d1b10185d6ce143216250402596ce1a3215dca2d9c24242f5a1f4915945a6ce3c060b8505495c6ce11421fd4a8d9c2b1c2bb961b38fb6829542c997eb3856983124149220daa759da7e4f72976b384588dfc495661f1d0f8982c8c7be20c5ca559c79ac1ad60d7304798242c111635f0ae59c24242e3a26eb32e65d2ce18b60c7b0f638daec7e824d150fcc5a2ce10020ad90ba082362a1670c01044e831a475917f338f0483514dba217c50fe282a243f260aad18b45ecce130a50e5160085e9c14ce179b06ad830ec11764854ae99c2c6c7ea26bd0a699c2ddc165e5533b0f193d42ca671fff3ff487d3416ee0b2f0feb82c5c19de16ef0477827bc199e16a92b1992814c3c55633862d8296c10ce2c0121ca568ce117626eb06ad8299c580152338fff95f94dfa674333ff487d3417ea0ceeba19c7ffca0260a1b048d835cc19e609730f95980cc3bea0a36b019c77d43ffe15f526bc879badfa71fff2be995e8c19dd57d3bde995b4c11c27fe8bde9d2f4ce7a657a30feb52f4eaf460b16b9e9d474c4b8a781328099c9e4ffd21f4d056682ddc165e16ef0477827bc199e16a9391187ae49ea551d3a0e995e8c165d41d3af6995e8c16ed5ed3b36995b4c3e9a0ab9068755b4e73f65012b369c5aa4c5a546d3848487a4c2e761f4712e082cb42e5a161cb169d534c11ae0ccf0fa68e86c426a7e630fa75534eef4668d2b269c3004106a1fd5064a8ffbad1a76f53041b823bc3e9a5295109a95454c4a6166eb7a9d4d4ceea54f5386c29f88aeea74023052d858ecb6a60d85237256d4e11ca2c0105338356cef415353849b85bbc3e9a5295109a835bcaa2a6252baa9c3004113a0835230287f52f2a77a5324a987e14c4a54953bf299c88cc4a60a0f055c9b94afca762530f5c9b94e12121e930522859141b0a33113a4a5e94ec4a61f852c095a94e3baa08950aee821f4c24562538f9c9814c19ca0ae50bb282ae43d726d3d24418223c2d2e09370b7b8573c2d5e171f26495814e113a1e9321f18320c2d061f530b4b824dc2dee15cf0b5785c7ccd261e050b5482424f4261fe30b8283414189e2701052d8776c2e7608fb38c99c88c111e16251fb95c64e180209093b8c85f4416220d11062482dc418a23881050459a4ed1260ce5057285d9415721eb9369e9220c111e1697049b85bdc2d5e4c9393308b34464c23ec91adc898c4acba7222b449c7a4c87c60d030fa985a5c126e16f70b5785aa4190a4712bb89c998459a23261220951c4e92260db30fd987e944ed2089f3b0982c6c3e361e0306b9823cc8426090b0fb98296c82aa16ef13188233487f14913b3099d84c3fc60b5139118e86c111e3ec93fb19db8aec27089f149d95972cc2709092c099e84e113e1e730f019284e84260a5b0b9d87d1c4781421386008316c18f617070fcc87f54106a08a13ce85104e4c626c22bc09c7b34a02558139d0d892c490271ecd3ff19404e3e260923059195542ffc70a1b0f0d92f8c1ae608f3045887cc412e6080b15bc898c43ba14be3850d8dfc41ae60973131850f8e12121e9324f182cb42e5a79e3369e8787411ca6822bcf1c5b943eca68230b0e5278ec3c61f652fa189702c3c75c63044e5078e2d520d85050457b8ea9c67ce33eb19db8e113a1e932f1182ae41b0a0883064182a0c2d061f5305048a204c9457ce3844e87a4c10460c2306c29fe8aa9c7089d0f499038c10460c23051182d4c151e0d8532d193e8a81c77d633fb1c22743d265e23055c83614190616830fa99758c17361f9b0bcd8216c168e1f7b32919fa8afac7088f2f115758e113a1e932f118220c19060a830b419928af2c70c770fbb827dc2fee09b72011836141572397abf31d098c179e0c2f06c29e98c14120cf12bd18333af4c70c3b0f1d85e6c3cb60b9b056387c1caf294263b2318207c9d455c63a0119670c14b608030b018f922c8c7089d0f4993a8c10460c23051182a3c1b0a65a327d19fe8e141257a331d1827ba9f4753a33bd1c27bcaf4754790f6159e8ee54a0c00a3d1c242416760a87062492e8e2f5a17490b5a54e8ebb4663a3861d85e6c2c8e6122aed1c58245d7e0b3b042d8791cc24565a385cd87e6c2f36085b061d82d1c17f60a093f518799450357ea3848482c7410523604a751c22743d263ec92f118220c19060a830b4187d4c111e0d85055c9928c3f36085b0fbd8fdcc3cca0d251b025928e3d8617eb0b798282cc6461e652e918300418760a3b0bcd8216c2ef60a87049c878e419220d210ae8829043fc20c95055a5cc8e141245230b0458c8eea460a5b0b1d9748e1412160922919548aea4741552a91d51e42ddd65238f328fdca8a470c0104788bafc14820d3b064a83304aec961238fb6953a2824708fb1fb95f88eaaaa50e4af11c24243d260d85244182cb42e5a0b0f0f0e82ae4d0456a23852d9008a94472feb221a5c88e3bb26ec2a911c7fd490456223852d9088e3e8e08672e11cb00469d56c238f0487744558216910544918d4458226db1f445a08ed92a1f46a411d3a1480465023852d9808e2e0e578ca011c219cd1857fc38600822741a0e1f07044385e6c3cb60d5b05cd82b1c3c76167b0520828242e4275510fcc5f70e1802089d0fea820d43caa1655044a9170efb4a0a40bce1caaa412b559c3ad2a93a14580217a7043385e6c14b6) (ReplayFast.packedGroup 6 0xd01058485c2472566524aacdd466c2f261ef70f57832e4c556096f250295e82a3371f3920cd5866e2c7a1fa2a0cdd6a6c10ee094f05178e4ac2c124c69242a979ac16624bb8ad4ddd3ac15426c9b2e4d9f26c78321ff52bca5f26e12ee57a0ae4dd7a2c7b416c9b8600822742fca1fe5200d8e8dc125d789b85a885bc4e396672b230d9ffac2cae08770f7b832e4fc360aa12c8d9845462423cf906c296a2c10021e0914dc8203c3f66791b055c826dc59a232610421824447d926aeb04e15e46e72f6748aac8dd846c12ee6e8b2b2e9c88cf2c5611b91689046e3bea7962bf0dd07ac3bea641b04bb95974e44608e13cb15186e1802089d0bf287f943dae094f0f57832e43bea4023052d85c1ce036641b300d824bac83744eb15cc97a2c74363ec912c39bdaae0370aa11d1b937cac03708e1200dc7fd4e9857feb8efa983aabfd753eb15cc91054fbe61dd10f48836445fd6080104b9877cc2e1661eaa9f5c20043f4a276918909f7cc1636171b044d835cc2ee616f30bf982fcc19161dd10f4883644c3d7750b0b40507ae62425aeb0fd289da41636089b06b985bcc2fe60c8b2d8a56bae882a4e8ab575c57442bd60bc104c885dccc45a7c6b0544573aeb75a7482b675c210c19b14ceba2759d3ae57323a1b1f649288a89d71fa513b482c6c3e360d73047987dccfed560eb865c9ba14aed57f6b8bf982cacded709d5222587b52eed76ef31c9555dae1b0a7aab3db551daeef561608bdb5da9ac3eae09cf0b1a9e01480460a5b0b1d85eec18f6170704d38582414120b3134b5925ac3f667e6ab4b5d79acfcd5496ba0b585d3ce1ca79530517505ae9cd67e6bbbd5828babcd70d05138087a3a9cd750d1109a87ac4a2f208cea335c58ac19e60beb0f615a9ae8d56626b04b7949ae2c6a6252b135daeac2c6a746abe35c35043e8a69b0b635d53e418ca3c1aba35de01480460a5b0b1d85eec18f609a70b0499a4cef567fab0fd987dbaff5766933bd587dbc4b8a5012bbd5cfd042d260a9339e59cf54134659aab5d5c2274a356780520118fd0414b63cb939ea858ec2f7609a7052e85824152673cb2cd5c238cdb4a4854a4d5c5a041a826a50a8d5d7c2c3ede0d0505c79b42c4e016eab9bf082c7480160908ab55dc9cc171d66abb38193a2a8d5762ab2e555eaae12120b9b1b0289c242f360829223458aae3e3a0b030f1b8bb5ab95708010f04912ac18620a310f189262a89576f2b3c029008c14b6163b0bdd831ec134e160939e59bc9490a96f2ba37295cac157233d0ab95c7ecc7ff5672b867a9c02c14b60c5b0b1d85c1c3d8e7d2aa995d848ceaa6087d190f5f4ae13ea4d8b3a958595cfc55752bbc959f8ac3dae4a050eeb5e4ae9be66d8b3f155a4aeaaf26dd104128d112a2570a250f3682f228257548d04975f8ae1b0a762b3715c24bc11c24df2bb15c24248b961ef704bb968ccb8564d350407823841a0a160905048a9a4176d5c2ba69a950aad8570b710f1287fe2e8571f113ce5550ae101e1fb30470824242c120a09059882be416e22f49062492604176e49cb0f918286c2c360d730bb98272c2f9609b9126e52f2e3d622480b9e5c3004113a78a50b5c8fd04e7aa0a93052e825f42f3216c10af45172e725669cabce5c5eb4138a1ec8b4e5dbc94d0a949cbaabc934cae3971f1d0ee182f0c2f860b930b9b82fdc2f5e1e9d06c9832e4c9961e0506d282e94f9960cf504fa82dbced2a4882be65d132cbf161e13064f9e32ca99767731c955932ea19644cb85509e32ede4a1df520118296c2c766854a865c36148716704b3da58fb242e16088b06b9823cc16561f7329255ed2e10026a4b04b982dcc1ae617730bf982cac14360d2b0fd5859ac17a21dd104ea87b5416261f410b108327cc2960d91163c5852e3c121fff062a877d480466ef33c028296c72563f4120b2877242ed96a4bb425823cc2e56524b84ea87b5410020d150b4085e543dde1df53e398e4ac6fdd444b840082f44c1161dd0b425c202c11167eb4b825c2dbc11c2578b3bc582c4cbf170a1b0f0d835ccf7e5778bac928327aaf171fa5045285a947d926dd10b8582c4c1ae60c9f2d4a96eb287170cf504fa9022c16dd6d8babca8775a9b17087704a795e542e9d658b86378203c3ede549521f15a62e3fea61e2a4c5c34041612170932925862e10021e21060c5fa2e71ae3808af45cbfac12e56e8b8ffa825da9d1731213d45835cc2fe63a1b2d8a5ea2e2e166bf2ad45c2fd412ed6a8b8b1483122951716a706d385e6c3cb6428b8563829ecb4e55c8bba459b22e14b60c5b28455d22e2c0e1f471bf082c7412121e93378a8b2443d66290aa845d52549929608b8fa09e85281177805387992f52be17700b052d85c1c3d8e5b0b3ac29c3cc152a0834ad85c300418b60c7b0b8387b1ce5ca0a4138799c6cc2f316d0b852d9c02a9a176c6506245d42e3c120a89040888b043da216f504285a42e10021e6b06b585dac95660d73047985bcc2fe6090b044582bcc3de25a0b0b405e82e872a58dcad05c782418e24ff305445c82e3e3a5c0b05858dac42de64db2ae05c78243e3a09f10f7887cc418e20a890b85835cc75e2480b985883172e01709090b9d87d1ccac9400bb44a85bb4da495ff38f638269c75814ff38400878242c9217311dc487b42f7e708f30405910d2d7e72b992d8a52fce13d617eb06b985bcc14164434bef9c5bd417222cd10ee8537ce1802089d0bf287f943baa092ebcf9d008c14b61ec704d38fd04152616933d4a972cafde70835267987f52dde7095b10dc8af62ede70d430f1c55bce79720d98b379cb3446b7146f3855c929caf5e70b3319a885a6ad5e708350fea90bcc13820cbd31ca50bce180254f305cc8228414814cf38600943cc113954f3844e9c3cc106a1fd505cc82a5491e70d7d0aee5c3ceeaa2089ca879c5954a7f160f3862d8296cde2a2c91059289c2a9ee74705052d8316cfa49677385cd8316c12b6179b052d8356c2d4e086704e38fd04ace57d73846c9a2cc3ed16d738f9282414160a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x276938335219ed86a4f54b833c7ffcff4e0ab9259385c3aff4f1fff2d9385c3cdce60a5b0b9d825ec11f669273ad38347cd86a0d2d0f3585dac3cde7da786b985bcc2fe60af32a835d69e3ffe09fd136d87df43cde1e6b04b5835ac2f9a0d730bb9823cc19de17f30615827ac17e60d8b069587eac3d36088b0f8d89d5414f61e5b0f1d8596414b240a7043297c9cda8e08c50bf887e4c10e21e630f36944ac189a0a9106c882152814f56ed21a39ec92be4f1e0913e08331412921f9327928798c2cda0b32ad93c7ffc3bb24b27bb7d879bc1a5a0d1f3faa92c0c8e061e6b06b5835cc11e6174b0615827ac3e367026b493c24243e520ca906245449e12126a27067287ca419520c49069d85cec2f360a5b0fdd8316cb44f1ec7346d5a89e3ffe7247068f87ecc4db61e6b06b5835cc11e617f30ba5830ac13d6088b0f8d8fb249b8e170f3813d3f1c4f82082504c8821942ba217590b6153f1e2c221f450ae8821942fb20c2539fc87e4ad78f0d45043283094178a1f931f4d87e0c1a463971043c5371e3bb20ab938e38582418761e3b0bcd8796c1736428ab8e3c2cc4c38d51c7856695caac38f16592b238fb243ffe59470bbe89b6c3cd60d6b05b585dac1ae608f3067985bcc2fe6174b05e5830ac16961f1b0ee582bcc18b26e73052d85cec12f608fb052c9b51c10ca6b470fc795d1c2c2227c13d9285f1456e1574784008574417a21f5905e09f762d68f09090f5883124139227c121a3c5844fa8f15d12ea3c324494e56d47848487ffc1a8a1f450fc789f043d626978aca3d7a2c3ffe76471ed0879bc9bb6179b0fdd9391ce1e62754a723d44a4a4657647a5f987b0aac8f170b0445835cc11e609eb06b589b6c3d8572478fff85e148b0e1e6f29c38780c808d6c478600822743f620a4106bc8268cbce61798ac23c3004110e7fc306ad85b042cf60858a023c57d49caa613b052d9934c10ce0d070f8385e6c3cb60ac706d3999ccd3657387a33582192a70f7c550bd38219c14ce179b052d8356c187608bb342a5961e2bea64d2a2c3ddbecd60e51873e2a8219c14b65b06a8c3c7ffc15724f712b2498a9414121609175f833bc2e9a3e9d1ace8c082b50f0ca5132c5aa1e3e3e7aa90fd9827f498916287848487a4cca0e0b2d0b96822b4e90f0c010efa87874168e17470fa385e6c10b60a5b05cd87a1c150e163b050485824ce0e0a4106608e4eace0f0c01049087c8416e95b07855c9d2cad60f3b190f35835ac2ed60d73047985bcc2fe6088b05798fb24aa0f3da1395d5941ea20e177d055c877d4a6b64223052d939caa20f435b316d82ae48dc97e078f4987ffc2b860b53058f8247ce40e0a9f0fd9827f481760acd115b5c81e3ce6217b0efa994ea840f54070ae187cdc175e0b1f1ccc82a3aa80f08010f8e87ffcd7f615e50ef285cbc115e0aaf06d79dfec2efa09fd0437879ccdcf577fbbdfd879ccb2f6714918235efee10de0acd18235afeeedf65efb36fd997ec106e0ab73efdc27f4159a435ab6fdc5a3c161e09fd34b490d6acbf71f1d1c0c947ec1b3a0b030f8f827f47b3151fb9abc87fbc193e6efb255d57bee3ce65afab77dd8b6cc6f676a8bb7dc7ffc143e1e1f051b8e6642e1d5afb8400878243ffe637b0618828c43c620837051b878dc2e6e0d01058485c24d1f665252cbd98522d1f7177d1d8c9c1ec3cd6096b06b5835cc2ee608f306d5821ac13d61eab0fd5859ac19561f1b13b49cdeeb12a687b203d58dee92f61fff3abd915ec143e1e1f23045d5ee17de1fef1c5082c3a8af7435b21a4965eee0f651291fa0525ee3ffe177d2f3d8287c3c3e29990b87579ee94f66e7b8efa9088cdde63cb9329d9e01414b6163b0bdd91daa94f709090f4982cb42e5a08ad048e877d4168e1f470bcd8296c3d0e09a739ea8f5441525687b8f8e85c0c1869707ba634944a4f74a6964a03dc5f5c1aae57bb04ca8b43a9f773da11f649fad2af7708010f0487ffc18620a310f1882c242e1217d730a49741411aa30d8aeddc20043c121f01057085b84152e169706cb8215c76321e730f35825ac1ae617730bf982b2c2ba208a5235d82ae465b61ee6a35dd6994f5770a5b0efa9d22ad5770973396d52aee13fa435ab95dc2f44f56a1dd0b15dc22743d26088305418234c71b60c872b8a85a1ac97708e13d319078c2c120bb13fe1820d44fde79c33879502ee62423da12ff557cee152e0d972bf253cee2ef20a4ebb9dc5e6c17363feeb39dc782412121f1d062498f6c139208290b2082a243c3a0b450656829e43e1a1635041e85c52ca77090904d382e9c5cf60a5b06ad87d1c12762b3ab09dc22741736095b1d9f85e6c1ab60d0704e39a7e4106a1fd5044a879f42bb94a3b861d878eca477179b0f2d82b1c3e0e4eb2ae1dc300414820c950eea8341c3e0e179b0f2d834ec3c7664e8a41dc282480761e3b0f8a9b76a8077089d0504830ec3c76179b0f2d82e6c170e16470f839d54c141a1dd504a6878f46fd563db86008242417360d3b28425b76ec5e21dd4a6edc2e6c1a760ac73879969cc14f61e5b0f1d828242c122ebf29195876e19ea62db3f6dc27d4e0160a5b3c0293a142c7617bb063d8269c1b0a7cdb23b587dbae5b7088b1f649a12ac5b71e733fad9ffa2f9b737ef17025736eede631a2b66dc2fd4a4d60d8529ad955549ee65f5b0fa6954cad1b75fa5042c5236e18f61ec715f59c3ccbf4940db864883282feb708e521d257d6e113a1f6d058e82d1c3e8e179b052d82e1c2c8e0ac70b8382834a655535b862d97454f555435bbc4d836cc11ca0ae51600879cc2f4e0867053385e6c14b60d5b061d87eec1a0e0c5b0f63822ecc8b60cf504fa9c96c9be63c192bd05196e18020a55228a82bc4f3a21dd4b92ddb8ac7256625b8470825da84b7549504b75f16e100276b30b409a42ce415745b8fd1833e2a8b7619b044e5916e3e3a479b0ee182f0c1726173705fb85ebc193e1e13050d835cc2e160cb91f6497e2c154257a0a3cdc20043c12559b0618828c43c6208890b2b87b5c3c6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f8f04879fc5c4af244e70efa8284c2d861f8336b987e4c16b20b330f368574414da0a89323682924195a24fb06248dc6c1a394f8fb7398296c2e761f470433877d42d8609090f4987e0c3f2609330f318334c175a0d1d053685bb416660c4905249ec92f31f0aa12cc7cfb24e575698fa8c78e4acf5760c5aa8c7d7a3c19ea7649266a95a3abd1f748b29ad8296c18f65a26ab47d423c1972708f136d879ac1ad60d730479827cc2fe6088b26479d23cb4aa174ea647dbc3c1001748fbb0b8775c121e3ec9298b834143bea56aaa447cfb24c8ed708fbb0b825baa11f1dd937398296ce9160bf52b875bc3e2c02090104308bd82ae1f1dd70f0b825bc2e9e1f392b2385fd47d925cd6a987c300412120db10f588f5c2ba1f550f3687c296c10ce79f72f075543e18b65e0eb287d6a1c50f1450f8f358e71c1ad5590f8ee79e45419720ab91ccc8283ac21f0c010484824c42c115e0f9c95965eadc1f0acd0eeb5383e72560c5b198d8296c10ce2c013bb59ffa2d41f0a1704eb91752e41f0c0104848778417c217e70f4b8245c13ea2ef904f382ae494e6177b0fbd85e6c10b60b470fd39708ac01f16a9047082274bfef4223052d85c1c3d8e70f30fea820d42caa6b96adfbc7bd474366476a5fbdb36c86b573f7852d91b4ce01563f7840087c745e02089936fbc35a412d27df8bafbd6154abef16e530ca91b4a8bef0a43045a5e7de1736095b0bcd8356cbfc971f784f585fac1ae616f304b985c2c14162b20a77bc32b4169176f78f49825ec11f61607043382964b9b61ee4a57bd1ed417a172f7844e85874168e17470fa385e6c10b60a5b0f4382b1c150e09a71fa085a4c15263d510aee891843e7a08b4a07bd3ddc76317f77852d97dde1212173b3b3b53dde3cd60d6b0bb5835cc11e616f30bf98222c15e67eb4b9bbd1b4c804553778ffa835bac6ef0d732d8b50dde97e616c2bebbc32943d4a0ba513b48cce43e36089b047985bcc3ee60c8b13189fad2e2ef09090f398324c2d4e09a70bcd8296c1a7676778fa391b4c478166778b78859643e725277054f9db5c19ea66d6a93bc7f8c3f660b513f5b91b5cac8e1f551f6487fd4c76d6477842182444ef6e48770afe99aaa90ef731706b9879ac163626db1b0c9a65cdcce44e739c35dede10020aa5398b835cc12e61e6b136d9afcc89d20bc124d558edee4460a8f0f8c986dc1a0a0a4f3ad989c043bf60bfb052d85e6c10b6173b061d87e6c90a961b7af7185df4b9ad7eb7867a827d42ede4ab704f791adccd6f0d05229b51adec86e453706a287c8c996d4ab7b091829543eda1e4729308216c11e21f9b2e1d532de131a1f4d339b941cc7bd61dfb050d8586c2f360d730bb9830ec13960b1b0be585824fe660b311f4d821e2ce6f653328398f7ac1436161b0f0d8fb241ae6177304798272c163617cb054d828acd78e75b30547514de149e6937177e85cead26f090913808296c2b767e370bcd9275afc6f0b9b0efd9215414761e3b042d8796c13f61f0732c3908dc3ef208f9063285a6410094237848487ac41b620c4931ed85bb43c4a29fab21bc5d0c2efa46d50fa19084c3cd60d6b05b58296c1ae608f3067985cec12f608fb0b4387d1c144e174b05e5830ac1936088b05a587c6c3b960a590b218fb24e3ae0a4f2aebda75c2f360b9b242a9b5d4c9a569d784849275e18762668b8ebc3514d78e08650547831643b8a5457056c53b5e53b21fd4bb6bc79ccca760c92b36bc2fd48daf7e070bb75eb5e1802089d0bf287f943e5e09af200d824ba85af0bf53a455f35e3fc215d0ae6bc59649b2e26db2b23879ac1ae617f30efa97d5c121e0d6f0b37824bc122e176f31119b9cabeaf0c01044e9ad5c2fca1fe50b0b87cbc135e1faf200d5ad5e12121e9336ab9d55c165a172d045687c5ce90d6d5784f382a3cfac57557844e87a4c972e1e650b3997e5cccae0883064185a0c84260a5b0b9d823ec2d0e1f472a2b8baf412716657844e85d0cac2e1e5d21098296c2e76097b047d85a1c3e8e0a27052c8590cfa8e54578f04824243fc21611054482724189217ad0f0e85ad42cea1e75049c57e5e113a09970fcb9088c14b60c7b0b8387b1cb72f6ea922925ae5e112a15dca5cbd765c132e1f9721118296c18f62754aecbc24243fea4a12a6cbdda5c8b2e565d06379d20a8b2f0843048899434d32f08010ae882f441782622d06a09299c1a960c5927b39b3aaed2f1e930487835bc2cde092f048b85dbc3ede6e730f398296cefca65892b24825ec10ce41e325458296415261693284b8334c14660bf90f725425e3d260b250f999048afe2f1dd914cc98c5ca62e61170f399ac5c1ae665172d8bc210ce62d6b178b8582c6c8fcd731784f585b0aa62f6d17136d58c5e125a1e2d3faa87dbcda2f1e6b06b592c0c8e064a16b28bd59742cde6ae727f3973ac1ade0917373d87dbac22f1f6f044f82a7c18ae0c6f060f9d85e17ea5617aaaa9722acc2f080105e0988b42c820bf528665285e1ae608f3061587c6c89ce6e6704325705e8fce0b1b0f8d835cc11e617f304f587dcc1ad64fbb2c4a9ab9c9fce6fe70b378307c1a5a565cb7f3deb9ce2cd4fe78f4982d4c153e52e70bb751f9e113a1e9322f385b743f86082306a982d4c3f2e0a9f0449824b4ca7665e705fa85dbacbcf1f5521035179e3c1244e733b382424dcce08650615858ac1ae60cf304b982fac9f765895357398b9c3f127ae7862b94b9c122d6ae78f97831bc125e52e7849696eb2c5cf09090f499dd9c165a172d0456859bc183e0d2d3a435139e3c12172504128309415121f930b0887e0cca1a15d10bec82b649ecf3f890b615dd9e3c125d6733b3c5fcc1416333906b985bcc3e8a0ccb0bf582a2413224af5061c5759edcce08650615858ac1ae60cf304b9879ac17d64fbb2c4a9c59eb3aa7e67049696eb41add7e67acea824b4dcf56e678f04823143e8a0a8904c88574412b21759122d9299e5fe216c2b933c7ffc2c3e091f064b832bc3bde512705a69219c1ad608f3044587c6c7d92) (ReplayFast.packedGroup 6 0x17a70fa39f5faabff17293adf597fe2de261fea2ffc7fd4b91579ff86738305cbe760cf5211193a14a04561ffb37f826a419ce09570b3b935fc86b61e2d04bb59bfe85fe1767060b97cec19ea09f50f0b878b48b2a4f52a17fdc3fc13ca09d7247f878b4f1fd74ffb8d28b00410ce257125025e3fe1b0a08e138d29757a91ff3c7939bc5c3fe190a40fea87fc78b4179a0a6ea07fc30041212697f0498834c43cae4d7f05eb878b410120c3b0b1d85e6c14b617a70fa38b004faff0bf51a75575fe15221e712895535fe13ea572ababfc36a4175217a90fd4829dc133a6b3eb4bfc5964b97e55bf21ad97eccf4fe1e2d2f3fc2f3414de4e7faa3c941cc14360d73058d8f5a2f4ff0c010484824cc3c5a092f05e6829bca0e60a1b048d835cc19e61e6b04a59b6fc9abe1e6505b28b004183a17a70fd38219c14ce179b042d8296c1ab60cbb05fd8229c18b616fb316f822ec1b7232a91f0a87dc42be20c4917a982902db7f3cf931fb536febf6675bf93189f16aab7f08010f8e87ffc13520da905d485ea43f5208e7052b829dc2eee08f70b7b826748d7e1e76ab5fc316ca92a48daa35fc78b4d67e1e050682836dc11c25d5f3d998799418e64d3eae5fc20043e3a1fff0faa91f7c12660993249f826a41b520ba90bd487ea411ce0a57053b85ddc11ee16f704ce827d4b34a1eb70b7892cfcd67f0d85127552cfe3c0a0d0506db858949a7e392b218a8d8cc6c554d3f8f4982e6c18b6179b052d8301c10ce2c0114d1524fea27e09f539bc544fe3ffe5e3f044b828dcdfbd5e3fbfef958fccc7e1ed737ef558fe13ea5f3ab31fc7a4c13ea56472f4595f7c2cae083721ad82f342fae57a30f31878143e4a0d050bab98b7c14b61df50fa38219c5802703f866982eb41a3a0a6d38285ff7e2d2e093737efc27d4ac8e5e8b2befcfb24cfbf3da13b2351f7ea7be09370b7b85abcf5be09f539af54f7efbbe3c7921af94d7afbbf4ddf0fc9827d47fd54ddf8fc182314b3be71df041b85ddcf5bd59df8fff828dc11ee7adeb8efc20043e3a6edf06d485ea413ea27eab76fc7824f5be1f0921ad82f34d9be17d6bd6fc27d4be764a4d04e19591c438e7e8ab16fd0c94bbdd42df8fa38219c58d20cc2b66fc27d4be76435f29af9591cbd16735f22878270c13d615eb0ef5835cc2ee608f3058d82eac3c361f9323af9954442b9475f84008782418621e3104918cb72e6bf1f832c7454d7e100235db0f8e50d7e165623a90b955757e11c21e2d23725357e3bae1e170f17981bc3bb2529f05508e4ac18c20b9b062d85e6c14b6535d065d87bec168e16670b9d8219c19ea748b05a682f343be20bf105379d67c58d20cc30f04824243e3a1e830fc182e0c3f260b1b0f8d8226c1ae608f30b7985fcc14360d6b0645941cc18ba3ec9068285af412c60b8f28b98784c2c4641ef067c824942d8a0c491f948272419223eeabacfc24243d2609330f318309419a60bad068e829b42dda0b33062485a6c3d360a490ae28aca41ae617730ff085fcc6a361f0b06d289ce4cdf1529f8f0491b94169a0bcd053797c7ca0e63deb050d835cc1636169b3f8f8798c184a0b330f3682a243e8a6dd0bf8fdd8143f255f1f86d287c94154a0905068282e3cc9de0cf52ef78296c2e761f4704339147c16460b830661877ac58d208f30f318786c3c25451fb08f8330c13d62c6906b9824cc13264eeeb08fc20043c1209090f8e87a0c3f066bef0fc982c6c2e361f1b044d835cc2ee608f30b7985fcc15160a1b056587dcc1ad60c8b062e8258c3c26162320f782bb4124a0d1d065685eb4189209c905b882a247e521611064882d243da20a3904a089a6ad7df09330f3193bbc83de0d730b118286c3c255def844e8316c2c760c7b0bfd87b1c705262ef346d87dc41232087d1d688bbc42fe141ef8f498219c19a61ec52d2853bbe3e3a1e930f359af4418ba0a6d0b5e98bbc14b61f4704338b76ac5df089d062d831ec3d8e3829346d8577412323f00b277c78243e3a17432b2387b0c8e06355912e2827ac2bd60d730bb98582c18960ccb0bd582c6c2d16084b0fa5959bc3f060b830fc994e4418ba093338288784c2d7a1df50536879b41512535d0b08857441922646d0b48832b4121a0971068e82134168e1e953401559bea6ba08010f04931bca7221e13049187e4cd7a21e6d0544858442db26c6f86a087da298df08010f8e8327416461e130f3187e4c80a20991051c941be3f820c18b037c243ceb5e564723d791b94169a0bcd2a0c972bcaf4547af85508e4ac18b61df5052d8fb2497e660f304e182d343f060b83389795542eb5f0cf50f8e902bc8dca0b4d05e6829bcb95e50732a3c8286c1ae61e6b058d8330c17060c5d0b5e82864a55e0a5b0b9d87d1c10ce0967369754abe113a0c7b37398fc04af495caf844e83414e25e0b8f052d8286470520cdb063d9b9cc13321f71049e949246b3540af9c9582e6c18b660f30bcd8296c169a0bcd05a38599c2e76086705379c4bca0e65479050d835cc16366d2f8f499d81419861f9305c1824ccf0e64bb30669877145e59712f868282e3cc25f1625050c9dbdafc5f09090bbe827f43efa0afd34c782d343c5a0bcd36aa8775c3c2e0b6f04b785d3c14de1f39136d879ac12d60d6b05b585dac1ae617730479833cc2de617f3054587e2c2e960bcb0615827ac14360c9b06c58292c15961e9b044582d2c3e361dcb05799193c19ea1f431f649633ca59e090f062c9f5cc15b20bb9068287c8c3fc21611068999be415f21625050c8298c13923e9b1f0d821e414b60b310b9d85aec3e8e0867263954b3e3d265f4f21928296c3e8e0867169487e4c12661e63061298ecc166558cf855285c94118a1f453daa87e4ccdf20813392457d3e3c12654f0fc98798c184a0b330432829b43cda0d050544858442db21e690fb48216419620c7b05a48296c195a664eb2a7c248c17a60cad055699be4104a09910432828e4120a1de930c587e6417920c7b05369b452cc9f1f47068e5193ef31e1e09048482d447d92))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb793082ae4141e3ec94530834159d818a61b5e3b3b03e4c30c01044e9611dd08208350fea85e6c3e2a1f210fdd8e3ec3f32085906be945cb98c308c33ebb63186106a0c953ee16d1863f668fc0ea30e918419ca43e2f230c780c2c5da461c2309b4f4c3c58461857290f8bf0c3089d0f4987ffc1a060883064182a0c3ea608d30b4b824dc2dee15cf0b5785c7c2cba0b5d05298794c2c3e1f390b54b6e839f431ecd136d879ac2ed60d730b798242c15e6263104f8822c4d215bba1a67c85dabb743fa2106c298aeded42b3a10f399f1cd8d41b3a1844f83414189e2701052d85cec2b76168750d08282418760a3b0f1d85e6c10b61e5b05cd877ec170e16470f93827ec164e1f07050687e8dc3425f77211b9961c8cb61e65067c85f8c2d321604f0d0c2d94beeda1a186008242416e21f71062494c3c2f5a16090b5a830ec2e2221a0fb50f04858d42089f5e5087eccdaeae320e350c30043ce65f773e288296c2c760a090b0491e8caf42085b069d8261c2f3667a3064382904192a0cc1055a6f2861802089f0fd9b8c8418760a3b0b1d85e6c10b60a5b069d85dec3bf61e8705c38591c3e4e09fb054382c9c141a1fa35590b7c8414820c012fbb879543cca1775228a834842fc61604ef90c300412120c950eea82ad41982171105608312413925f77052a8799416ca0ae5329989bec19f2344506276ac861802090933d182904192a0ab50b88b9883c6430c01050485824e6460b310b77994cca0e63deb0b0d85dcc2f961e2b05d5be484148267a306b88261c10b647a2fc90c3004192a0db1066085ac4189e0ab50f918321c150e179b042d834ec2e8e673ae090c242417361f9b062d85e6c10b60a5b061d8321c130e173b0504858250c42e6218624820a42f921f74c310d2e8c1211fa21860085df5ff82089f2cea879ac16d60d7306798361417961dcb6810b60843faa658705cd85e6c18761fbb05a3828242c127ea30f9082cc415ca08590f3482be416e23e9b29878ac0c189dd821858387c1c10b61e5b0f1d828242c120b7123d1740861a0a0c4f13808296c2e7655d6c010c2dc4a61dffc18f3985e14906a437567e0947f4a459cfc1bfbb85c1b1f8309090f49a6f04165a172d061b87ddc3e5e4e3d7de0c78742dca161cede0f6104168d9bc1d9e08279413ae167706a7b06050781b3c1fee0826a43cae1fb7053bb0f06ebee83c1df409878bfb83cdc10fc28779c19ae087704a7a4b039b830c01044ea97042fca1fe50aeb82d3ddd01a5c1e560878141a0ad9c10470b2703b3830c010484821041b12600ee4e0c30041212089d5760831a42cd20c7705db85aa480464981052d85fecd8565a3306246bb06c01ecec186008263cf4c616a920f1858243ee20db1052082e6c12b6179b06ad8341c138e70f33ee172b0745820d97045b82fdc105e92c1ff40957dc8b29a2c1848487a4d90820a450b228791417ce08d7056b831dc3b9e1e890b298254c2d521f3904709e98c83c60d850b04b4905d082179b0bed87bec180e0c8705a38309c1a4eff410f8a8990415ca64baffa0f5d043eda1e1d058e82b94992a0a5b06c38295592821dd4eba0c3004199e1f4d2839aae041436161b0f0d8fb241ae6177304798272c1636169b0be582a6c145681410f0e82c7415ca4c95052d8361d92821dd51582820d43caa70f30b638271c10b60d5b05fd8229c12b617e305209d6cc1b620a0f35e38263b92830c95044a82cd4fb861fb10fd199c1c100651730bbc6050614daf2410f7282fb5cc820c95044a9f70c3f621fa3040185de43ee25172f320c30042e861dd5041a821d4a8b61603045a832d42c860cc1356087ec3e4830ab95c208283ba4830d070b8385e6c14b60b9b056387d1ce1e65847057282ae4163a76550507829b4beb60ccf3299941cc14360d73058d85a6d708339b13f8f761062f360b9b2a4a7a10617360ac72bca721063e72e04106738255c2d5250b3474078107f302c3810418834dd01021ea90f5c9088c14b617070f639c3cc113a08350fea822542bba0d7d064287e6418f60a5b0eed8df843e6a1fd0d5c0c7c742e16088b06b9823cc14360d6b0f8982c8c9015c381ff40820042e020a975f409008cb3860a5b0b8385e1c148e09470f639c154141aae812f74a1607d20265fefcc0e66042ece55f73cff66607a3020d37604085b948da60a5b062d9096ba303a181041887d850101a181aafbb0203830316a9274292813fd034bf75f40c339493c5de818f66936fb3d03179b06437ba062d52601ad740c227414aa6a52c740d0d6dcd024223052d85c1cdc55e681860082424113a1e9327429008c14b6178705238251c2e4ea0810434829a413020d5d2d19b8205a1021f150f569806c14aa160d192482a34136217b10431831242ce60a33041985bb4b9664c550ba38216c3db60b7b05438224471b609d9053a82995ac01d0818506986ccca65e0818678994cb41034a0525fb70206b0aa4bf6c040c3004121208410620824c41a62098906c485d9c3cae0cb7628082d343d9a16a906c2bec030e030cf521117ec079a020809061d858ec3c76179b052d8796c158e17a70fa3829ec3e0e2c0104709c3cdba020cf51a7577406113a72230ffa96e5c16adcd018bb2820242c760a5b055c82d5c84460cf5391171406bf6655ff06c285aa4c3fe0ae53bff7a40619caea00d480c7ffc13ca0a170b6b8275c2cee0d4f0b97822bc2d5e0baf0b54bb8043c5e0acd247f7b8063eaafa0105a6ad80411ca74fedb00cda248115d601848482474168e179b069d87aecd515fa01b2ff82b943c5a769534c57a80610021e096a0087c0415c216e10f7097cec13ea1e173cff857341a2e5073050d8586c1ae617730fa582ae43dce5db3122d750063c12800126bf90d6ca1fe50731ef58286c3c363ec906b9823ccdffe169b05158c164bcfe1e630612821949ffe0b32c000c20043e3a09a93abf5bffe3c5a435aa7ffc79b465e177ff86008242412620d310bb38795c13ae4d7f05eb878b410120c3b0b1d85e6c14b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb050682830b4179a50ff182c82e3c2d725bf75698943743d860aa14b98abcc6168e1f470bcd8296c1736163b636865cc61212bd310bd387e9c10ce0a670bcd8216c14b60d5b061d832ec11b60bfb04538316c1176e2d16168831241a3a0cad72e86f4c63d262c6904998798ce07dad31c29882a84864a0a5b0b9d85aec2b761f4704338259d0e2185318600b0e4414b60c5b066d858ec18f615fb0bfd8241c3d8e17270653b1b4500620a6d0b76877b415da9a310bf887dc414820ae922b985e6419f2545b0569af0c42f4e0a670bcd8356c197608bb6168668c61212089d0f58857c4a61e0c49048c834ec2c0a179b0bf185b6c190e0a5d58186f0c6180217f1043887dc4148216410574833e42c46a4310f319ebcc3c25a431840087e4c16361f1b06b9823cc2fe61f730b4085a44dbb216114ae86c0c61b6215f12987822442d2a6db31c54600c6100209090f8e822743d260d1d065685eb4175ae5d10624822ec1ab60a670669824cc58d2ef910fc982c6c3e360d73047985fcc14361f7306b58330c17060c5d0b5e8258c2bba1e130b748588c19f20b312987877042d02ded10608826452ba38cd10f687974613920b71157185fc43b8209190b2882cc42c0a38a90b148298c2fc609bb04998216c3f4eded104918fea43c262bc3054d77b4610021f93580882c6c1136168106b985bcc18220a8b064582d24cdf1c6d1848482d1c2e8e179b042d834ec3d760abb6168b8b4418920b710b148594455c5e2d1860085eb539a1c2d18600824242dda1ded0624a73463d621ec90b888e70c2fe18cd1848487c74113a1e93502882c6c2e361f1b044d835cc2ee608f30b7982a2c13d60a1b06c582b2c3ee60d6b0645ab2452ea216ed0ef682bb418920cd3069d85e6c2cce30a90aee85af418ba0b83066165d4612121e93068e832b4175a0cd379a88312413920b71337c85fc416620b48f9a8c200418021e090f8e822743d260d3b0bcd85b6c19860b83062e828e4187216bd04b182ef42fd21de90f2c857743c2616810b748588c2c82094105a085e64173e0cf904488290416921e3d0af887a7ccdf2085f0b0282d7c3e661f5f04af85b7c2ffe15df05ff820fc3bfe093f0aff87cfc3dfe16bf057f856fc11fe0b7f04bf829fc2f7e09bf055f85cfc3c7ef8510b3f835fc3efe0cff0b7f827fc3cbe15c906cf8777c2fbe0a3f0f6f82cfc11be08bf04cf87afc16421dbf063f8317bf0a30c01043f87efc3b7e0c5f0f5f82c84117e099f059f8237c147e0bdf0f6f681463d26af91068e82eb419a6093316348f5a3df231f8306616be4612121e93053685bb415da0cd3056987e4c3cc60b330b4d87a6c1b360d730bb985bcc13d60a1b0f8585e2c19861e13564887a0c2c4630c8e1c8c24242e7616bb0add87d1c10ce09674388833442da2ce91574882b4c175a1f93068e8798c14da16ed0599831242d361e9b04cd8366c1ae61773067985bcc13e6174b06d5821ac16e61f0b0f6585e2dc922288156486ba4746221e92e748c24241636171b0f8d8226c1ae61773047985bcc13e60a8b0ba5836ac10d60d8b056587dcc1916e49105cd85e6c1876ac9106248272416e216ed337c85fc41a3a0b31277b6b246149217ad0f5899be41a3a17f105369b933c92308010600824243d261fff578883124149217ad0f5887b242e220d1d052082bb43b820cd30b4082b4c12820d4105a085ab42db223730f866bc4610020c0105b885bb42c52165105208590410c21fc1051c61c4796220b1b044d835cc2de617f30645b3443962309090f49af444189216ed068e82eb546230cd3049987e4c3f0642dede88c7a4c2f5a1eb1068e9d67c7cc1cd118484a144418920a490bd687ac43d9266f90ff089ce30a2309c905b885bb4cdf216290b08832443da1c9118484877d5dc221e050582834149abe0b8f056298b7c14b6173b0b5d8581dd821ee11b87f82d341b0a4e0f23727d84611ca0ae516008219c14b60c5b6d089c3fc169a392b316d768461a0a392b2ef782e3b54233ebd2e5f72846ed521e13050d8786c7aba0d73047985e84d575c211ee08972fc169a6a0f23727704768226e0f2e5f7b04798224bcb0f727304612120ac53a1591c936823c41118eb750463e3a179d3543825bb482309cd394a71046169a7dfac208e00442efa46d50f359f69c2ed5e811bc0a8f68495edc81184e3959cb10231df57c307c0463feaeb60d808c25cc3ee60d730479827acd8e5c01184fabbf8300235e8b33ef7ff862e76160704339a49cf4e5efe1af458f684e9d5cfe19f4e87b0b1fc36d0f2d327df862e9a0ceedbf0c7ffd01c20d1f73f0c3215a7c2bbe10672ba783f7c30ab92d396ef87d7c20a552894920ebd7c30a552894823c4b87670f3276b82e6ba7c31fff0677a1b8533c20ce50fff9e98c1572170f4af082e6c12b6179b06ad8341c138e70f34630657863ffe6023052d85cec90aa1f8f5cf0c35143e9a692accf0e2785d3c34c95052d85cecd24d89e1bd31828242c12e6e10bcd87eec1a0edee104e38356c12b6f6e0ef70c2274e1e608350fea87e64112a48f2fb70c30043ee20b71268082903cdc30ac774209c3ccb08d86e18fff85df44db61e6b06b582dacf4c60d730479833cc17960c2b050d8326c11161f1b0ee5b13843f1ed4e121098296c2e7669270504858243d62f260ea70c3394141216095270c7dc50041c4e18fffa63841572170f6c70cfb24d78d98e1a1098296c2e7669270f9187d341a260d4506b18fa6c10f20b310b04603872ec27c5505c2984edb6c21e0334d985a4cfdf20ac70bcd8341ccb0d97618bd38219c2f360a5b06838316c3d8e4eb2edb0c5a9ca4760da6f5b0f5184121208490fc28773c105e1e890b54b85843fc61e730bc2984ec9caa4a3b052d828242c121f470b8e87ab41802e46132698341c160e1f07044385e6c10b61e5b06ad82b1c3fb60da70b3d9a6cc2d266c470b6099753c2c3162f0fd9bf7044db6177d0f35835ac16d60d853d31835cc11e60cf30b048282417960c2b064d8222c3e36) (ReplayFast.packedGroup 6 0x1e5b05cd82b1c14f670f3346d623263ffec0110f376c3263ffe1e6f61f88347bc1931785278a683263e3a9d890ff1bed243f3a085d06cba46243eaa09f56978969951fc24207052d9e52410ce435b0bbeaae23f6939b7151a482794102e16770f2787ce48bfe1e2f1e3c9fa542de2f0492a0368d263e728348e1a4c7bdd27118349860082275c71284490bf287f94102a09dd060b87b5c3d5ef949067a9d22c14b6170704fa904abf2939a4921ada25242d9a092f05fa93234e9158949cf24824bdfc920bf53a458296c2e0e41eb0550937cbfc937ad70ffa85d84db599e499ccc877d43c1e510d2e59968cc9c9a0b470ba385e6c10b61e7b0bd382a1d3be20a5940c4669262efa1df53a458296c2e0e15d504978ec643cd60d6b0bb5835cc11e616f30bf98222c15e609091ed08fb243ba20bd10648968cc9c9a1fe105ba8e44467818449860082275f2e2086906348339c2cae1ef70efaac123e0931dd974846c126e9160a5b063da7e25bf1209772b7985df42d9a435aefc4c780cade59f89d7c4b3e23df130d251b7d6be2611c23c18e7c4c25dc13ea399904dbba424154256f30bbebbf8417661fa57ef86ee26194a1ea5199c824442ba1ab899c9582e6c12b6179b06ad85a9d90219389f8f887c3bc713087704a79532cac924f7120f1a55c42c119d89c544baa25cb121e4f04a7828bd87e2174f10a49722bcb13d189043787fdc10ae0ab7063787c7c193e0cb9314a87dbc13ea399958c4fc7c42d1dd1898fd9b86232313629505b778627ed12c50922ea706262e0acfa0c0c4c24241432162525399dbcc12a24d0ad744c20041902c3f10eeb7da263eaa0c01044e98a542fca1fe50ffaa6f04e916177d052d85c1c2ba9ea898b3b8203d87e2625ac544e4a242cee080f61f8ae8232513a289053babfc34513b9096284832e5c912086f042b82adc3e3e0c9f051787dbc13ea39990b4785bc5dc11e4898fd9a34242e5217057684b0fc412de1e170eeb82dbc2e9e9f090487a82249026177d3d5d9b9cb41130cf538058296dbe12177d373977c26c3b6435acf84e0c2419ea700b3c028296c18f65cb304638796d8e127edb21ad71c262efa26db042c879ac1ad60b6b217c835cc11e60cf305c782f2c18560c9b044587c6c3b966bc6c184ddc4c8e064b033611aee844db5ed0986d78f1e548221e2ec684ed424d52a1e2eda84f0fc412de0b6f4c38857f537e1c50984f2824bd87e20c6edc84c7d553211d909a5819223b32137ad73b0b7a4263e3aee0905ce85e743dee1eaf058faf8243e3e46e561f885df58fe2096edf04c7f8d17e282f104b77b826113a1e937d0485b743dba1fc304118308c14460b970f9b877dd27e1fa09a08db682374135a8b3c8d768261802089d5ff8827942fca1fe5040a8305c3dae0a7706c0825741972fff10497b0fc413ea0c6f0efa93934de4a748b329d972cca21a0a5b05a385d1c2c7617bb063d85e6c10b616090f3d85e9c150e85f14ef882965001280110bbe85a4d07e20858c004d751cf029fff18faa9eb5b7fe3ebf1237285df5afe2aff1840082a043feec3f13b0b879dbafe3a7f1354ab1fc43c5da7f1bb0bbefc38fe36e73052d90b5bf7e31f1969f887dbd37e31fb33f177afc797e21df5363572fc7a9e243b8c5f8c2fd49e29f3f18f3bacfc787e29b70e9f8f0fc563e193f185d78797418a66676e1f8c7d5572e183f186bc857a3fbe327693c0a9293495ed9df18f49bd7c41a860cd305d6917dbebe309090bba835d412a26885062487c44196985f18fd28fb242e16088b06b9823cc13d60d6b1d8c87b0be3e30d8558f8c7ffda5e20ab7042b8327c3e3e0d1f065c827d42d52b2f15a7882f342bdee6f11f64b0bc47b422d591e0779bc62e16088b0645835cc11e616f30595827ac3ee60d6b044d8c85315e3432537397cbc6dd0a6286d978c2d3569e1d2f1c178859941acaa8f17ff070bc681ee4ceac178e53c5e9e20cb904fa97cecc8e65dbad678c7e947d9223e9132c7d3c6125ab4f1a2ea98a1ba9e3177d41b8653c63ffe0a1f0f0f8225c146e0cb904fabc3c4f8aa08675478c296c18b6392b2d837c3c78ee21fff57b89c91c3f9a0cef7db885df4763272670f3585dac1b4a7da6d7b8c2a8499d63b190f35835ac1ae608f30bf98222cb31dc7718fff82d35b6e1fb71e0088d6744ed1db71c7f0bdf8336e31fff04d482b9c3cae1fb7053b85ddc11ee16f70efb87fdc3ce6a570c1b8c5894125a8d7133b982a4c72560ae325329fc931ae316a70bcd82e6c72564a8acab8c300476267f24d2b8c5aa4170a092d7cb8c77d4f3e5b971840087c743ffe1fe30fd9827f5e4e209a906d482ea42f521fa9047382b9c14ae1e570bdb87edc14ee1777047b82bdc2dee15f70efb826742d520cb904fa8faf4d67e0aa5550882ae43d6e27eb0fc19669470fa2b3cf938c7c7578e21dc305e182e4c1b2e1737065c827d59421bc71f638832e413ead410f638c5bc5f0e2a4715a3885c5dc8e1b4718fffa61c4112ee471865c9bf7b48e31fff0567a61c42d9df8718fff820dc146e9871f15885aa520e21f8505f38235c197209f528e3641c63e720c010484a1ec5176208310498834c42ece0cd7059b832dc13eafab126bf833343fae1df50fb683614519187b1867087d9c2fce09970fcb827d5f5621df5390762ec75d62563f4ed887d5c2b9e09f541d899aa486b583b185a682f359fc208ceeed8c2b9543619db184008782523620c310518878c4126e09f5370790d6c179a17d70f8e897143d86355904f5857ac1ae617730bd582eacaa0a3eb1196e646c613ea0acd18eb686c6ba2a62dee0d8c25ac1ad61773047987a6c3e3629b10fc96bac6113a1e930b6e87b7410460a2305cb87cdc3f9e09f55d58beac6169a7250dd58ecac41b0a32a105478e4ac3f36085b05fd9d6cb65630d85236b74ac611ca0ae5333b78ac63bae1e1706b782f5c12ee092f0bb787d3c122e174f0b5482d441972f61164888299412ca17650efab62c4169a4e0f3e6d762c70b02435b06d287c94154a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae50b5c82ae5a652088f604c959749d85c099842182445b212089f0f01a1c64e62e0d7304b985c2d4e325c1721bb82a955cd25894d38cd9bcccc2e44e8c38cf79a47d91fb19844e87a4c3ffea1190ae187f0c10460c23051185d4c172e1f970f9b832dc3bee1fcf05d782c7c3cba0c53048f832e5bb520bf50b54a5464170a76d6ca8cc2a7da5620c85333bb3f0412ca5f77255b9f1cccd6e0a5b04f79934c2bf617fb0bbe87a64ce6e4f3ad08cc7ffc2beaae190fc285f9c19aeba190b677b866170a8ba8d70cc7ffd2c321797045b820bd74321e1ecb0cc7ffd34321e97069b8773c143eba19baaa9cfdd13d19a198fffa80641b661fb30bd2a886417ce1fe7056bbc7a43d9da219e80ca60657032dc196a0c87fdbb833c419460cad06410de0b85780c6306619c2a419042b6d0672832d41985c2aff2328330c57055bb56a3483316855064710663eca8ba9062ba4ea3703316b70b54a0fa330330ce50bb2acda57f920c573d057c06613aebfc90437740663ffe0c970b1ba1da34033dee90f9c824243ffecfe90bc48325c1b0a16a949f473fa63ffe91e965f4828dc2c6e08f70f67822bd57d280e10fff8347dcfc20d0566b487e3b57d31e055bb472fa733d20c856b64830ed0f921e3ac9f4d888c18f617070f63b7b8307d30b85044e9395462f20a5b0fa38219c6fc20b1d0f018bea43faa08351e5c85a9c3f3208590bcd835f4197a51b2ccf4fc7a5a75256170472a06a313d30c5b71747c7a611ae1fb706a7b95a323d31fff0bb382f9c112ed3a93aaa836154191dee9859c8339415ca1765477473ba67bd63ec8c774c7ffc3d7216b9055caeba595d208310fb38235d03520a36dd74c7ffc19c2176705f39a62c112dcae98fffb0ba415ce1e570fdba06a411ede2e98b8387b1de2d1c2e98fffbb3a4142e09d706a79a62c115dece9848487ffd61d2098906c4858dc16aea4e93d4685adb49d31fe359e089b6c1ad608f304458fb258312610f2761858ec14b68700d874c2424113a1fff407485e24bfee0c96c074c7ffdcad2b7690f67b9da4f4c60d050b048282549c21f8edbb4c7ffdcad21ecf5bf079da63ffefb6972b4a1da701c20d1efdb4c300412121fff0af08778417c217e1064bbaf2418adb369848487ffc1b1216373087893e42d6d83698b9d87ced7ad30a5b0f2d87b1c57d670f3217c735a6121256bf42648296c2e7669271334795a702d2166f60b482fd55b520b470fa385e6c14b60b9b056385c1de2d370f36354820d42eca5b0b054a9d61382d31ff579d4605a73cd21f4f0470bc043bcd363770b85679a7bb521df543346b9a6100215eb0bf585dcc2de61f4b050585b642ba20d411743619a7d4d290690b8285ca59f42de80f534c5aa4a4464e8520118296c2c760c7b0f63a41a472561fe34c38836142efa26db7df0879ac1ad60b6b0487835cc11e60cf305e5830ac1936088b0f8d8772c7d92d069443482b94580246736384621a6d78e26eb242a82e3ba0d30d052b55641a61b0acba8f034c24243ffe0b4f0f97832bc125e16a904708361417ea4df3068385c1c3e0e179b052d8796c1a7617a70fa38df843c762c01058e9078cdc0a1608e5d4e86a517531e735fe47cea7b782ada8d9d4c7fd58781d3a98fb2a4ea619ca6c8b5ad468ea658020bf521ca60ea618b61ec73879939cbbb531fb37d54676a615721f0ef6d4c2ae4161dada9848487a4c165a172d7de06d6a62dca46d2ead4c2a7c18de089f50d4696a63ede16a978d489da43e3608f30fb9835ac763209f51ed0913abe35309f505e6857bdcde23ec94208686a62d5252235754606a6872a700b052d85c1c3d8e70f33f796baa63edee6a904fa8e6642d1e1df506c2bcbc3cd530b390b9cac6238d530c017a5482273f5530db3065287a94174a1fa513b48cce416361f1b044d835cc11e616f30b2587dcc1ad60c8b77948227c153e0c6f7854a92a43d5294a8fa54c31ec2e0e1ec73579652a63d720d854ec4692a6faee16a94454836153b120ab90b5cb84a464624ec30b47622a62efa59d4f854c33d501520ce523698296c13ea0c5b32c5602a6e01609f53e398296cc0461f6ef794c22743d26f529046e8337419060a8363948ad6479f2c928e394c2e1416a2d329419485df47632cc6106b7976b4b62a16a90470a34a3a6530cf504fa835bd46535f7730cabe18306537d770b54ba0441ade1e032ed68238483d68d29b30baee23ea53089d0f49a44a42dba1fc3041185aa42f0a5c730b5385e6c1736392b0efa9db5b92530c99589482263e2531df55fe46c4a610026df70f8e644a74252e12984faba04342530b850b54877d57f92092f04709eb5b3c530c01044e87ffc10d20c690b738255c18ee1f77067b827dc2feeba2905c2a28a37453080f61f8825dc3c5a5a8b06c2ac8a31453092d0efaac8a7d8520db30572879cc5802080f0bd3b0fc42f3609770fddae0a3d8539829040787ecd87e209775214b37042efab0293805690a619ca46d3052d831ed7053cdc10bbe8366330531fe3065cb80a412ee1e0339bbac0a614b60c7b047085e63c05309f51ccc826dc157216a941a46ff261802090976e4833842bc21de105f085f843ece0ae70bf38285c3d2e16a975e461f262f361e5b0563829ec3e0edee0f5e4f8f24122e4e4d21118296c3d8e5ff363648e4fbc79309f51ccc8279d8392c2c90fd38216c3ef646f2f6e4fa724eed66ef3329db572569923f40eae4cf2e5f3920a5b0fa38219c77b237e0fce4c58ec2f761ec723b566726fd2aeec8f4e4c97048da608bb052d8356c3d8e09a705338c7047e8244e4e0e4c3614bfe60a5b0fa38219c2d5234eaf764c2ae4840daec986008242412620d3129396db267256637aeb64c3004121209310698830238d93089d0f49a4b25659215dd0b51822541a7a0cd3055aa7a042f4db2c98f49822cde99192c9844e859542cfa1774e164c7a4c9c9a34eb11ad85d1c19a6085b0619820cc150e16b4fa64c7ccc3ee9b4c9856387b1c2f360a5b05a385cecdd5584c9861d878ec2f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf95a6c7abe63c5afb18d57cc22743d261fff0b78bb3e42dba1edd06a982d4c3bee0baf048fad36445a29cf98f16a5263d9f3089d0fffb63e419ba0add04cb82cdc2dee16af0b0f88b4509f30d6f7c7cc78b411c28810ec7ce7b643eaab1d9726cbc3e42cee9e28f87cc7ffdbef209e504eb8353c2e5ebed90457603e63c5afb19764c92813bef31fff57bcbbde62baefcd8d7bcc7ffc11c2d9d9508c82d343c5a16370f67834b42f9a0d1f067787ecd75728b790fc7826143e32f378c5bcc341573c1f379840082ee5b5728eb9050085904136a15f5057c82004113a17430608ab1e414ba1ddd0b0185ba4112aabd9052d8361c124e08677d3caa76412c60cc304f5857ac2fd6547906b985dcc2de60aa50f35823ac10961f4b05058c12580727d7306a08248c3da25d3379ec8324417b20a6d049985ef416861e95047a7e9e618021e830fc1a29e4157aa7393b9d8571b14f31f1d0f498588c17460cd3049987e4c16361f1b06b9823cc14360d6b1ba88784b58f30c010f0487c74113ac5b905c1b5ee414820b9b04ad85e6c1ab61fbb06838271ce1e615dd0b5e859541a320c5d661c82f542f321e6b06b58d56413220cd1060a879a41ae608f30f798222c11820cb1054475ee61212089d048c879543ee2a3b90650832442ca2cc390b5e8577557b20ac7052d85e6c2e760c3b12548312347731f5b046d82b6c2f36085b0f2d830ec3f761f9b0b6387fec2fe270f3346d85e6414ca1e790ffc716e610020c01044eaa7642d7a15dd066185b1c138e17eb2a3c8216c1ab616f305528236c12b60a0b1824829041a8209190f2a87dc481b61ed0c75cc20042beaeab90661827ac1ae609730b4085a45d672c0d8dd5cc36959dd1dab98672a0da4d24deab98f8e87a0c3f060b83521c835cc2fe61f8b0ba5827ac14361f690f61941cd3fb20aa50faca32e477361e12c65cc20043e3a16230609be2e43da2622d041087f057071f8b9840087c74113a1743064885a4417b2168105b982bcd602217730b79824cc19d61e9b0bb582ccc18ba0a6d0b5e85ef43d2aa7390aee85b1c10b609870f1392b734e7316030b748225417aa0abd05838216c3b8deb398eee82c8d74729538c59cc30041212f0396d1c8296ca61e173b0b5d831242d8a1ec90ff085c442db20a410f3482e6c2f361efb06939d16b2a73080104848330d602209eb0af5877ac2fd654790b40835cc2ee608f30b7982a943b821691066582c6c15361e1b0505bc0e414721f930f098296c3f820bd3053185cec2d761ed10656b68e43fc20c4929878802374731e635fec768e61802089d0f1282dc584720a4106d885fc41876179b0efd82b1d5871c239844e87e6c12b6085b06ad82fec138eac39b2d98581398731f1d062e825ac2ee60a4b0565830641471a4398400825cc63b252a57fac6e0e614720acb0b6585dcc11e6096b057592de3e0730c01062d87b1c148270f30574a8b6380731f1d062e8258d7fb30cc317a88784b3fb308010f0482d643ea21611061c82b2c3d961773067982dcc3e16171b05c585a0415125d7f0fc97af664192be98d5ecc300418b632016e6c7cf663c121f1d0fff87e4c1636171b0f8da5d641ae6177304798342419620a8b050d8782c3f56166b06b585db412e20b49062e8258c3c26090d0fc6767663ffe0c377a4c877bb53b32429059185da4162a2228d8ecc7ffc13520ae70f2b87edc14ee1777047bafb6617ea1e2d5c6c67b661002ced90540bcfc39db308010f8e87ffdc9b28cd904f2857943bca09d70b3b8353c115edad98f178f1e42d52f2d905508961c2da9f2d9f16c8c8c4125a1785210378b663fc67bfad16cc227418f61ec71c2c7f366195ebcd98f16b81a3b9b3089d063d87b1ce1e6fe990aee633673c5222d1722c6d366175e22d10bb765366170a7176f26cc300412120b810fc4be366142efa98dc6cdd7ddf631d8d9860082f5591b238c9068372366113a0bd54fac8221c2bba0d5b068c859ec2f31c0d98665879adc331ff598400825cc72f224e8cfacc3004158e09c70bcd8356c1a0e095b3ce882f532eb31e09058d8226c1ae616f30bf98322c6e71db598b54824b4c4e5eb598fffab5642ece0ce705f38305c2e2e08970b4b82e5c3c2e08572f9d879cc2c5a0cf570647b5662d525d8cd6acc7ffdb2b208310b2b8235c3dae0837051b824dc3e6e1dd7055b858b56751d959844e87a4c3ffe9e29722ca39642dba1fc304118354c16a60cb7048f82a7c3c060b850f39858b41126fb196c2085a9b1cb3089d0f4987ffdd4b20cdd0fa98234c166e161f044f879cc2c5a1df551947a9663ffeec59692c832bc18de162d70347496744b2b4990b17bf16344b31fff0ef7a3264183dfc598fffad2641a3e9c59a3aab56a3d8b30c01048487ffc18820b890b1b85add28b3162d4a4c791663ffe1e6f0497835bc2cde0bd70bb7afe6330b30c01048482e043f12885984cbbea63e0b308675eb48319ba0b3df990497835bc2cde09770f0b832e57f33f99940b477e6787e20cb904fa97cec45a29e2963cc82d3c3e5e09af7ccc85aa486b5c7998f49aae643ea608d3044f824b5f552efe0d5ccc24243d269d995ecc82cb42e5a08ad060f879cc170a1df504969cbdb7b331df57cccb16633b3309090424858bc141e1e7305c2be6642d529599855c9643c50225a64e2ccd0d6c3ecacba8fcccc2d355332174f61f8824b4145da9998f9ca3a643bae092f04b78785c2de2ee98f0ccce3643e39a19984ed8261c1aa208f4ff4cc5ba42f31be998b9d87d1c4b820d1cf74cc24b54b521fb34c3863a6787e29699054b827d4c5559699a239991cd0d32092d52d461a66125ac508fd4cc300412121fff0bc087e042f120c970bcb87e5d8532a29961f8824b418ada2998f168245b85330cb95e4ca5264122dbc99e1f88315c3beaee18f64cc316c14b6086751d4632662c5ae568fa4cc78b5cad1b4998faa834b5293308e17d8c79267cad2fb190bb7712663ffe161f048f877bd42321e6ecc4cc7ffc3d9e0bcf0617bc7a31133) (ReplayFast.packedGroup 6 0x1eaf054e85a742d52d3a50faab0fc43e3e1e73049685e15069209f549d282ae4c6f671f7567882a84ca1dd3a5c07c825bb274b9da961a478e97cb4a08d706a782d3c2d52eda50fa7878b53131eda5e1f8858bc1b0a1e730496827d473329599050779697994a1f554752b8695644ab9a59d8c879ac1ad6176b06b9823cc2de617f3044582bcc13ea4fbaf0d2c27953c4a16a904fe821bc1b0a1e730496a8324d41e3c79776463a9610020c810f6baba25644a0ab71d8c879cc3cd6096b06b5835cc2ee608f305c2836ac10d609eb0f5587eac2cd60cab0f8d89da488e616a945d4a832419ea5d0f055c9cdeb994bb4a50f6ba73e43badb4a5cda2af8942efaf3450f17a05a42de250ff049685aa43ede4f550fd987df415fa15fd06c2879ac12d60d6b06b985dcc11e617f306158326c1b160a4b05658222c3e363ec9599282b94580217a704338319c2f360a5b0f2d87eec18b61ec72192a2bc5b422c70904876cc97264a1df5719264c9660b27e2ef192effe412121f250552824141a0a161305c79f8bc14ca096578028296c18b6163b2192abcc5d00a17a70fd38299d680a179b042d8356c3f26c1b1065d826ec11761e6d6688b8b441892b9451b8e833441471be25d912bcd143c5d9e258f17a689410de1fb37062a83141a0a1e050f928363c2d52ddb104fab08441572d8f90b07668963ce6092d04fa85aa42f0a99c950646c896180209090fffa6165704a093106988362417121637059b832dd284a0bd761f8877d42d6e17856dac650963eaa1ff50f16be0943ce6ed58fc12ed1842d6db8258fffa40943f6e0a770bbb823dc2dee1df75812ecfc57db21e76c812c22743d261fff53e28237419ba1f53046985a5c126e161f73e2b41641ade0b4d04fab76a5dfc1e7c58faabe3e34f8b1fff74e28247c112e0a370657877bdb80aedc579e287d552931f3c58fff879bd11920ca50f5282e943f4a2769199c87c6c11e61f7370947b716169a95c5722ca232413ea27691fc3933ab2b8b1f55069687ffc1a3ee0c50f0282c1411c20ab964a27a71612121e937b6282cb42e5a08ad0b8b820dc3e5e081f6f6282d35a0b21f5562a277b17cad2c3f1060f879cc3bea1785397b7db163c12b2c50f848235c3dae1f37556282adc3f66c3f15744878b43feaa5c0d562c7f8c3ce644730efaad063658b089d0f49b6315c98a90c50faab0fc5298accc50fe18208c2ea6acc58efaa5363998bc0117d5482d3c13ea39994ecc653162c5ed5a8f262c2f9c182e0b972f9d827d567521e16ec62c2d35918a0b970f16b4163918b90c50faab0fc5a0b2092d054f64317e68ae458f062c7ecd8189a0c58b82b03163fc6a9f9044e87ffd87e29b4567a28237583f1cf458fffb5d143cde166f45a275d163ffec7450b1b877bd6689c7458484b6d1417120b51404076d178a8ab344cda2c7ffc195e09af5dfc824bb168b16f171587cd1611c2ec04d9a2c7ffc3e3208e17d8cbb0141b0a17cd6ca2833bc1572170f79fc9219c3cd60d6b06b9823cc18560c9b044587c6d1e09c545840fbd1142cddf945b63782003728b506f0400765163ffef64564a2a19142c3dc9458fffbd115f6320b4d0f16834b42f9a0897051b85b3c3d9e0d1f067787ecc2cb2ad0505dcb6ae5f489f6458f4987ffc1aa60b970f9b87f3dd80a091ec322c78b51021fa458fffa0da5e0b2f4457d8c82d343c5a0d2d0be68225c146e16cf0f678347c19de1fb30b2cae214120a56bf42648296c12f608fb4a227d1162e2e08370567b6763288b1fff7d8c82d343c5a0d2d0be68225c146e16cf068f833bc3f661659052cae2141b4a1f250552aaa142efa26db0fbe82bf50f0a1e6b0bb5835cc2de617f30fc585d2c15e61fff0afaa8e155d0a170ec3c2c300412120919068c945cc10b21fbb043d85e6c10b60b9b04fd915cc6c520a40d1c2c30043f321fbb043d85e6c10b60b9b0fad85d6dd30a1f437cc2829042c820c9506d887da47de285858ff085b63f30b1dc10f2a87dc481b6cc38f4c2c20041802c1850520877043caa1f710b408328418222ebce0c2c20042c820c9506d885a047de216913e6b6ba16113a1e93050c8589494e6612f3b79879443c720cd304ba8250c2fa61fd34faca9ce42bb9aa85860082275b80a0a190b12929cc3c72d4850fcc87eec2cf6179b06ad82e6c158e08870afa87944128609752d0282f53a90b0803387982b1c2f361fbb04cc87944a2e5b885fb8285df44db60afd0f35835ac1ae608f30fc585d2c18560c9b044582d2c3e368f05062c8fb24e0ce1f433eb985c95aff18f059f64affe3ee0b50731ef58286c1ae6098b058d8fb25b80a83a9052d825ec11f60a590f048242509920a192539bbe2419221e51062494c3cec0a0a490bf887e4c1512087128956b4163c121fff0fc7834143e460d45750285c3d07520a5b04bd823ec10ce0a595702941cc7bd60a1b0b0d835cc2ee66dd104e582c6c2f967f331f4d821e415620a893b02828943f25ae058f4989b6c3cd60d6b06b9823cc14361f1b06898798c3f260a190b1282b4cede60cd2f502e2de44db61e6b06b582dac1ae608f3067982f2c18560c9b044587c6c3b96d8e0ee02c7ffde7f2170ef602c78b577f280057d8c85cbdd7f1b4058f0487e0c17a60cad05568347415120a6d04c882f243ce2cc38f402c7a4c7f521f9321d9b06c3e00b1f4704338fea43f26c1b10499829b557f18005848487e25d5f1bff98f0494c5c3e86d7f90b9283094104a1f9310e882a23aff31e09043287d14118a0a890fc9879b58361bbf98b0b8575c3f5ebcd8f5fcc207db3b1abf98f498219c5802ebd8f9fcc200555f21f250652830953bf20a810b7b877dd67e2b1d90f3b677e610021f1d0fffb27e413ca15e50ef28285c13ae167706a785cbc115e16af54fc821bdb5b21f554a2c6a7e63fc6a900e4fcc22743ffe98594f1488b45fdf208dd066eb07e6166e84f90b0f7fbe63ffea6f9466cbbde411c21fff75acb676542320b4d0f1685f349cfe0ceed37cc22743d261fff0b6e82d4c123e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbd3052d832b4155a173b0b5d82a2413920991062487ac43d921fe10f68be514740198958f0487a4c3bd209190bfc8ab8c14b608670669824cc3f261f8305e982ab415120991051c67c561802089d0f49b98553a2a1de9048c83465062a0a4155ec82e6c14b6179b0b438219c16ce0d0706938334c3f460933069e822543f260bd50fc1af79417a583158400859042d021691051c6745618021e090484822743d26ee150669824cc3f261f8305e9832b4155af0150544829742dd20d3d044a82725b9b21799052d87eec2e7616870bcd831243d6a0b9b0efd85c4473861604f70ac22742f4e08670bcd8296c1a4edcd9052e87e8bcc2b0c010f49a8055842a0cd30bd387e9c2f36085b061d87eec3df60bfb510a85e642c0a0ae91ce16885615324572e10ac7824113a09330fc987e0c17a60cad055682a2413920991780a829742dd2c4150ef4828e3882b09090bccb736410f60a5b042d85cec13f60c490f58833e3e02b8b390f2a824643ee2f3e50b02680563c1209090f4982e6c18b6179b052d832ec3df6173b04338334c12661f930fc182f4c195a0aad05448272418921eb1067c87b243cd28584e5f2c7ffc1a5a0d1ef9f2c227417f61ffb042d8796c2d8e17c70aee8790c16f9bde58656822d410ea0c7504d96b797f8b21fb359a2637963e7208e164a26d7963ffe1f5561f8ac324170ad9e5697885c3c2e72a764ecf2c2ce54ec999e5ceb2b559513ca0c2f4ab262796125a1e2d50f2825bc2ede1f395a526879787e20a9f7354a8593fdcb1fff068185abc2e3e161f065cac894125a1e2d044f827f41add96e5844e87a4c3ffeed655c728237419ba0add06818320c15061f5304698265c166e16af0b8f8587c2de216a905a8832e5644adda95a7283615734a0d6f0470a2265b289b4e5d2b2857f41ade53774408a7164940a1e733e396e39731ca1f7772b26639791cae8e58b3b82fdd0ac9c8e58600824243ffebf6506208362413ae1637065baa59529320bd6dfb2c7ffdb6ca091f064b87b3c115e0caf065c87ffd4ecac4990470879bb4ecb1f5561f8827d4edf60ab978f876d97f1b29d65044e87a4d2aca16dd0ae187f0c10461753058f832e57acac3f15662a50637acb176f0470b92633acb0baf4ab27b5963ffe0ce10bb38339c112e16976ab2c2e5d2acb0cb950b2795961972f964d2b2c22e43bfab224c2b2c7bdd3c51f9658fff87c5c186e1def040fa859352cbc3f10b5b85aa4125aaec90b1d8296c3bea4222d0b2c24243d268a65059685cb42e2e08370bbb85cbc3e5e0bef0ff7ac8958a8ac3f1060f879cc170a09f50b54824b4123a1f47052d969945332eda8c532c2005c4ca0a810fdb829dd6049e2658f8eae1943f3a0d970b9b820bc2f5ef86505b7b0fc4193e1e730b54824b42f0aa0c904fa877d415726ef35b647e1963eaa9cf8dc32c2005ff4a088105f38305c152eb2256832a73e43c2dd065e1f88215c170a647304fa85aa4bb75ffa58f8eb8e94173a0b030f81878dc3b9e) (ReplayFast.packedGroup 4 0x92d78947dd572dca97550673ba3932eab0c010484aed5417021f89050ba216376ab09090fffb8d541b120b8904eb858dc166e0cb70f16aa59417ade355e1aa85fbdcac9c3558fffa7554195e09af0fd7a55933aab1fff7f72bd5542b8695650f0f7d5563ffe99e5050f8247c112e1ecf0457878243d261fff0f8cad7943cde0d8546f282ce419ca0ae50532825943d720ab9591285c3c2efaade506d282e943e4a0aa565f287f8c4db61f7d057e824141a0a16130509879ac12d60d6b0bb5823843f1e0d730bb9823cc2de617cd051685fcc15161f8b0ba58326c15961e9b044587c6c15e60cef0afaa1a5410a60ad30fc982ccc14da1e6d0544829242c22939547cab21543ee2a3b97cc2721561212089d702a82975e072da3912a878156121251736e6c85e6414b61fbb0b9d85e6c18921dfb05b8858131f2b08010600822743bd20919068c828e42d2216810b20832c557b20a4105a48296c12b60cad04b38356c61523a38c9cac24259b2a1de9048c85fe414722ae306488296c2e7615bb354573656113aa995052e859542cfaae95734a82e6c3f36179b042d830ec3f760bfb6f4aa8663532b09096e6c85f8c14b61f27055385cec2f360b5b0624830ec3f7608076f4adb0ac16e228630bcc6ba561802089d052e85955cd2a0a41064ab6363cd2b0c010ee087a05af718695844e87a4d3e2a9895514a8334c3f4e0867042d8296c11b6dcd9052ebe615e071a2958f048242412661de30fc9b73643f06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd4d58f0487ffdd1aa0831044487d9c2cae0a37049b87cdd2ac9e8d58fffbdd543f0a0cd7043b8793c129e0acf0b678573c2f9e1fcf7c3285d3d87e20a2f0f3987ce4170a) (ReplayFast.packedGroup 0 0x7ffda9aa09a905738795c2f6e08f70b7b877dd2ac9))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 5 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 4 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scIncC 2 2 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 2 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scIncC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩, ⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 10 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scCapC 12 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 110, 113, 123, 153, 169, 183, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h110, h113, h123, h153, h169, h183, h193, h205, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b55 b56 b61 b76 b84 b91 b96 b102 b103

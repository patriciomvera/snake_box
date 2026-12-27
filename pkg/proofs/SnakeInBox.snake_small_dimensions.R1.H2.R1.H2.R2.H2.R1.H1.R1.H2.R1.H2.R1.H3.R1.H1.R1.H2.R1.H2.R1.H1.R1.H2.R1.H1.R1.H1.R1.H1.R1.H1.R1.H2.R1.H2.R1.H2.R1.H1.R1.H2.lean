import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 4496351235) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40133315338247))) (.fork (leaf 40133315338245) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 113810124955783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 1187857)))) (.fork (.fork (leaf 44531361898509) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 57728185999399)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124898317)))) (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61026049777679))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570745373)) (.fork (leaf 106115557138589) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 118211393167559) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57729796874311))) (.fork (leaf 57729796874309) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906183) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 132506252353743) (.fork (leaf 132506252353741) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327672045637) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539)))) (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907527) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890863261) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 123710025179297)))))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057823949)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 132507057660081)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 136905641205941) (leaf 151125025727869210456785108))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 113039213253971786519593014)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729341059218685667492022))) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 66528440295481))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238713)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 68727732084845))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4309255)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4292877) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4227349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4325687) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4276581) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4292993) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4538761) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4473239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4456927) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4506087))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4555241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b18b8c212c42e30a4b1f38c7e2c5ce30c4b1b38c592c4ce31e5b1d38c2aac54e30bbb1938c593444e309491e38c7fd458e315e11a38c7b0c48e308231c38cd6c450e30af11838c238440e30a511fd8ceac45f631de31bd8c2f8c4f630c631dd8c598c57630d0b19d8cfd8447630a931ed8c5d0c5b630d050f844d6c61a9a25b185898e6c63e2629b186318c6c612c621b186058fac612e62eb19de88780a6d630c4b1358c76ec3d853ab186008aac63c8232b1847088ac62c823cb185888b2c6109634b18af0892c6189638b1855582522516308711858c3534416317491f98cc8c45e630af11b98c20744e63161d1d98c7c4c56631dcd1998c258c12e5233184008f4c63cc62d318fc98d4c63e66253184b98e4c65c62293185b48c4c62e02213184b28f8c63b4a08149718c35346c630d651318c25a4746308151518c56943b9932318438888c61a9a3c318ba48b0c6158a34318578890c6162638318f898a0c618c6303184b1880c618163fd184b98bf46120637d1868189f4614fa3bd1865e8773257a33b2119e8c304447a31e6b1ee8c25245ba31e4b0f554d74610c625d198b08e74618c629d18b518c7461816090290e8c5af43bb13ed185a68bb462dca36d18af689b463dda2e109d68ca30410a52ad186008cb463c9a22d18f2d8f34612b62cd186ad8d3463f1624d186258e3462c9628d186558c3462d3620d18ee58fd4618562f5191a88dd461292275186908ed464f222b518ad88cd463ef21f5091a8c2ffc7aa309c516a8c5ec46aa32fa106af495463b623951922885ec252a30d1d05f44c54617fe215184298f94614a62e5186318d94612c6265184a98e94619a62a518ef98c946542222518ff48f14617322c518fcc8d1462d0a1f5c9228c300470a30ac11428c2ac460a316411028c79347f233a910bc54be462b763791843d8fe824f231e4d1dc8c5ec457230d5b19c8c592c185523918b2a8f64643222d918bba8d646146225918f268e646129229918f2d8c6463f160caa90c8caa447d2316e51748c22c46d23161b1348c793475231f8b0f2d4aa462caa329184a488a462dca3c918b558b2462c96091a9a48c22d4492317431c48c2c3451230b0b1848c598c18e5209184008fc461a9a2f1184318dc463da627118fe98ec462ce62b118b808cc4619b223118ee68f4463da22d118b3e832e26a230b751288c793472232e111488c796c62231f7d1088c7e2c7c2315bb0f614b8463c9a361184c1898461ab63a118b2585aea542308711908c5f8c44231f1316084f04615c20af09608c2bc468230ae10588490461002381184388a0463e6230118b98880463f223fe184288bf8613a224809bf0c265441c127e1856d8ef862c822be186a58252a67c322c111f0c7b847bc3095b16f0c5e546bc30c4b054d497862e5639e186a58a7863f761ec298f0c31c443c3178b1f70ceb8414952ee186388db863eb626e1866d8eb863f162ae18b258cb863cb622e186958cb0279c30c011670c268469c30ca10b2a493863d8a38e185c28a3863db20c389870c28442ca920e18aca82f027ec30bff17b0c254c6ec30cd313b0c77cc76c31fe915b0c7d7410b133618b3285e5246c30b4d1eb0c78445ac316ed1ab0c7bb44ac30ca31cb0c595452c31f8505084c5861706216184318f9863cc62e6186318d98612c6266186058e9862e162a618f018c9863e7a17429130c57442e613c6186388b1862d3634618f4d891863f16386186258a1863cb6306184958cb0240c308a10bd84fe8619461ec297d0c30046f430d2113d0c7c842ca93ba186008ae863c2233a18fca88e8614aa3da18550828425b430c011ad0c2d344b430a3b1cd0c58ec53431f8b18d0c312c4343178b1f50c7d6c5d430a9b1b50c59044d430cad1d50c357455430a650eca4ca861aba0cac9150c7b243c993ca185c282c9259430b4d1a50c295449431f951c50c7f84514315ed1850c26d42dc920a185a68fc861aba2f21854a8dc86195a27218af687e5276430c111590c5e1412b13321860088c86169a3d2184148b486182e35218608894862f0a39218f2c8a48618d6312184b5884863f163e2186a58b8863cb63621851d898862b363a218b268a8863bba3221854a8295244431f8b1e10c5eac58430c6b1fa04d08617ba24218b268e086127628218f2582d6a60430c711010c56ec7f831dbb17e0c7eec6f831f8b13e0c312c77830d4b15e0c796c67830a6b11e0c5cac7b830a5916e0c28246b831dc51e60497062cca1d949ce0c796c53831f8b18e0c5a6c438315bb18604fb0612562ec18b958db06189626c186a58eb063d362ac18fdd8c30265830a091160c5b247983160d0b264b30618e234c185fc893063ff20a589c60c7a8c2e8528c1863187f4a61831f951060c32343d853f41860c8bd064a820a589ba0c30044e830c711da0c2d8456831761052a4cd0618320a5891a0c31c47a831fff16a0c5c1c6a831ea70504495063f0a1ec29ca0c31c45283162f18a0c221c428315a705044f90610022e4185ff8d9061aae2641840f85c0274830c011520c784464831db11120c7ec478830d891620c58c468830cc1053049106169a3841864e8a1062e3a0cac9820c2ffc40831fff1fc0c76dc5f030bd71bc0c7c644f030d191dc0c24a43cb92b818fad8ce0619b623818fc58f6062c962d818f2d8d6061a56258185dd8b8027303080114c0c21c4630317ff10c0c215c7d0308af1740c27bc6d03173f124049a0617063a818bff8aa062f6a32818bba88a063ede3c81865a8b2062d6a34818f1182c3249030af11c40c5c0451031f131840c258c3cc5208186a68fc0613ca2f018ad28dc063d6a2701853e8773276030a3b1580c24ec66031f8b1180c792c7a031e2b1680c56ec6a030b5b1700494062f6a39018bba8a4063fbe3101866f88406196a3e0184f285f525c030c711b00c79344c03094d1d00c583454031ec31900c5a34141122018fc58f00614761ddc9600c2004680308711200c218c70030b131400c5c0460031dcf1000c33bc15e1) (ReplayFast.packedGroup 6 0x3db9841b8b6e6186e35b9869b896e619f639b985e38a6e617ce31b985eb886e63bae3eb98aeb8bae613ae36b998f489ae659723ab98fc58aae63cb632b98f2688ae62eea3cb99d8c878da59730c711a5cc78ac49730cab1ccc4e2e610e228b985c18c2e62ffe20b98fff8fce61a6e2f399a9c8dce6180e2739848b8ece6105e2b398b388cce61086233994ec8f4e6141a2d39846a8ce626a731fff129cc84e4186d39399e5087b0a52731775189cc24c44f21213986008f8e6169a2e3991ec8d8e63f02263984208e8e6118e2a398bfd8c8e64fb222398fc58f0e63eb62c398add8d0e610f624398f618e0e654d2283986568c0e61aba20398bee8ff6612762fd98f258df6616b63bd893ecc796c77b31e4d15ecc5dd467b33b190f4348f66178e3dd994748775a5bb308011aecc21c44bb31e611cecc2584162129d986008c76618e221d985a68fb6676322ed98b528db663d4a26d985538eb66179e2ad98fe78cb662dde22d98f778f366123e2cd98f278d366151e24d99e2c8e3667ab228d98fc58c3663c5620d985048fd6645822f5985828dd662eb6275998f48ed661a962b5985fb8cd663fd6235984c282c927ab30c7116acc2e0c6ab31e5b12acc28ec72b322c114acc593462b317dd10acc28247cb31ff5172cc29746cb3172b132cc7f0c74b30d4b152cc5d0c64b31fbb112cc208c3d853c5984388b166171234599a748916615e238598f558a16671d230598f25881662bc23f9984cd8be6610aa0d6e9bccc21c44f330b831dccc57d457331e7119ccc7f5447330bd51eccc769412a12d9986388d6663bf2259985fc82c92733334e905044a66618e2319985a6886663ffe3e99842e8ba66158636998b6189a66148e3a998f238aa662ece32998b5788a66197e3c9984cf8b266159e349984ee892663d923899851d8a266127630998fc5882663c963f198f158bc661956371985ad89c6669d232c09d8cc200456331fff198cc5f5c46330c371e8cc24dc5a330d371a8cc2adc4a330cfb1c8cc2f1c523308fb188cc2f5c42331dd71f0cc575c5c331ec91b0cca3a44c331fc51d0cc236454331ed7190cc275c443331e91e0cca06458330b891a0ccf6a448332a111c0cc208416d1281986388c066169a201997708ffa614122fe98f158dfa6125627e98b958efa63f162be986258cfa61a9623e9851d8f7a618f62de98fdd8d7a63d8625e995348e7a6195a29e986ae8277263d3087110f4c58247dd30b511774c8b046dd3160d1374c2bc475d3095b1574c5f8465d30c4b1174c2c4479d308ab1674c7d841b1134e99bb4821c249d315e11c74cf5a410e128e984388c3a67f5220e98fc58fda619562f6994b48dda61712276986188eda61b0a2b6984a48cda615e223698af08f5a62e222d6985888d5a617ca256985848e5a63c120c3494b4c31c462d33fa910b4c7e2c7cd31e2b1734c2f746cd30a091334c24ec74d3282111604a9a6170a326984fe8328a44d30ae11e34c2c8c58d30d0d05784d1a62fc224698b808e1a61aca286985e88248260d3178b1034c7e2c7f530a3b05ee4bea6100237a9843889ea619223ba985488aea63d2233a98b5a88ea62bca08349ed4c20045b5308711ad4c2e0c4b530af11cd4ccc245353170118d4c5f4443531da51f54c23845d530a511b54c7c444d530c351d54c795455531de51954c7fd44553080d1e54c7ad4595317431a54c2434495308231c54c8ca451531f371854c2adc415333291f94c7e8c5e530d371b94c5f5c4e531ec91d94c5934565321110f2d4cca62ffe0b369194c2ffc116d3d2984008b4a610e2352991a4894a62e02392986b28a4a617c231299714884a616923e2985388fb225c530d4d1b14ca2c44c5321091d14cc52466112a2984958c8a62e56222986258f0a61a962c29863d8d0a63f763fa09214c353470530bff1414ca544605308531014c594c7f931e5317e4c318c6f930d6313e4c5d8c7793167315e4c33cc67931df311e4c782c7b930cb316e4c20546b9315a512e4c773473930a7d14e4c2bb46393090310e4c5a8c19b93ec984008bb26469236c98b8089b261aca3ac985e88ab263bc232c9849088b2619c63cc985718b3262dc634c98f718932618c638c98b318a32612c630c986b1883263bc63f4985998bd263ce63749972489d262f663b498b888ad26102a334986868820246930b831ea4c218c5a931e631aa4cd7444a930c631ca4c258c5293087d10444c52612c621498f998f92612e63a309724c21c46c930b831324c7ffc749315e31524c5f8c64931e331124c5c2c789317111624c2c44689317431224c5b8470931ea31424c7cf4609309051024c340c7f1316c517c4c302c6f131e0b13c4c5e2477130c6315c4c358c671315b311c4c59cc7b1308b316c4c820410293589849485fa24b1308011cc4c2e0c53131fff18c4c59a4431317a91f44c28845d1323311b44c258c4d1315e31d44c5f8c551309931944c78cc4513170b1e44c2c4459131f891a44c5b8449130d0d1c44c5d0c51131ea31844c24142d89208986058fc262e162f098ba18dc263d4637709384c5a8c71813b0985ff8ac261a3a08b69984c2f844a11230985f085c027a130d4d1684c25cc6a13160b17584942617fe390986a98a4262da631098bf98c942421308711f04c35345c130b831b04c2ffc4c131fff1d04c5d34541309651904c29f4441329f11e04c258c581317e31a04c7c4c48130d531c04c5b4c501315f31804c5c2c4013168b1ff8ca8445fe30b111bf8c2bc44fe31fe91df8c257457e30b0919f8c342447e31f991ef8c2e645be3175d1af8c79144be317431cf8c7cf43f8529f185c18c7c62ffe21f18f998fbc617662ef18b798dbc62c1626f1840a8ebc615da2af184818cbc63c0622f18bae8f3c63d462cf18f6a8d24269e308011278c353471e31e631478c294c61e309731078c5c047ee317e917b8c5ca43b9937718f9e8340a4ee308011db8c300456e3087119b8c2e0c46e316691eb8c22145ae31e691ab8c5c044ae31e411cb8c590452e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dc971ac30046c6b0c71131acef54746b094d151ac796c646b0d5b111ac9e54786b1f8b161ac592c686b178b121ac78ac706b0c2b141ac2c6c606b0a09101ac35447fab164117eac21846fab0d1513eac7a842f613bd586008af5618e233d58b0688f5614123dd58f158b7561a5635d58fc5897562c9639d5988a8cc9253ab098318eac7e2c197521d585ff8fb5614f22ed59c328db56561226d5934a8eb5611b22ad5868e8cb56126e22d585eb8f35611f62cd58f6b8d35613ae24d586028e35661aa28d5995287c4a61ab0871106acc7947eab168517aac22146eab0a8513aac2bc476ab0ae115aac2e0c66ab17ff11aac7ffc7aab2f9516aacc9546aab174312aac342c72ab170b14aac318c62ab096310aac324c7cab1dd3172ac7ecc6cab09d3132ac7c2474ab0ad9152ac874418193255845e8895668aa3c558f848b156101a16369a2ac324c48ab16931c2ac318c50ab0963182ac7b4c40ab17d31fcac2b643bb12f958b28858da6f2b17e1062c49e5618023b958f2d8ae561ab633958fc588e562c963d958bc58b65618563595908a87ec24b2b0c711ccac56ec532b1fbb18cac7e2c432b0d4b1f4ac796c5d2b172b198a4da562c1a0a08934acb0545c293a95845187b0a552b0c71194ac2624452b1ec31e4ac5a3446812c958fff8d256712a24958602821da712b1fff144ac5b14612b0877104ac21c47e2b1629178ac2c646e2b0899138ac985410313b158f158ac5616b63315850488c562c1a094c9e8ac59045a2b0c611a8ac3194162925158ed88e45618c21f50948ac7e2c1475311585258845610c23e158630859025c2b2fe51b0ac80547429261585428f042742b0d1d150ac7cdc642b17d7110ac2adc782b0cfb11424b0562f6a34158bba8905660ca38158b5e8a05653ca30159d5289f92402b0d1d069b4ff961a3a083697f2c7ffc6fcb0d1d061b49f9610023be584388af96170633e5868e88f96103a3de58b0e8b7964e4a35e58f1b8979611f639e594c28eb9253cb0d1d05eb4c7962d8a21e58b198fb9618c62ee58b3989c926dcb0a091372c20c42c813ae58b398ab963ce632e584b988b961ae63ce585b98b39618c634e58b318939612c638e586b18a3962ec630e58ac9883963ba63f658b198bd9618163765857189d962f263b658f898ad962e1633658ae988d9616c63d658b018b59610fa35658f3e895962e863965856c8a5962c0a31658b62885965cca24a49f32c321415e12e658eec8d9963ca226658b288e9962e022a6584548c99615e2226585e88f1961aca2c658ef08d1965c4a246586b48248270cb0b451432c200c7f493065868e858da40cb0c4905044fe9610e22fa585c18de964e4a27a58b398ee967d4a2ba586318ce9613f223a585eb8f6963ba62da58aec8d6962c521db692d2c2f8418b139a58b3485c02534b0d4d18d2c3074434b1e1d0ee64fa9612e62ea584b18da962e1626a591228ea961a3a09369552cacc42e1532a584b188a9612e627249e52c5fac594b1e4b1a52c24ec17b924a58b398e2961ae628a586318c2961ac620a58ee98fc962ba62f25856c857626e4b0c630b3949c961a9a3b25840e8ac962c3a1dcc9992c3004464b0c711e92c572c5a4b082b1a92c346c4a4b1e5b1c92c7ec4524b0b151892c2534424b1dc11f12c5a243ea12e2586a68d8962c3a262594c28e8963b9a2a258b398c89612e6222585b98f09618c62c2584b18d0962ec6242586498e0962ea628258f898c0962e16202585b18e3127f8b080117e2c21c46f8b0b8313e2c5ffc778b1fff15e2ce314678b16c511e2ce5147b8b1e0516e2c24146b8b0af112e2c5d0c738b0a0d14e2c5f84638b171110e2c2c447d8b1de51762c2f946d8b0ce11362c7864758b17011562c2544658b0b991162c2164798b17d51662c2884698b0d231262c7ad411a938c584008a31610e230c585c188316150a3f4586228bd162d0a3745950889d1615e23b458ba18ad1617c233458f4c88d16101a3d4585708b5162e023545868c8951616821f089ca2c21c4528b0b8318a2c5b14428b1e051f22c24145c8b0af11b22c5d0c4c8b17e11d22c588c548b0b111922c786410b12245938482e0a788b0bb91622c79e4688b17451222c7d14708b08c51422c2914608b09451022c25e47f0b087917c2c29e46f0b0c0313c2c7ff4770b1fd711c24ae163f1615ba99c2c2d44141123858ef38f61611f62d858ee38d616530a3c8492c2c7e2c730b1f5b06564a6161002318586a688616103a3e858b0e8ba163b42368585d089a163b9a3a858b808aa1616e632858bb182d8a450b3b0105ee4f216103a2c858b0e8d2161a9a248585ff8e2163b9a28858b398c2163ce6208584b98fc161ae62f0585b98dc1618c627058b318ec1612c62b0586b18cc162ec623058ef18f4163fc62d058b598d4163f66250586458e416142629058f498c4162f2621058ed98f8163e262e058b858d8161566260585b18e8165bb22a0592bc8c8165ef2220598028f016116e2c058bff8d016700a24058fd182cda700b17ff1402cffe4166d30058438880164f720b829ffcc7b245ff30c711bfcc91e44ff30bf51dfcc243467f12bf985dd87b0a67f3080111fcc5f5c7bf31f3716fcc2adc6bf30bd712fcc28dc73f3170d14fcc323463f31e3710fccc3e47df308d9177cc7b5c6df309d7137cca1e475f317e1157cc2c4465f31f89117cc338479f30bd10b804b3e63d8634f98656893e6177638f98b258336a51f317e105884c3e640d23e10907cc592c7ef31e3b05ee4bde617fe37798bff89de62cce3b798fb38ade65f5233798bd388de63d923d798fd18b5e648f235798b868269a4af33a791cbcc2ffc52f31fff18bccb9e442f3159f1f3cc25541abd2e798fff8d9e616aa26798baa85c7a74f30bff153cc5ffc64f31fff113cc59fc78f3169f163cc35542cbd34798b188590248f31dc71c3ccc1e4761128799a0c8200260f30871103cc2e0c7f73299917dcc5f5c6f733bb913dcc7bd46f313bb98fff8aee6717233b98fe288ee611b2) (ReplayFast.packedGroup 6 0x176716eec7b9c6bbb21dd12eec2bd473bb15e714eec3474178d31dd8ef08e1a243bb1db11f6ec20ac5dbb0c2b1b6ec58ac4dbb1f8b1d6ec592c55bb0d4b196ec56ec45bb0d5b1e6ec26ec59bb1e4d1a6ec2f1c49bb1ec31c6ec5c8c51bb0983186ec34742bcd20dd8fff8fd7643aa2f5d97ce8dd767f3a275d99b68ed767fda2b5d8fff8cd76186e235d841b8f57619f62d5d85f38d57617fe255d845b8e5762d6e295d869b8c5762fae215d9b9a8f97657022e5d94f48d976169a265d86568e97660ba2a5d8fc58c9763c56225d8add8f1765c022c5d8f618d1761ab6245d8bbe8e1762c96285d8b5d8260a60bb0d3b102ec32ec43693f9d857a85ada5f3b0d4d1bcec2ffc4f3b1fff1dcec31e4573b281d19cec5ed4473b17751ecec2bd45b3b09ff1acec331c4b3b0ac71ccec31bc533b0a6f18cec7efc433b087f1f4ec2bfc5d3b1dff1b4ec5e7c4d3b17df1d4ec2874553b091d194ec7e84453b1dcd1e4ec59cc593b09731a4ec318c493b09631c4ec778c513b16b3184ec7c4c413b170b1f8ec7d7c5e3b241d1b8ec28ec4e3b093b1d8ec7e2c563b1e4b198ec78ac463b0cab1e8ec5a6c5a3b1f3b1a8ec56ec4a3b0b5b1c8ec31c4523b0b4d188ec2e0c423b1ec31f0ec208c5c3b0c8d1b0ec5d0c4c3b22c11d0ec26f4543b0a09190ecd3a4443b31cd1e0ec2114583b2f911a0ec57b43bf9241d857b8e076180a364c940ec7ffc603b336d100ec9fb47fdb08c317f6c330c6fdb22cd05cf49fb617fe3bed8fff8afb64dda33ed8f0388fb61a0e3ded8fe78b7b63cde35ed8f77897b6183e39ed9b9a8a7b63f6e31ed8602887b62c523eed90fa8bbb617ee36ed846c82f724ddb08711d76c2e0c55db0bff1976cddb445db2b6d1e76c2be459db16f91a76c7fec49db172f1c76c56bc51db1db71876cadd441db16291fb6c23645edb21f504fb4ddb63ffe276d84178edb67cea2a0c95b6cf9d46ad9336d85a688db617fe3d6d86968b5b6676a177e9ab6c31c44adb0bff1cb6cf1b452db33ad18b6c77e442db0bf91f36c201c5cdb1daf1b36c2edc4cdb16291d36c87d454db15f71936c236444db3ca505924f1b618e22c6d85ff8d1b63bea246d86c38e1b6137e286d84bb8c1b6129a206d8b148feb616b62fad8f258deb6127627ad85ee8eeb611b22bad90fa8583a675b0d4d11d6c2ffc7b5b22cd16d6cc5346b5b094712d6c351c735b0b5714d6c7afc635b09ff10d6cae047d5b26cd1756c28746d5b091d1356c7e84755b1dcd1556c59cc655b09731156c318c795b09631656c778c695b16b31256c7c4c715b0d5f1456cbcb4615b1e4d1056c2a347e5b0c8d179a4bcb61802372d863889cb6169a3b2d85ff8acb63cb6332d84ad88cb61ab63d2d8fc58b4b61896352d8b25894b62f16392d8f158a4b62c36312d8b4d884b62b763e2d854d8b8b61856362d8b5d898b61b063a2d84c18a8b6167a322d8f61888b62e463c2d8fbe8b0b62efa342d8f1f890b6195a382d8b368a0b612da302d8aef880b63f6a3fcd99e68bf36141237cd98e689f362dca3bcd8f508af363e022ad099e6c3004479b0c711ee6c58345b9b33e11ae6c5e544b9b16411ce6c3224539b2fa10fd84c73610e221cd85c48fb36151a2ecd85788db3649d216549366c31c4759b2e351566c5bc4659b264d060048b3618023ccd86388b336169a34cd849e89336118e38cd8eff8a336726a30cd97088833619763f4d855d8bd362d76374d84dd89d363f163b4d86258ad362c96334d86a588d363c563d4d8ee58b5361ab6354d8b1589536129a394d8b068a5365e1a0a0898a6ca434429b2c8d1f26c331c5c9b0af71b26c58a45b19264d92268e9363c9a2a4d84ad8c9364f2a224d9fc68f13618962c4d8ee08d1363b961f509226c31c4709b168d1426c3124609b1ec31026cae145a693f8d84ad8be361ab6378d93ca89e3618963b8d8b258ae363b96338d858d88e363ea23d8d863082c525b1b0d4d1ac6c28744b1b091d1cc6c87d4531b1dcd18c6c223c431b16731f46c25cc5d1b08d91b46c318c4d1b09631d46c5f74551b17531946c354c451b0a5d1e46c206416312c8d91868d236611a248d8b258e2361a56288d86ad89602611b173b1046c5aec7e1b2b0d06c14bc361892370d8ed889c362f623b0d856087d42561b09dd1986c35741779230d8b308f4362df62d0d95ba8d4362c52250d846c8e43643ea09fa9486c28ec621b1e3b1086c24ec7c1b3b011706c7e2c6c1b164b1306c792c741b37f505634a83617fe320d8fff88836153e3c0d84cf8b0362b3e340d85cf89036160e380d86178a03610ee300d8b148803656ea3ff5846c8bfd643ea17f69bfac56ec4feb16bb1dfac2d6c57eb098319fac793447eb17230f614f7d612b62df586ad8d7d6189625f58b258e7d6187629f58b5d8c7d64eea0d8290fac20047deb0d4d177ac28746deb091d137ac7e8475eb1dcd157ac59cc65eb0b73117ac318c79eb1763167ac778c69eb0853127ac5d4c71eb0b63147ac57a461eb17a9107ac5c047eeb0ce117bac2c446eeb0a99068c49dd6169a3b758b3682d7256eb0bdd19bac31c446eb163b1ebac24ec5aeb2a751abac312c4aeb1e4b1cbac27ac52eb0b5b18bac5c1442eb098904a64f9d63ffe2e7585028d9d62c0a267586028e9d660ea0876953ac28ec64eb093b113ac7e2c78eb1e4b163ac56ec68eb17eb123ac2d6c70eb0b25143acea543c99307585ff881d612ee3fb58b7d8bed6176e37b58fbb89ed6169a3bb59f5a8aed61a5a33b5857f88ed62f9a3db5909a8b6d62c7635b58f1d896d6189639b58b258a6d6167631b58b5d886d6177a0d829f5ac21c45d6b0d4d1b5ac2e0c4d6b0cf71d5ac79dc556b0afb195ac2874456b091d1e5ac7734596b09731a5ac258c496b1f131c5ac5c2c516b0af1185ac5d0c416b0b891f9ac208c5e6b25950f614dcd63c7627359d808ecd62c962b358b5d8e4d2666b0b5b119ac5f747a6b1e4b049d4b4d62b9635358415894d64a2a33249c9ac2d34526b1e3d189ac360c3bfd213585a68f8d610ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20d39aa98fd4e179a2f53857e8dd4e13062753855d8ed4e2d762b5386258cd4e2c962353861d8f54e3c762d5385ae827726aa70c7112a9c2d3472a72b9314a9c32ec62a70abb10a9c5aec7ca71f8b1729c312c6ca7164b1329c78ac74a71f5b1529c56ec64a71f6b1129c356c78a71e3b1629cfde468a70cad1229c793470a7094d1429c7f1460a715bd1029c7b0c7f27168d17c9c8d046f2709dd13c9c5a2477271e6d049c4ae4e169a339384c188e4e1b063d93847e8b64e2b7a2cf89ac9c56f41959259384c18e64e1b0629938ade8c64e15fa0cac90c9c35347d2717e91749c2fa46d2709291349c7ea43b993a9384008aa4e3cc63293852988a4e12e63c9390898b24e534a34938bf48924e17d238938f148b44a512708011849c2c4c41271f131f89ce84c5e2723e31b89c318c4e2709631d89c307456271e291989c214c46271e631e89c2fa45a270a690b804d44e14a6251384b98e44e4226291394d28c44e3f520be89089c35347c270a531709c25cc6c2729a51309cd6243b993a1386a68a84e3e26321391f18884e12c63c1384948b04e12e61dcc9a09c2d2448273be31c09cc8c450271f131809cccc45349201386008ff8e14962fe386158df8e163627e39bb18f45277c7087115f1c2d2467c71749057848f8e16263de38f898b78e18c635e384b18978e10a639e384b98a78e534a17e898f1c274c43c70c331c714fb8e11fa2ee38f5c8db8e3d8626e386188965275c717b91571c221465c70ba91171c2fa479c708531671c318c69c71ed31271c7f4c71c70cd90f9c4a38e11d630e38b9d8838e3b7a0a389fb1c334c5ec70c6304294dd8e5faa0c0093b1c796c3c993b6386a68ad8e17fe33639e1188d8e67863d6399118b58e1a3a356386278958e13fe396386638a58e158e31638b6b8858e18de3e6385378b98e163e3663843f8998e15fe3a639b9a8a98e143a3263848e8898e3f423c638ee68b18e15ee34638b398918e3ce6386384b98a18e1ae6306385b98818e18c63fa38b318be8e12c637a386b189e8e2ec63ba38ef18ae8e3fc633a3864988e8e2ea63da38b198b68e2d6635a38fd98968e3de639a385718a68e15a631a38ed98868e3e263ea38b858ba8e156636a385b189a8e3ebe3aa385ee8aa8e2b8a32a38fe288a8e11b23ca384478b28e2fbe34a397918928e167e38a38fda8a28e61fa30a39c7e8828e128a3f238f748f20a5e470c011b91c31c44e47170d1d91c7934564731e91991c796c46470d5b1e91c7e2c5a47164b1a91c78ac4a470cab1c91c766c5247179b1891c30ac42470a091f11c33545c470a311b11c76d44c4725511d11c2a8412912a2385c48a84264471fff1111cbf942f3d3c23868e877fa58470cfb1a11ca08c484716d71c11c347417cd282390118c08e402a087e9011cb9f47f87288317e1ccf0c6f870d1d13e1c331c77870c6f15e1c7e844d8533c39d5287efa47873c110f8c4f70e10e22dc385c18d70e17fe25c386228e70e120a29c38f028c70e2e8621c385788fb0e10fa2ec386868db0e11ba0b229361c3534758717df1561c2cfc65870a1d1161c247479871dcd1661c59cc69871e731261c25cc71870d731461c2dcc61870c631061c598c7e87096317a1c358c6e87176313a1c778c76871fe315a1c324c6687175311a1c58cc7a8716b316a1c7ecc6a871ef312a1c2b8c72870ad314a1c76cc62871f1310a1c354c7c87170b1721c2acc6c870b631321c7d7c748725831521c2bdc64873c431121cc3f471f93c4384478b10e17ba3443851d8910e127638438fc58a10e3c9630438f158810e2f563f8386358be0e2b76378385ad89e0e18323b838f618ae0e18e23383864688e0e3f0a3d8391608b60e3cb235838608828224b0709451cc1c7ba4530709e918c1c2bdc430708011f41c21c45d073c831b41c20644d070d191d41c2b8455070ce11941c2bc4450731dd0b804f20e10022c8384388d20e1706248385ff8e20e3ffe29fc9441c2004610708711041c35347e070b831781c2ffc6e071fff1381c236476070d1d1581c223c660717df1181c2cfc7a070af71681c331c6a070c6f1281c7efc72070a1d1481c247462071fa11081c77347c0716731701c79cc6c0709731301c35cc74070b731501c318c640716631101c258c78070d631601c5d8c68071de31201c7f8c70070c931401c5d4c600716331001c5acc7ffb1fb317fec7bcc6ffb0ae313fec2b4c77fb1db315fec7c4c67fb170b11fec2acc7bfb0b6316fecc3f46bfb38fd12fec251473fb1ee914fec8bf463fb0b1110fec22647dfb17e1177ec2f846dfb1e5d137ec5f0c75fb0af1157ec5c0465fb0a510f8448bf610023cfd84388b3f615c234fd8670893f668d20af09c7ecff1451fb0b4510fa4c3f6100220fd8f148fdf62dd22f7d8b808ddf617c2277d86b28edf650d2330895bec21c466fb0c7111bece3147afb16c516bec78146afb0af112bec2e2472fb17e114bec282462fb0b1110bec2d447cfb160d16744b9f6557a367d846c899f6126e3a7d85eb8a9f611f6327d8b1b889f62d6e3c7d84eb8b1f63dae347d94c2891f64e4a387d9e228a1f62ce6307d8f39881f612e63fbd86b98bef616e637bd863189ef62cc63bbd84b18aef61ac633bd8bb188ef63bc63dbd8ff18b6f6192635bd8ba9896f62c6639bd8b598a6f63f6631bd8569886f63b663ebd8f898baf62e1636bd855989af616c63abd91228ff12557b0937195ec2f5c457b08fb1e5ec58dc597b1e371a5ec5adc497b29851c5ec9c94517b3c45185ec59cc417b09731f9ec318c5e7b09631b9ec778c4e7b16b31d9ec302c567b1f13199ec5c2c467b22451e9ec28dc5a7b0bdd1a9ec28ec4a7b093b1c9ec7e2c527b1e4b189ec78ac427b0cab1f1ec56ec5c7b0b5b1b1ec7b0c4c7b0c711d1ec2e0c547b0823191ec3234447b17431e1ec8b04587b1f3d1a1ec2824487b16031c1ecd3a4507b1e7d0eeb4c0f6195a203d903487d6a7fbb0c0117eec31c46fbb09d913eec837477bb099115eec564467bb0bf111eec5fc47bbb) (ReplayFast.packedGroup 6 0x3f9b8af58be6e3cb6379b859289e6e2c9a3b9b85c28ae6e3f0a339b8ffa88e6e129e3d9b948d85fda5b370c011acdc586c4b37171b1ccdc5a6c53371f1518cdc2954433728cb1f4dc7e545d370aa10b724da6e169a269b8add8ea6e3b762a9b85dd8ca6e2f76229b8fc58f26e18962c9b8b258d26e3c96249b851d8e26e3d36289b866d8c26e11362cca904dc258c7e370d03178dc5c2c4489371b8fff89c6e16923b1b8bba8ac6e4836089e998dc258c463717e31e8dc5b4c5a371e331a8dc5c2c4a3722451c8dce5141205291b8f3e8c46e1752211b9d718f86e17d22e1b9e948d86e2d7a261b86298e86e3b4a2a1b8f288c86e186a221b8b3187aca78371fff160dcd04c68371775044f4906e64621f1e9c0dc7ffc50371e79180dc2bd42f3d201b8fff8ffae3dca2feb90f58dfae177227eb9f058efae186e2beb8f3c8cfae2f3e23eb9cb58f7ae3d922deb8fad8d7ae19b625eb8fc58e7ae2c9629eb8f2d8c7ae17763ed290f5cabac7dd726eb1775c7b246dd7200b1bb949bae3c4a3aeb86128ddca55d71fff1975c7fb445d7278b1e75c30dc59d71f591a75cf6ac49d70d491c75cef8c51d70b131875c7c4c41d70c631fb5c258c5ed708531bb5c25cc4ed7236b1db5c236456d717f719b5c864c10ed236b8fff8f5ae78d62d6b90b58d5ae72d6256b91d585e7a72d70b4d14b5c227462d70b1d0656485ae3eb63e6b866d8b9ae3f16366b8b25899ae3cb63a6b86958a9ae1776326b8f26889ae552a094c9e35c2d3458d71fff1a35cceac48d7179f1c35c227450d70b1d1835c32b440d71f5b1fd5c336c5f571f8b1bd5c592c4f5715eb1dd5c796c57570bbb1c3a4ceae3ffe23ab9449821da7b571fff16d5cc92c6b57179f12d5c7d6473571ec918d54a6ae191a36aa98d5c7ffc43572dd31f55c832c5d5722ab0b8f4daae169a26ab8eee8eaae19462aab8fd68caae2dda2d0a9155c31c479571fff1655cdb2c69570a8d1255c32347157170d1455c227c61570c751055c7b0c7e5715bb1795c76ec6e570bbb1395c5eec76571fbb1595c7e2c66570c4b1195c592c7a571e4b1695c352c6a57082b1295c57ac72571e5b1495c272c62571e9b1095c292c7c57089b1715c5cac6c57094d1315c7c54745723411515c5a24645709891115c7c7c78570b251615c8d24685708011215c300470570b4d1415c7ffc60571ddd1015c7eb47f972d0b17e5c7bb46f970c5513e5ca72c77970c9915e5c20446797098511e5c59047b97094f16e5c79046b97170112e5c35947397086912144a72e180231cb8f088872e14223ecb8450876c25d971f8b0f154db2e169a26cb8f268eb2e3cb62acb8fc58cb2e2e3622cb8b4d8f32e3eb62ccb8f8a8d32e519624cb86568e32e3f5a1ddc9465c2d3461971eed0fca4832e3ffe3f4b846c8bd2e2fee374b843b89d2e51263b4b9d498ad2e2e3e334b84b188d2e13263d4b94d98b52e4182354b8f268952e3cb6394b8fc58a52e3d96314b8b8d8852e2d363e4b8f8a8b92e14aa364b9dd08992e2bc22a229d25c5d0c5497087d04814c92e169a224b8fff8f12e113a2c4b858e8d12e195a244b8fad8e12e19b6284b8fc58c12e2c96204b8f2d8fe2e1a562f8b85dd8de2e62163ed293c5c7ffc77170c2515c5c289467172f7311c5c2ff47b170b4d16c5c7ffc6b17388b12c5c2f3473171eed14c5cb74c63171ddd10c5c8a2c7d171e4d1745c796c6d171f8b1345c5c6c7517169b1545c7c5465171f950b8f48a2e3ffe3c8b8b8f8b22e191a26d29a45c218c2e01248b85948773271170b4d1445cb42c61171fad1045cec2c7e171e4d1785c2d6c6e171e4b1385c24ec3bb93b0b8fff8ac2e2e3e330b864688c2e3d863d0b9100856ea5a170b4d1a85c7a744a170cad1c85c2f6c52171f8b0fad4c42e1992210b8b6488d027c171ec91bb94b82e1802360b8f0a8982e1a2a3a0b8f608a82e10c216409905c89141a05220b85ee8f02e14762c0b849d8d02e3f16240b8f258e02e2b76280b85ad8c02e41821e4c9005c7ffc7fe72dd317f9c5f746fe7087713f9c297477e7175915f9cf3cc67e71fff11f9c30dc7be70cf916f9c7de46be7179f12f9c5a3c73e7289314f9cea4c63e73be310f9c258c7de70d531779c234c6de71e331379c5c2c75e72245164a4abce3cea32f3862887cc245e722450b624f3ce3ffe2cf38fd0830da69e71fff1279c5d6410ed38f386008a3ce3c2230f38f2c883ce14b23f738650858425ee70cf90bcf4ddce3ffe27739fe98edce6ba62b738fff8cdce186e23738fac8f5ce10ee2d738fd08d5ce58e6257398b985e7a72e70a1d14b9c24743b9931738fff885ce54e63e738fc58b9ce2b7636738f61899ce13ba3a739efa8bb4a54e7083b1939c32ec44e70d831e39c9dd413b92c7394498d1ce77c630729239c214c70e717011439c318c10c5307385c1881ce3ffe3fb385ee8bece11b237b38bfb89ece10ee3bb394498aece752633b384b188ece13263db38f198b6ce2e1635b39122896ce2e3e39b39b998a6ce10e231b38638886ce2b763eb38fdd8bace3f1636b386a589ace10563ab38f2d8aace2e5632b38f2688ace129a3cb384868b2ce151a34b391a0892ce2c1238b38b448a2ce15e230b38ed8882ce150a3f338bf08bcce11a21f889b99c7b0c4e6708231d99c3234566717431999c7934466709051e99c796c5a6716c51a99c7e2c4a670a851c99c5c6c5267169b1899ca84442671f151f19c578414a92e33863182cca6c670cd50ada498ce10023a338b398a8ce12e6323385b9888ce18c63c3384b18b0ce2ec634338b09890ce16c638338b988a0ce2e0230338fe0880ce19a22a109fe9c7ffc5fa722d3061b4df4e181627d38f058ef4e18c62bd386b18cf4e2ce623d38b298864a7ba73a110f1d4b74e3ffe35d3851d8974e127639d38fc58a74e3c9631d38add8874e16b63ed38f618bb4e3c9a36d3864685c7a4da71ec31d69c2d7455a715bb1969c7e2c107522d385a68f34e3ffe2cd38f3c8d34e18f224d38bdc8e34e2f3e28d38b478c34e129e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f90928bc2bd419fd39178fff8a45e49ce3117930b8845e442e3e178b238b85e16ce36179a7387a7a4c2f1fff1d0bc2e1c542f0a67190bcd39c193d22178fff8f05e702e2c178b838d05e2eaa241791058221a702f31e7140bc7ffc602f37e7100bc7c5c7fcf175517f3c882c192d37e78fff89f9e7bce3be797738af9e3b3e33e78baa88f9e44160b5e9ef3c7ffc5bcf082f1af3c5d544bcf220b05174e79e10b229e784b185b4a63cf1fff10f3c329c7dcf34e70b374bb9e180236e7863889b9e3ffe3ae799938cb9a55cf17590fe34cb9e3ffe22e79a738f39e160e2ce78b538d71a69cf175511424939e2ffe38e78fff8a39e18fe30e78f3f8839e3f0e3f6784238bd9e2cce37678f3389d9e10ae3b6784578ad9e13de33678b9f88d9e2d3e3d678bff8b59e166e35678fac8959e654e3967851d8a59e3c7631678fc58859e2c963e678f158b99e2b7636678b5d8999e4d8e3a6786bf8a99e3cf232678fd08899e1a3a3c678bff8b19e1aee34678bff8919e752638679b6d8a19e12c630678b858819e448a3fa78b2f8be9e18e237a785c189e9e2ffe3ba78f618ae9e104633a78ba188e9e5d4e3da797c88b69e3d1a35a786c68969e187e39a785048a69e18ea31a785828869e1a063ea7845e8563a5d4f17ff1b53c5ef44d4f1efd1d53c240c554f0c75061f4ca9e2ffe28a69153c7ed42dbd3ca786388b29e3f6234a78bd88929e151220649c53c24a41aed28a7963c82f72614f0a751c134829e2ffe3f278bac835da5e4f3b271b93c260c4e4f177d187c4ec9e41f216ba9593c22142d89332784c888c9e2b223d278f538b49e2eaa35279fbc8949e2c9639c69c93c2004524f1fff1893cb1ec424f1f311f13c5cc45c4f17411b13c27444c4f1fa51d13c5c04544f287304994c89e16b222278bac87ada784f1759067b4b09e718a22f29a13c792c484f0b5b0f264e09e3f7222609413c28c4141130278ba885902404f16750b6f4ff1e2fba2fc7851d8df1e127627c78fc58ef1e3c962bc78add8cf1e16b623c78f618f71e3c9a2dc786468221a6b8f3b871bb94971e3dfa2f909ce3c30ac3b6129c78f0482bc2638f1f8b06354871e13063ec7857e8ae4a5d8f1fbd0ba14db1e3c0a0af09363c260c758f177d0f614ab1e3ffe32c797a388b1e2f6a3cc79dc38806a598f1f410b804d31e100224c786a68e31e1a5228c785948c31e2e0220c78534877327e8f397306a64bd1e3ffe37479c2389d1e2f3e3b479fc38ad1e2f8a33478fe288d1e104a3d4799118b51e3ffe35479dc38951e3ffe3947900d8a51e40f631478b8f8851e17ba3e47851d8b91e787636478fc58991e191a3e109d23c2eb43b992a478fa082052648f08011123c3534788f1fa91623c5ea4688f1dcd1223c5ca42e0138478fff8a11e2e3e304785aa8811e15ea201a9fc3cbf945f0f1fff1bc3cb61c4f0f2b871dc3c2d542e3d2b878fff8ce1e4036238794fd8f61e560e171e96c3c21c46b0f0b8312c3c7ffc730f08d914c3c981c630f17f710c3c21dc7d0f0a711743c78146d0f0ae11343ca24c750f3a931543cdf4c650f09631143c5f8c790f08d31643c5b4c690f1e331243c5c2c710f2a111443c8914610f09031043c340c7e0f39451783c5a146e0f1e991383c5d0c760f1dc30f8c4ac1e191a3307854688c1e3d863d078add8b41e3f7635078fc58941e1a963907851d8a41e2e56310791a08841e2c123e0793038b81e7ef63607953d82f724c0f08711d03c7ffc540f08d91903c5fdc440f08771e03cdf4c580f28931a03cea4c480f0af11c03c258c500f0a85118d4c01e170620078b098ffee1a262ffb86318dfee2ec627fb86858efee12162bfb91228e92a67f7170111fdc5ea47a513dfb86008b7ee15ca35fb8b18897ee18aa39fb8690826c253f71fff18fdc7b2443f73f7b1f7dca9ec5df7171f1b7dc81a44df70c711d7dc7b2c55f7171b197dc5a6c45f715bb1e7dc7c5459f71ec31a7dc2f7449f70a551c7dc24ec51f71e4b187dc5fac46b520fb847287e527ef70d4d17bdc7ffc6ef7177513bdc7de476f70b7915bdc227c66f71f1f11bdc5a3c7af7094f16bdc79f46af716bd12bdc780c72f70c0b14bdc782c62f70c6310bdc358c7cf71673173dc594c6cf70be9133dc5fa474f70c6912454a9ee3d92327b8fff889ee40f6301a9e3dc24a43b992c7b92088d1ee2da21730923dc584c70f73bd304894a1ee1ac6307b8b2982fa240f708711fddc2e0c5f771fff1bddc2ff44f77371b1dddce76c5777080519ddc7b14477734f31eddc30dc5b772d3b1addc5c7c4b770c8d1cddc2a3453771ec318ddc7eec43770d4b1f5dc5cac5d7723411b5dc58244d770b051d5dc21dc5577168f195dca24c45773a931e5dc58a459770af11a5dc258c497717e91c5dc354c517708d3185dc78cc4177170b1f9dc594c5e7722451b9dc358c4e7716c51d9dc782c56771e85199dc825446770d031e9dc770c2e852d3b86388d4ee3ffe253b8f728e4ee2e3e293b9e1d8c4ee7476213b8f618f8ee2b762e3b8fc58d8ee18b6263b8f2d8d76a74770b4d151dcc0ec64771ddd111dc7eb45a153c3b8b1d8b0ee1276343b8625890ee3c96383b852d8a0ee16b62dda981dc2d3440771eed1fedc5bb45fb70ca31bedc31ec4fb7167b1dedc312c57b71e4b19edc7c6c47b7099b1eedc7c543f292ddb86388d76e2c9a25db84c48783273b71fff14edc93cc63b71fff10edcb36c186d3edb84b18582a5db7224504814db6e1a9a26db86058eb6e3c162adb86318cb6e1ac622db8b398f36e2ca62612966dc2d3469b71ee5126dc896c71b7335b146dc323461b71ec3106dc56ec7eb71f8b17adc20ec6eb70a3b13adc777476b71fad05ae4ad6e1aa20d8899adc7ffc2e3d235b85928f56e14922d5b8fc28ee826ab70d4d12adc2e0c72b7085314adc594c62b70c6310adc358c7cb71673172dc342c6cb71e0b132dc773474b72245152dc5d0c64b7173d06814896e3ffe3c5b8bba8b16e113e345b8f8f8916e2e3e385b9b4d8a16e3d86305b96cd8816e3f16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39ef8ecf8b5ba53df1fdd18f7c76fc41dd21ef8fff8fbbe65de2eef864f8dbbe133e26ef8ecf8ddca75df16ef1577c787c41dd32ef9ed788bbe197e3cef847f8adba59df1fff1a77c2f3c49df082f1c77c5abc51df17af1877c5d547b5d20ef8fff8fdbe56de2f6f8f378ddbe3fde276f848f8d39a76df164b10094adbe72de2d6e99b7c81a43c55236f84b18f5be5e36090296b7c7ffc6adf099f12b7c2e7c6b8d396f8baa8a5be48de316f9ed7885be2ebe3e6f85ee8b9be1476366f849d899be3f163a6f8f258a9be3c56326f85ad889be18e23c6f84a68b1be3c9a346f84c488c5a48df0c711c37c84d450df0a3b1837c24ec40df1f8b1fd7c792c5f5f1e2b1bd7c2d6c4f5f094d1dd7c7934575f098919d7c2824475f0a8d04af4f6be169a2daf9d808d6be570225af86568e6be1aba17dc94d7c31c4635f0b4d10d7c5ffc7d5f1fff1757c28b46d5f162d1357c78b4755f092d1557c2db4655f0bcd1157cc2bc795f1df51657c2fd4695f1f3f1257c2a7c715f17551a104a2be594a0b5a9857c5ffc415f1fff1f97ce45c5e5f17b51b97cf33c4e5f0c7f1d97c79fc565f1f871997c211c465f16671e97c799c5a5f08571a97c22bc4a5f09ef1c97c5cfc525f169f1897c829c425f32cf1f17caf3c5c5f0c711b17c5ffc4c5f165f1d17c3554545f3b271917c2f74445f0a3b1e17c58ec585f1f8b1a17c312c485f1e2b1c17c56ec505f087b1817c2cec405f1ec31fe7c5df45f9f0ca31be7c5a0c4f9f0d8d1de7cc35c17792bcf8bff8cf3e1afe23cf8bff8f73e2cbe2dcf86aa8d73e17ba25cf851d8e73e3f1629cf8f158c73e2b7621cf976782cda7d9f0d3104d84bb3e3cf222669b67c9c944d9f22451d67c2af4559f0a7906814cb3e2ffe22cf8fd082cda799f1fff1667c9d3c699f17071267c5d54719f08871467c2f74619f0a3b1067c7e2c7e9f169b17a7c56ec6e9f20c11ba049d3e18023b4f86388ad3e3ffe334f992788d3e13223d4f8ac88b53e3d4e354f86408953e1302394f8baa8c53a529f1f8b06754c53e3c22214f867a8f93e17ba2e4f8f1d8d93e2c96264f84658e93e18562a4f8530826c2649f1fff1127cf23c789f0c9f1627c5d54689f30691227c2bd4709f0c5f1427c3004609f0c711027c2d347f1f0bdd17c7c28ec6f1f163b13c7c78ec771f093b15c7c7e2c671f0c4b11c7c592c7b1f1e4b16c7c78ac6b1f0d6b12c7c5a6c731f15bb14c7c21ec601d318f84e88b002431f08011f47c59cc5d1f0b731b47c318c4d1f17631d47c584c551f0b631947c5cc4451f09d10b804f23e169a2c8f8fff8d23e7a1e248f8b8f8e23e16aa288f85ee8c23e1476208f8fc58fc3e2e362f0f8b4d8dc3e2b76270f843d8ec3e3e2a2b0f8f618cc3e191a230f93908328a7a1f17551687ca15c6a1f30691287c3004721f0c711487c2d34621f32f71087c2f747c1f0a3b1707c58ec6c1f1e3b1307c24ec741f1f8b1507c312c641f164b1107c792c781f1e2b1607c35ac681f169b1207c56ec701f087b1407cf45c601f1f6b1007c27ac7fef0b3b17fbc30ac6fef0b5b13fbc7b0c77ef0c8d15fbc328c67ef22c111fbca9a47bef15ed16fbc28246bef1ed912fbc595473ef1dbd14fbc212463ef1fe110fbc59047def0c01177bcebdc6def15c1137bc5b0413613af78b828abde2ea21e38997bcf3dc59ed22f78fd087f5a79ef1fa1051b4b3de416e34f797eb893de145e30f69c7bc2bd418dd28f78ed685fa261ef096f107bc269c7eef1f071bbb4bdde15ea09e69bbbcbcdc4eef39b71dbbc79e456ef0d1d19bbc325c46ef0b5f1ebbc31dc5aef1ff71abbca24c4aef21131cbbcef8c52ef096318bbc78cc42ef170b1f3bc89145cef16c51b3bc2a144cef16851d3bca84454ef355b193bc566417d12277857a82b5a78ef0af5059f4b1de1002347786a6891de77c6387785898a1de3e2630778631881de12c63fb784298bede166637b784b989ede4b6e3bb78ee68aede7e8e33b79a7888ede17d23db78bf48b6de3c4235b785d6820524b6f0af50aff4e6de15ea1f5e94dbc584c636f247b10dbc318c7d6f16731fa34bade158a36b79df189ade12063ab785898aade18c60c0a995bc7e7c456f0b5f1e5bcd56c596f29511a5bc5fa4496f08011c5bcd744516f0d4f185bc80dc3d1d20b78bac8fcde3eb21ed6979bc31c46e6f0b4d139bcdbb4766f0a3b159bc7e2c666f1ecb119bc5eac7a6f0c6b169bc56ec6a6f087b129bc3064726f1ec3149bc7964626f38f3109bc29647c6f1649171bc77b4194536378f59898de2cc61e129d1bc5ea42e012a378b098c8de1a26223786318f0de2ec62c378b398d0de1a16243784858e0de534a2eda941bc5fa4606f0be9101bc34a4772d3fd78446828225faf1fd71bebc779c4faf0bd71debc771c57af0cb719ebc23ec47af0bdd1eebc28ec5baf093b1aebc7e2c4baf1e4b1cebc5e2c53af1e2b18ebc31ac43af169b1f6bc56ec5daf087b1b6bc2d6c4daf0c711d6bc2d3455af1ec3196bc28dc45af0c8d1e6bcfd5c59af2f911a6bc8b0449af1ded1c6bc282451af3b2104eb4c35e160a0a08906bc7c344b8d3f5786008bd5e18e2375785a689d5e7a2e3b5786468ad5e54d2335797c888d5e45823d578bde8b55e2bda35578f7e8955e141239578b2a8a55e171231578ff08855e10923e5785988b95e2c8236578f208995e2c6e3a578f1b8a95e3bae32578b5b8895e10f23c5794588b15e70ae34579ae88915e4ee23d289c2bcff745845285786a68c15e170620578bce8fe5e3f3a2f978b9b8de5e3eb227978fd08ae5a772f08690b804ae5e18e2339785a688e5e3cbe3d9785ee8b65e14763597849d8965e3f1639978f258a65e3c56319786358865e2d363e978add8ba5e10f6369785ad89a5e3d863a979e8b8aa5e191a3297867f88a5e54d23c9797c88b25e458234978f3c8925e1a3a389786678a25e2bda30978ef68825e14123f178b2a8bc5e764237178af089c5e121e3b1785d48ac5e17d233179fb187e62462f0a8d05044f45e3d862d1786468d45e2efa) (ReplayFast.packedGroup 6 0x4d413e60c301cb98309173660d7004998332df3a60c7b0ca98338f73260c2ff489830b4d3c60c9a7cb18317dd3460c28ec9183163b3860c24eca1831f8b3060c312c81831e4b3fa0c32acbe831dab37a0c35ac9e830ceb3ba0c586cae83169b33a0c7d6c8e831f3b3da0c5b6cb6830b5b35a0c32b496830a2f39a0c3234a6834f0131a0c5934868351013ea0c7c8cba832ca136a0c3254ef014d41857a9d50661f2554186389950610464541aec09e506191a594185ee9a506147649418b1d9c506127651418fc598506189641418f259f9063c565e4186559b9063b564e4186b59d90619d656418b0d999062d3646418fad9e9063e765a418b6d9a90616b64a419ba09c906458252419a4f98906141242418b269f106108a5c41b3809b1062f7a4c4196509d106192a5441854a99106df0244418bcb9e10611ae58418b6b9a10617ce484199909c106de0250418f3c981061a3a40418ff39fe066fa65f8191b78ea4adf030b4d27c0c32b4ef0317752bc0c77f4cf0333ff23c0c30c4f7033a9f2dc0c2524d7030c1125c0c7f84e70308e929c0c7ae4c70316d921c0c7f64fb0317d906b65760618be6d8185af93606110e7581854b956063ebe65818fcf91606c1027981a8c096606c302698185a492606516271818bba8217aa3031e79051b58606169a4181851b9fa061a3a5e818bba9ba0610be4e81ab409da061aba303cab40c2e0ccd0317dd2340c28ecf5031f8b2d40c5eacd5030c6b2540c31dce5030c192940cea4cc50309632140c78ccf903170b2e40c5d0cd90322452640c7cf4e90309052a40c340cc90316c52240cdb6cf10337d32c40c7c14d10309652440c7fdce10324292840c76a414b160818fac828da8103287b0f055fc0675265f0184b18a842de0317590ff353c06191a7701b38095c06108a5100b380c323472fd47018fc287962f6030c012d80c31c4d6030b612580c5d84e6031e812980c221cc60316e5062a50c0614d27d01966382052ba0316133680c244c9a030c633a80c358caa0308633280c59cc8a0316533c80cfd1cb20317e93480cc91c17d1490186319c40617c2348aa880c31c4c2030b4d2080cbb84fc03336f2f00c32b4dc030a092700c3574ec0333351160558061802660186389180613227a018ac896806194e6a018b73928061902720184c0948063de262018af890806617e7c0192ff9e002b8030b4d3600c56ec98030bbb3a00c7e2ca803164b3200c28ec88030cdb12d75e00617ba5801851d9a0063f1648018f159c0063e7650018add9800610f640018f618fffe6bfe2fff84e28dffe7bfe27ff91ff8effe19462bff8bba8cffe16f21dfc91ffc32342b4d3dff84418b7fe4a3e397e9affc7b24613d25ff85b68e7fe17ba29ff8f1d8c7fe2c9621ff86158fbfe75fe2eff8f088dbfe14c226ff8f64826c275ff0bb9157fc271465ff257f117fc2f7479ff0a3b167fc7e2c69ff15bb127fc7b0c71ff20d7147fc7e9c61ff0af5107fc2de47eff1f7917bfc2f1c6eff15e713bfc2e9c76ff1e2715bfc289c66ff0d1d11bfc79f47aff16bd16bfc780c6aff36db0fe3495fe3eb20bc69cbfc2f7452ff291517c84c5fe165217e890bfc30047cff1ee1173fc5e546cff1dc106c4499fe777e3a7f85128a9fe7ef2327f8b25889fe11963c7f86158b1fe3dca347f8600891fe18e2387f8f088a1fe482e307f9a73881fe13223fbf8ac88befe190237bf84c089efe14c215b09ddfcc2fc577f1ee519dfc2f74477f0a3b1edfc78ec5b7f1f8b1adfc592c4b7f1e2b1cdfc30ac537f3abf18dfc9afc437f0cc91f5fc5b245d7f32df1b5fca33c728126bf920b8ec02757f0c01155fc31c4657f1e11115fc2644797f1591165fc3204697f0981125fc2984176138bf9ee98260a517f22450b014c2fe41f208ca905fc7b14535d3f3f8ad08bcfe45ee373f959f89cfe3f420bc69d9fc79f42c052b3f941f8ccfe7a7e233f996f88a127a7f1fa1067d4b4fe2cea0a869a9fc7e2c4a7f164b1c9fc78ac527f349f1c464c4fe110a17fa909fc7b2445093e3f94c28b8fe448a363f9ae8898fe1a063a3f86a68a8fe1706323f8f9e888fe197a383e9e1fc3534587f0b831a1fcdb3c487f08bd1c1fcbb1c3b99283f8bda8c0fe53be203f85dc8ff7e63be2fdf8fd08df7e126e27df865b8ef7e10022bdf85d08cf7e3b4223df8b808f77e19f22ddf8bba8d77e2d6e25df8f1b8e77e75be163694efcbb7c63bf1fa105eb4877e3f163edf8f158d27a5dbf2adf1b6fc82dc45bd26df92c2828ea75bf298511a44ab7e3f420936996fccdbc693d22df9a6f8f37e49be2cdf8fd082f9a69bf1fa1041b4937e100238df8bd08a37e3f4230df85d08837e3b423f5f8b808bd7e10c6375f8f3189d7e18c63b5f84b18ad7e1926335f8f8988d7e2e163d5f9df18b57e196e355f867d8957e3d92395f8bba8a57e15ea315f9c2b8857e3c6e3e5f8b5b8b97e2c6e365f91a48997e128a3a5f843c8a97e14f2325f8eeb8897e2bae3c5f922f8b17e753e0bdc9a2fc89642e85245f84388e17e18e2285f85c18c17e3d8a205f94d78fe7e160a2f9f9d8f8de7e3dae279f85ee8ee7e14762b9f8fc58ce7e3c56239f8add8f67e14122d9f8f618d67e1712259f86188e67e1046299f85788c67e1362219f8ba18fa7e101a2e9f85708da7e17221f08934fc3574513d3a9f851d8aa7e1276329f8fc588a7e3c963c9f8add8b27e2fd639389a4fc31c4493f0cc91c4fc5b241411289f981e82d32613f0c01104fc31c47e3f0991178fc56446e3f0c81138fc2604629d3b1f85a68ac7e1056331f861588c7e3f163d1f8b258b47e3eb6351f8f1d896ba4a3f0c8d1ca04e47e3ffe291f930f8c47e3ef6211f8ae38f87e112e2e1f84ab8d87e19ae34e6930fc3004743f0c71150fc7ffc643f3327110fc3004783f0b4d160fc7ffc683f2bef120fc2104703f1707140fc791c603f08c7100fc5d547fdf3f7917f7c592c6fdf0cdb13f7c32b477df0d5d1fe34afbe3ffe33ef967788fbe75de3def94f78b7be43de35ef8baa897be193e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b518bb192d462c267351842994d4616c663518b9890d463e627d518428975462e026d5185109354667860be8baa8c3474aaa36c5132a8c7d3c8aa349513ca8c59f4b2a30c6934a8d0204c8214951b3089c546c8225151a7289854618c641518b099f94610a65e518b989b9462e720be8a728c3534eca308632b28c59cccca31dcd2328d3844f4a30c532d28c594cd4a316632528c358ce4a31eb32928c244cc4a31fd52128c5cc4f8a308512e28c7b4458016c51869c93146af227451a848951462fd2645184299114618a678518b299614618c668518b31921461ac670518ff9941463d6660518489901463c167f918fea97e462e626f91b20893e4610a2779198c782df2af230d4d33c8c2db48f237d913dc8c318cb72315b335c8d0e4497230a7d39c8c22d4a723641131c8c33b481014391aac887f7afb230d4d2ec8c214cdb230c0b26c8c2fa4eb2308ed3208556461002659186a691646169a799186099664619a66991ba4892646c82271918681946462f7a61918476906462eda7e918f2297a4617d26e918b2993a461ac67691848995a462e6266918fe891a463f827a918f7296a4618b26a91862f92a46141e72918b8694a4611b2629184c290a4699227c919685972463f5a6c9194bf87772992375e1133f5d2463c1654918485992461ac644918bb19e2462ca6589186899a24617d248918b989c24614d21fd0a848c3534c1237d112048d6c44fe231dcd2f88c2eb4de230bd52788c5accee231eb32b88c318cce2316632388c7fccf6230a0b218856c462ce66b118f3992c4618c673118b3194c4618166311840590c4616fa6410be88c3534ba2379113688c77349a2316733a88c863caa230c633288c21448a2316130f985e4461a9a591185d69a4462e52491185ea9c4462d6651118f599844618c641118b319f84658025e118f099b84613a21730a708d70441001761186a6958462d5a28f6b308c20048c230d4d3d08c302cb4231e0b3508c318c94230d633908c218ca42316733108c594c84231dcd3e08ca694b8230be93608c5fa49823086912235d0462d7a5411ac08990462c0644118f019e0467d4a29a4ac08c3534d0230c0b2408c782ce0230c632808c358cc02316732008c594cffc31dcd2ff0ca69462fd6fe18b0993f861a2677e1951b95f8618c667e18bb191f862ce67be1868596f8612166be194d292f86448a263eb9f0c778ca7c317e331f0c318c87c309633ef0c342cbbc3160b145f5b786448a4de186318342aebc30b4d2af0d5804cbc3432122f0c78b4f3c3092d2cf0c2db4d3c30bcd24f0cc1a4e3c341a128f0d3184c3c30a2f3f70507863cf238f6bf70c82dcbdc308873770ccb7c9dc30c5f3b70c2d7cadc30d4d3370c2e0c8dc378e13d70c7d14b5c33be33570c7c4c95c308933970c258ca5c317633170c25cc85c3088b3e70c7734b9c339b73670c9c9499c351c13a70cbadca9c3173d3270c5d0c89c3087d38c05e386d1c258e1a8c08e6dad1c30af52470da584e1c31ec32870c56ecc1c31f8b2070c57acfec30a3b2fb0cdbb4dec31f5f27b0d5d84e3017761931f8240aaec30c7733b0c7fdc8ec343613db0d1584b6c30a3735b0c7c1496c30d1d39b0ce84ca6c33a9331b0cdb6c66354361a9309f5863ef25d618b519b58610fa4d61851b9d5863d1e5561960a995866db60902a2b0c2c94f2c30a372cb0c201461ed696184119c58292c31f55055a5c5862eea51618fcf985863ebe4161af309f986dcc21ff6af30c7e145e6d6e6184009398610be7661863b95986146e6661868e9198646927a619aad9698617d26a618bf4929862f5272618f1485c02a4c31f793130c2de484c30a373e30c353cb8c30d1d3630c79f4656d4c6186009d18618e2546185a699186519e4461996f9e18617ba5861851d9a1862c764861849d9c1863f1650618625981863c9640618f159fe862c365fa18b4d9be862b764fa18ba59de862b5657a18bf599e8616b647a18f619ee86191a5ba18b269ae8645824ba185049ce86108a53a19e8b98e86ce0243a18af69f68659425da18b2a9b6862d2a4da1864a9d6863fc255a18b2099686f34245a1942782c92f3431f792cd0c5ac4d3431eb124d0c26a4178171a18400946861a3a61a19ae88cfea834308013f50c31c4bd430d4d3750c2d349d4308a53b50c3294ad4309073350c773c8d430cef3d50c287cb54316013550c24049543096f3950c2f74a5430a3b3150c24ec85431f8b3e50c792cb9431e2b3650c31ac9943169b3a50c56eca943087b3250c2d6c89431ec33c50c208cb1430c8d3450d9484914322c13850ca9a4a1430a093050c593c81430b893f90c2114be433d173790d9c049e430d1f3b90c57b4ae431ded3390c21e48e4316553d90cec84b64315e13590c77dc96430b593990c7f5ca6430ba93190cc54452a14321b1e09f4862e4a5d2184839b4862e2e4d21ae009d48665be5521ae1087b0aca430b832290c2d24f24317492c90c7d24d2430ac52490c7d14e2433be32890cb004c24317132090c224cfc430c632f10c2bd4dc4317752710c598cec4317632b10c302ccc430d1f2310c7dbcf4430b6f2d10c284cd4431db32510c31cce443088b2910c5d0cc44326812110c7cf4f8433b3f0be85708612de6c2185a693086191a7421a7809508617ba6421a880910863e467821851d960862c766821849d920863f1670218625940863c9660218655900863b567fc186b597f0619d66fc18b0d93f062d3677c18fad95f063e7667c18b6d91f0616b67bc1965096f06195a6bc18b2692f06192a73c1854a94f0615ea7780b1e0c300487830b4d3ee0d0b04bb8316a536e0c7a949b835ac1187c5d706169255c18fa2997062eea45c184779e7065162176eace0ca3e415e169c19198927063cfa71c18f348f422a3830b1330e0c7c4c838308933f60c318cbd8309633760c5d8c9d830c0b3b60c25ccad83088b3360c9c94641546c19bca82bc2f58322fd058856b061ade6ac1864692b0617ba72c18fca94b06147662c18fc585a6a8583) (ReplayFast.packedGroup 6 0x1fff34a4dda249293424938a4c32f4a2931f3d30a4c7734829316733f24c25ccbc930c633724c258c9c9316333b24c7eccac930c0b3324c7c4c8c93170b3d24c2834b4933be33524c8914949317433924c5c24a49309033124c248c2d894249aa249f1262ca65c499aad9b1261ac64c498b519d1263c160d02aa24c2004c89308712224c3534f0930be92c24c5fa4d0934d892424c318ce09308632824c2c4cc0930b932024c59ccff130d0b2fc4df6c4df133be327c4c7734ef1332472bc4cd31ccf13224523c4c2eb4f71317292dc4c5da4d7130d0325c4c2884e7130a0b29c4c5cc4c713166321c4c204cfb131eb32ec4c20d4db13090904a853626100275898438956262ffe65898fff916263bc679898fd99662618166989868192626158a71899122946263d4661898b8590626141a7e8984b197a2616126e899a7893a2610420b10bb44c3534ad136c893344d0fc48d1322453d44c5a8cb5130d0b3544c5c2c9513355b3944c318ca51309633144c5fa4851316b33e44c25ccb9133a4705ea5b22610024c8986a69d22617065489865e992262d7a44898f9e9e2263b9a58898b399a22612e6488985b99c22618c6508984b1982262ec640898ef19fc262b265f0984299bc262c664f098b599dc26181657098f8999c262e16470985b19ec2617d25b098bf49ac2677c64b0991229cc262e865309b43898c261206430984919f42614025d0984109b4262d8a4d0985549d42612320b10aa84c2004ca1308712284c3534f2130b832c84c2ffcd21317ff2484c7ffce21316f52884c7bd4c21309f52084c57d4fc1309872f04c2e1cdc130a672704c5e5cec131f2f2b04c5bbccc13173f2304c22fcf4130cbf2d04c7afcd41315bf2504c76fce4131e712904c2dc4c4130c432104c327cf8131fa32e04c5d54d81354312604c7b24e81333c32a04d86c4c81351f12204d81c4f0130ac52c04d0fc4d0130cbd2404c7734e01316732804c79ccc0130b732004c318cffe316632ff8c5d8cdfe3085327f8c5accefe30c0b2bf8c76cccfe3080b23f8c2d8cf7e30be92df8c5fa4d7e3090325f8da1c4e7e30b7d29f8c2884c7e31e21065a50fc61a9a7df18681977c618166df18505937c63c1675f18631957c62cc665f186b1917c62ce679f18f59967c62ca669f18ee6927c617aa71f185d685fa2a3e30d4d30f8d86c483e360713f78c7d3cbde30b793778d63c49de308533b78c314cade316533378c318c8de316633d78c358cb5e31ed33578c59cc95e308133978c2f4ca5e31eb33178c782c85e30ad93e78c7734b9e30cbd3678c2f5499e31fd53a78c340ca9e30bad3278c5e9489e309513c78c2d142bb158f184009a3c61a9a48f185f49c3c62fd250f1a1b8983c618c640f184319fdc617265f718ad99bdc62ce64f718ff99ddc63b9a5771992399dc6197a477185d69edc62ed25b7185ea9adc614424b718f109cdc63d665371865a98dc62cc67b10a1b8c2004fae31fff2eb8c278cdae31de326b8c7f8ceae316b32ab8d85c4cae30bd522b8c7f54f2e31f412cb8dcec4d2e3095124b8c2084e2e3162928b8c5b84162161718400905c61a9a7e71865e979c62d7a6e718ee6939c63ce6767185b9959c62cc666718bb1919c63b667a7185b1969c6d0e26a718be0929c6140272718510949c63c4262718410909c612a27c71865a971c62e226c718fef931c64a027471862f951c6126264719c46911c62e1a78718b25961c618562550b438c200490e373b13838c5c04a0e30b410bea581c610024071bad89fec617d25fb18bf49bec610d24fb1bed89dec618c657b18ff199ec62d6647b1b9d89eec617aa5bb18bea9aec62d7a4bb185a082542e763080129d8c3534c7631f4121d8c2eb44d097db186a6976c610c66db18b39936c69c221dccbad8c3534ab63085332d8c314c8b630c633cd8c598cb363167334d8c7acc93631dcd38d8c32f4a36315a505ea586c616da41b1ad589fac62ca65eb186b19bac63c164eb1a3589dac62cfa56b1bd1899ac62d7a6410a358c7d3cf5630b79259856ac610026ab186a692ac617d272b18bf494ac63f5262b1847690ac619da7cb18534972c6141e6cb1846c932c69e6274b18631952c6166664b1a058912c62eea78b18fef962c6102a68b1845a922c63e8270b18ed9942c62e0260b18b318298a81630b4d3f98cec04be632b813798c932c4cfd4f3184009dcc65802573185a099cc63e8247318bea9ecc63d665b318b319acc62e660814a598c2004e66308532998c314cc6630c632198c598cfa630c132e98c56ccda631eb32698d64c4ea631fdf2a98c29f4ca630ab52298c22d4f26316210be8564c6180269318bba924c6126271319c46944c62c9661318525904c618567e318ed8978c62f626e3185c8938c6158276318bea958c62c8266318be0918c63b4a2c00bd18c59f4b4630c693518c2fa4946308533918c594ca4630c633118c358c84631ed33e18c7f4cb8631e0b3618c3364986309033a18c79143e71543186a6990c63e924431baa89e0c6197a58318b5e9a0c6cea248318ee69c0c6534a5031a3e8980c618d2403185f49ff4610a65fd18b299bf4618c64fd186b19df46412257d1848999f4610a21f30a3e8c2004f7a354d12de8c318cd7a30c1325e8c56cce7a35ad129e8d1744c7a30be921e8c5fa4fba30a692ee8cb004dba31fd126e8c2144eba31f412ae8c5cc4cba336370bea51746100279d18b29967463ca669d186b1927462ec671d1848994746196661d18b98907463e627ed18fe897b463baa6ed18b10820529da3267f3b68c9104ada30cdb3368cae048da3164b3d68c34ac693d5ad186a69ab4614fa4ad1855a9cb4613a252d1845a98b46580242d186769f34610a25cd185f49b3463e624cd18b299d3461ac60912aa68c2004c9a30d4d2268c584cf1a308532c68c5cc4d1a31f312468c2fa4e1a308512868c23b4c1a30ced2068c29a4fea317012fa8c298cdea3166327a8c284ceea31db32ba8c22d43fa16751840091d462ce67b5185b996d4618c6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48598b909c16679c250598b5098166171a405984d89fe6617125f9985c89be6615e24f9985709de66d732579985f499e662bd247999fa39ee663c523a84adcccca142e016b99862992e66bdd273998b3194e663c526c98b1ccc5ffc873317bd3eccc5df4bb330cfd36ccc2bf49b3317033accc7b0cab330c3f32ccc233c8b3315bb3cccc2eecb3330ba934ccc221493331f8b38ccc592ca333176b30ccc28ec83330b6b3f4cc2774bd331ed9374cc29749d334c993b4cc57a4ad330853334cc314c8d330c633d4cc598cb5330863354cc338c95331ed3394cc7f4ca5331f53314cc8bf485331f393e4cc2264b9330c05066c5b2663b4a55a8a64cc5ffce9330a292a4cc58a4c9330a390ac751266162678998f899626618c6689984b19226610a6709984b9942667e8e2192b04cdcf2481333a131df15fc66e3d25f198bff9bc6615464f1985d19dc66178a57198ad199c661afe47198f619ec661a3a5b198edd9ac662f764b1986259cc663c965319853598c6613b6431984359f4661aee5d19860c9b46674264d199b6d9d46677c65519848199466e79245198bde9e4663c1e59198bf69a466d85249198ed49c466119e511994a898466a3d2355aa08cc292cfc330b1b1705578663cfa7410b70cc5ffc9c3371e93b0cde7a4ac3365e9330cc35fc8c330d1d3d0cc2f74b4330a3b350cc24ec94331f8b390cc792ca4331e2b310cc5eac84330c6b3e0cc56ecb83317eb360cc597c983357e93a0cc7b0ca8330823320cc2e0c883317ff3c0cc35dcb0333a13340ccea4c90333be3380cc258ca0331e33300cc5c2c803322453ff4c5d0cbfd3090537f4c5b149fd31f053bf4ddba4164957e98bff99fa6138a47e986bb9efa63d865be9baf49afa674264be984119cfa6187e53e99df198fa618ea43e99aad9f7a6e7925de985f49b7a63c1e4de98ed48fd02ebd31e8d2af4c7bf472fd65e9867c8bc9a8bd36ca906385e7a62ffe59e985dc9a7a63cf249e99793835fae3d317b52574547a62d4661e9863e8240a83d30c633f74c2c4c77c55ee984009bba610a64ee9a4808c542edd30c712b74c2b24cdd308c9050451ba6100a7ae98be296ba6104a20beb574cfd1c17d14ae99e52933a2e5d316132974c244cc5d30c632174c358cf9d316732e74c594cd9d33f473ed8533a62ffe74e98b2f953a617ba64e9851d913a62c7678e98f1d963a63f1668e98625923a62c9670e98be5943a63c5660e98bd5903a618d67f6986b597da62b766f698ad593da63ed67769859d95da6185667698b5d91da63d867b69841196da61aee6b698bff92da618327369bab494da6177263698fbc90da619f27d698ac7975a61afe6d698b14935a61a3a4ba8bab4c5ffcaad3496932b4c79e48ad317b93cb4c35fcb2d308cf34b4c2e14a0d1496986009c5a618e251698bff985a698d241698f629f9a63b8a5e6984229b9a63f0a4e6985c29d9a63e4656698504999a63c1e46698f6c9e9a6119e5a69bb549a9a61afe4a698b419c9a63eea526985de989a616a24269861c9f1a62b525c698f809b1a62d823ecea634c5ffce8d350692a34c35fcc8d33a132234c3474f0d33be32c34cd56cd0d373c92434ca544e0d350810f07541a618e260698bbe901a62d067fa99cbf97ea6177a6fa986c693ea6141277a9858295ea615920b24b3d4c258c8f5309053dd4c5c2c2e855ba98fd0823ead7531fa10b9b52ea66ab617e8b9d4c7b94a75354a931d4c2afc875330693ed4ccb7cbb5334e736d4d31843cbd4da98ee69d6a67e8e3588aad4c7d8c118165a9ae00916a64d3e79a98bee966a6414e69a9a954926a62ffe71a98f61946a6753e61a98411906a63f0a7ea9846797aa63c1e6ea9843c93aa6166e76a9868e95aa6175266a994a891aa610a67aa98b2996aa66ab66aa9863192aa61ac672a98b3e9f2a2a55317ff101358aa618c642a986b19f2a61a165ca98f058bb6ad9531e492654c29242ca974a98f7299322a9530c713254c2d3489531ee53c54dc8a4b1530b2d3454c217491530c5d3854c2b0ca15316c33054c2fbc815317cd3f94c28b4be5321353794de3249e530a3b3b94c58ecae53093b3394c7e2c8e530c4b3d94c792cb6531e2b3594c586c9653169b3994c22aca6530c1b3194c2a6c865317eb3e94c2d6cba5371293694c2c949a53391f3a94d68a4aa5317753294c28248a53095f3c94c2a34b2531f953494c295492531fe10b725c4a618e251298f62984a6fc524129a71482822fc530c712f14c7924dc53562904af538a62c1a762990bf89702ac530c713314c8b048c530a553d14c292414115a2986389a8a62c1a4a298f4482e52e4530c712914d30a4c4531df92114c2fe4b8517c298bac82edab8531ec911365b0a63ed20a58a614c31c4e85364c92a14c77d4c8530bf52214c7e5cf0531eef2c14d20a4d05328af0626520a618e270298bda940a6ebc260298efa900a617ea7fc98bfa97f263be26fc98f6493f262c9a77c98f2d95f263f1667c9852f91f263d967bc98b4d96f26cb923ba0b5e4c5c0497930cd105785cf261a3a53c9944998f26752643c984b19f7262fc65dc984699b7262da64dc98f199d7262e1655c9912291b22cb930b4d22e4c2f74f3930a3b2ce4c24ecd3931f8b24e4c792ce39317ab28e4c31acc393169b20e4c2d6cfd930c192f64d5324dd931f952764c5934ed932da12b64c7714cd930bed052c51b2610e27ac985c196b266fa66ac9848192b261a0672c99ca294b26188a62c9854290b262d0a7cc985789732654226cc98ba19332615c274c98f4c8ec1aa9930811052a59326992244c98bda899faf1930ac32c64c5b0cd19321352464cd27ce1932ecb051d5432618e260c9851d9032612767f498fc597d263c966f498f1593d262fd6774985ad95d263c9a674984a691d262c1a7b49850496d263c926b4995f782c9296931e25196f5cd265a2a53498b2098d2610c243498fb29f526162a5d498432832b2da930ce10b8c535264cfe7549867a93242aa93087132a4c35348a930b833ca4c5ffcb293) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b8585fe9ce161a3a53859d4998e16c13243859b6d9f61612c65d858f079b6162e164d85846c9d616448a5585868199616ea0a45858bf49e61610a6598586319a6162ce649858ee69c616155a51858656986165a16203ca0c2c2004fd0b08712f42c3534dd0b0b4d2742c2e0ced0b17ff2b42c2db4cd0b0bcd2342df014f50b1fed2d42c2c74d50b0d7f2542da814e50b3be32942d6814c50b3a932142cdb6cf90b60992e42c258cd90b09932642c354ce90b08d32a42c78ccc90b170b2242c2064f10b22452c42c240cd10b0d032442dd414e10b17e92842c214cc10b1e532042cd56cfe0b0c632f82c5d8cde0b1e232782c248cee0b08632b82c59ccce0b0cb32382c5b14f60b1dcd2d82c7814d60b1ead2582c56b4e60b0af12982c5c64c60b6d492182c2054fa0b0a152e82c2444da0b17012682c58843f1175058400954161a9a65058fff91416125279058f14964163b9a69058b399241616e671058631944162ec6610584299041612667e0585999781616c66e0585f4938162e0276058f1095816102a66058fd2918163daa7a058aea9da22b40b17ff06bb5a8161a9a4a058f899c81647c65205a8e09881612c642058ed68b04af80b17ff2e02c35dcd80b78792602da014e80b3be32a02d21e4c80b44992202c7994f00b1e0f2c02c2364c9f168058400920161a9a70058bff94016caf26005b27c90016124a7ff9861297fe611b26ff98f0793fe6893277f9b04c95fe61afe67f9bcfc91fe612527bf98f1496fe63b9a6bf98b3992fe63ce673f984b994fe616e663f9863190fe62cc67df984b1977e62ec66df98ef1937e62c6675f98569957e617e665f985b1917e69ef21700bcfcc5ffcb3f346f934fcc5fa493f315e938fcc87d4a3f31da930fcc2ea483f30c053f7cc233cbdf3158f377cc2bf49df321c73b7cc5fb4adf30cbb337cc7e2c3db546f986a69ebe610a65af986299abe614a64af986319cbe62cc652f984b198be610c642f986699f3e62ce65cf98ef99b3e63ec64cf98bf19d3e63c6654f9a27c87732c9f35f19265c513e6100278f98438963e62ffe68f9a7bc923e62e0270f98670943e6174a60f98460903e616227f798b6f97de62fc26f79852882bc29ef30b833bbcc2ffcaef317a933bcccc248ef30be13dbcc2a14b6f30b1135bcc316496f30b9939bcc7864a6f31f5d31bcc288c2d89437984009f5e6102a5d7985d29b5e62e024d798bd49d5e66612557985f08a1a2caf30b4d22bcc5ffcf2f31e652cbcc57b4d2f36db924bcc35fce2f30ba328bcd97a4c2f30c2520bcc2364fcf309832f3cc783cdcf30cbb273cc7e2cecf315bb2b3cc7b0cccf30823233cd69e4f4f352d90b6f569e610026a7986a6929e62ffe7279a51c949e6125262798f14909e63b9a7c7985b9971e62ec66c798b2f931e616c674798472951e62e026479861f911e62f527258bc3cdf0e4b0f31e6533dc5a1e62b461ec2a43cc3534e0f30b13283cc7c4cc0f30c63203cc258cff7308532fdcc2cccdf73097327dcc7734ef733f472bdccd6dc2fd167b986a691ee62ffe7bb9b6dc96ee61afe6bb9b15c92ee677c673b9858994ee63e2663b9863190ee612c67db98429976e612e64da8b6dcc35349b730b833adcc5ffcab731fff32dcc34748b733a933cdccdb6cb373165f34dcc258c937308e538dcc5c2ca3730c3f30dcc8914837309033f5cc340cbd73087d375ccd56c9d7317433b5cc5fa4ad737611335cc7cf48d731e293d5cc7734b5731673355cc318c95730933395cc2ccca5731fa5040a58ae62ffe42b985d19f2e6e9725cb98f079b2e611b24cb9a3749b862e9730d4d2a5cc5ffcc97329b7225cd1264f17316df2c5cd4364d173165f245cc2394e1730c3f285cd1ce4c1730853205cc794cfe730c632f9cc5d8cde731673279cc32ccee731dcd2b9ccfd1cce7315a5040a51ce6e4b27b398bd496ce6ec726b398bf492ce67e8e733990fa94ce62ce663398f3990ce612e67d3986b9974e616e66d398602934e618c675398b31954e612c6653986b1914e62ec679398ef1964e63fc669398649924e62ea671398b19944e62d6661398fd9904e615a67e398ed9978e62e166e398559938e616c638fcbb1cc2004ac731e29331cc5ba48c7373b13d1cc5c04b4730815351ccb8cc10c54a3985c19c8e62fd252399fa3988e643ea4239b3d4825caf8730c012e1cc31c4d87317ff261cdfc64e8731e252a1cc2494c87315c5221cc7f14f0730c252c1cc2364d0731e0f241cc35dce0736099281cc35fcc0734499201ccef8cffb363992fecd0364dfb3082327ecc5b7cefb3165f2becc7dd4cfb30c3f23ecd4b64f7b372592decc76a4d7b30ba925ecc5fb4e7b308cf29ecc7b6cc7b309db21ecc576cfbb31ddb2eecc7e2cdbb30c4b26ecc592cebb31e4b2aecc2d2ccbb31f2b22ecc28ecf3b30d3b2cecc32ecd3b3084b24ecc24ace3b30a7b28ecc7bacc3b309dd20ecc5a0cfdb30ca32f6cc76e4ddb309b9276cc2ef4edb30d8d2b6cc58c4cdb30cb1236cc22c4f5b308392d6cc2824d5b31641256ccdf84e5b31ee106c454b661a9a62d985c190b6610a67cd986299736618c66cd98b31933662ce674d98685953663ee664d98ee6913667e8e78d98ba196366125268d98ad2923663d7a70d98b2e85eb2a1b31f31306cd4d642e6140d98f619fd662b765f598edd9bd6617764f598fc59dd66189657598b2599d66105647598f4d9ed662cb65b5984ed9ad6614964b598bf69cd663b525958a9acc2004c6b3087121acc3534fab308512eacc7e44dab3263326acc2bc4eab31dcd2aaccfd1ccab30cd122acc24a4f2b324730bf456566180269598bff925663eea71598b2f945662dbe6159861f9056688b27e598b20979663c826e59b92c9396610a67659852995966bdd2665986319196612c67a598bf09696610c66a598671929662fc67ac0b92cc2fa4a4b315e9312ccfd1c84b31e733e2cc25ccb8b30b73362cc598c98b309633a2cc5d8ca8b30ae3322cc2d8c61f9445984009e1661802585984389a1662f82) (ReplayFast.packedGroup 6 0xb333f4ac32ccbd2b17c1374ac318c9d2b17633b4ac218cad2b1e53334ac5c048d2b17e93d4ac78a41aed5a958bff9aa56f92a4a958bda9ca562cbe529586aa98a56166e4295a0c29f492f92b17ff2e4ac2cdcd92b2c79264ac5ffce92b67e52a4ac5714c92b08d9224ac783cf12b0d772c4ad1264d12b7d15244adf494e12b7a15284adfc54c12b6f25204ac78a42fd17f1586a697c5610a66f15862993c5614a67715863195c562cc6671584b191c5610c67b15866996c562ce66b158ef992c563ec673158bf194c563c6663158ee690c5612526f84be8ac2004ba2b0871368ac35349a2b17ff3a8ad0614aa2b6815328ade8548a2b0be93c8ac214cb22b0c53348ac294c922b0c63388ac598ca22b0963308ac218c822b0cd33f0ac59ccbc2b1df3370ac7d8c9c2b17e33b0ac78ccac2b1dcd330ad3de48c2b0929247c5e85610025a159fa39a8562fca4a158b399c8563ce6521584b99885616e6421586319f0562cc65c1584b19b0562ec64c158ef19d0562c66541585699905617e6441585b19e056bf0a1f10ac0ac33842e0168158bff920563b52701585d494056119e6015857e9005613067fe5865d97f963f166fe5867593f963b7277e5849895f96454e0c3eb3f2c80f48fcb65e93df2c2d34b7cb17ff35f2df49497cb5c0139f2c32b4a7cb0d5d31f2c5f7487cb1e3b3ef2c592cbbcb16bb36f2c260c9bcb16df3af2c7b0cabcb1fb532f2c7df4187d45e586a69e7962ffe59e585a49a7962e9249e586629c79677c651e58589987963e2641e586319fb9612c65ee584299bb9612e64ee5bd729db963b9a56e5859b99b96123a46e59c5385fa2f5cb17ff2d72c35dcd5cb0b372572cfd1ce5cb6ae92972c5fa4c5cb0a692172c78a473017ce58bff97396134a6ce5840a93396143a0b36ba72de394a9cb0be93272d5d9489cb41e904295e3962ffe58e58ed49a39618d248e58fd49c396119e50e58f0798396130a40e5846c9fd962fba5f65851d9bd963f164f658bd59dd9618d63340abb2c2004cecb087123b2c2e0cf6cb0bff2db2c5ffcd6cb1fff25b2c2fa4e6cb085329b2c314cc6cb0a5321b2c794cfacb0c632eb2c598cdacb096326b2c5d8ceacb08632ab2c338ccacb0b1322b2c254cf2cb0a932cb2c7d4cd2cb0d3324b2c27cce2cb17e328b2c78ccc2cb0cb320b2c33e4fccb67a52f32c2364dccb1e0f2732c35dceccb60652b32db194cccb17012332c78a4f4cb0ce12d32c2c44d4cb17e12532c2bc4e4cb1e052932c2264c4cb0d192132c7974f8cb15c32e32c7a642d896c658bff9319616ca746585f0951961622646595089119612427865917e961963ba26865861f92196119e70658b7e94196717e09dcb032c200480cb17ff3fd2d0694bf4b170137d2c2f849f4b0b113bd2c8bf4e54957a58bc882bc2cf4b080123d2c3004f74b17ff2dd2d7004d74b17dd25d2c28ece74b163b29d2c78ecc74b1f8b21d2c312cfb4b164b2ed2c5e2cdb4b15ab26d2c5b6ceb4b16bb2ad2c35dccb4b48a522d2d4a94f34b0d6d2cd2c360cd34b7ea524d2c5aa4e34b164128d2c5f04c34b170120d2c5ffcf1497ea5840097a962ffe6ea58fff93a962b1e76a58f5495a96180a66a58f2091a962e027aa585b296a96102a6aa58fd292a96430672a58fba830faa54b17ff3152c56f4854b16df3e52c563cb94b1ec33652c3014994b21833a52c33e4a94b0c3f3252c7df4894b1f7504c15e2963eea58a58b6f9a29642620c3ea452c5ffce14b0a292852c58a4c14b0d6d2052c56f42b1d7f25862c97c963c522308b792c20049e4b21933b92c2fa4ae4b0b733392c5ea4b73147258ee2996a2f64b15bb2d92c2eecd64b1f8b2592c592ce64b0a3b2992c336cc64b24410aee50c962d720ce8be92c5ffcba4b1ee53692d04941aed4d25a3c282302ea4b08012a92c2c4cca4b1f132292d21e4f24b0c632c92c258cd24b08532492c25cce24b3f472892cd3c4c24b1e2105f450496ac4a5824bf12c778cbc4b16333712c2b4c9c4b0bf33b12c2d8cba89562586a699896169a46258bff9e89615465a2585d19a8962b464a2586bf9c8963d865225868e98896177642259b6d9f0962c965c2586819b09619b64c25ba829d096195a54258bf499096155a442584299e0966e4a1dccac12c2004d04b0d4d2412c5ffce04b7b852812c35fcc04b54c52012c28a4ff8b09292fe2c58a4df8b1e2927e2c7734ef8b158f2be2c59cccf8b1e7323e2c25ccf78b0b732de2c318cd78b166325e2c258ce78b176329e2c778cc78b085321e2c58ccfb8b0ad32ee2c2fccdb8b1f1326e2c2d8ceb8b3be32ae2c5c04cb8b17c122e2d3de4f38b1e0f2ce2c2364d38b66c524e2c7fb4e38b396b28e2c2fa4c38b08db20e2c336cfd8b1da92f62c312cdd8b164b2762c29aced8b1fab2b62c2eec7e8166c5860091b16169a7ac585ee96b1614766ac58b1d92b163f1672c5862594b162f1662c58fad90b162db67cc58b2097316195a6cc58532933161aba74c58ade835b2a98b17ff3262de514898b17e93c62c57a4b18b1fed3462cfd1c918b1da93862c59cca18b1e733062c25cc818b0b733fa2c318cbe8b166337a2c258c9e8b17633ba2c778cae8b163333a2c2b4c8e8b0bf33da2c7c4cb68b0b6335a2cef8c968b5d4539a2c783ca68b08d931a2c2f74868b5c013ea2c888414755d4584009b51610e24d45a7bc9d51643ea55458b80995163c0a4545867096702f28b08012ca2c3534d28b0b4d24a2c2e0ce28b085328a2c314cc28b0a5320a2c318cfc8b16632f22c258cdc8b08632722c2c4cec8b09532b22c334ccc8b16732322c77ccf48b0d0b2d22c7d8cd48b1f532522c5f8ce48b1e332922cef8cc48b1dcd2122c2ab4f88b0cad2e22c7d6cd88b0cdb2622c7e2ce88b164b2a22c28ecc88b0bbb2222dbe14f08b1ddd2c22c2974d08b1ec32422c208ce08b17432822c2414c08b0b192022c2264ff0b08192fc2c33848bf16f85840093e1610e277858bff95e1611b26785b47c8783a8f0b0a510b6f5ee161a9a5b8585a69ae162ffe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb853a46c328ca91b1fc53246c2364891b0d8d3c46c2824b11b0b513446d8234911b16313846c26c4a11b17210edc582361802408d8f089fc362c825f0d85089bc362dca4f0d8f709dc3618aa570d854a83622ce1b0b4d2386c5ffcf61b780d2d86c7e2cd61b0a3b2586c32ece61b690d2986c32b4c61b0cdb2186c592cfa1b0bbb2e86c7b0cda1b0bdd2686c208cea1b08fd2a86c2364ca1b16832286c783cf21b0b3d2c86d6834bee9690d86a6924362ffe710d857e944366dda610d8b41904363c1e7e0d859e97836b41a6e0d8ee6938362ce6760dbd1a9583618c6660d8ef1918362ea67a0d8f799a6d2b41b091d3506c5694941b09293906c5eb4a41b17733106c7dcc841b08f33e06c318cb81b16633606c258c981b08633a06c2f8ca81b0c533206c234c881b6dd5285a5e036169a580d8bff9a0363eb6480d8add9c036195a500d8f61980369972400d84119ffd611b25ff5a96c9bfd63c1e4ff5afba9dfd6123a57f58ad299fd6a16a47f58ed49fdd2f7eb0c712dfac2d34d7eb17ff25fac7844e7eb21c729fac32ecc7eb0abb21fac5aecfbeb1ebb2efac26ecdbeb1f8b26fac312cebeb164b2afac792ccbeb0d4b22fac7b2cf3eb1e2b2cfac5a6cd3eb1f5b24fac56ece3eb087b28fac22acc3eb0beb20fac332cfdeb162b2f7addba4ddeb0cad277ac7b0cedeb0b6d2b7ac208ccdeb0b85237aca9a4f5eb61752d7ada5d4d5eb1fc5257ac2364e5eb1edd297ac30fcc5eb1e0f217ac597cf9eb0d8d2e7ac2824d9eb0b51267ace904e9eb1db12a7ac2a54c9eb1631227ac5b7cf1eb0a112c7ad4b64d1eb0c55247ac2fb4e1eb5f75287ac2474c1eb15a5207ad42d4feeb17a9329a57dd61a9a6f7585ff93dd63b9a77758f3995dd6c06a67758b3191dd617e61f5cbdbac2d34b6eb17ff35bac5ed496eb21c739bac32eca6eb09bb31bac7e2c86eb0d4b3ebac78acbaeb1f5b36bac56ec9aeb087b3abac58acaaeb76e932bac32b48aeb1ec33cbaca9a4b2eb57e534bac31c492eb093138bac2634a2eb33850ed8585d68dd20b24a0bac5ffcfceb2c792f3ac5ffcdceb4235273ad71d4eceb0c3f2b3ac2d34cceb17ff233adf1d4f4eb0d772d3adb1d4d4eb1e0f253ac2364e4eb17dd293ad58d4c4eb0a3b213ac2db44b097c758bff88a9ab8eb1f752b6a5b1d610e24c7586a69d1d62ffe54758b2f991d6b66a4475beda9e1d618c6587584319a1d619c6487585899c1d62ce65075917e981d6876a40758ee69fed612525fb5a85a9bed618a64fb585299ded62cc657b584b199ed63ec647b58fa99eed62fc65bb5844c9aed616224bb584d69ced62fc253b5857898ed69a4a5ee8a1dad16d416997db585a6976d63bc66db58429936d62ea675b58f79956d6a16a65b5b4da916d616da79b58656966d6ea6a1f5ab4dac3534936b0b8338dac2ffca36b17ff30dac7734836b1e733f5ac25ccbd6b0d73375ac2dcc9d6b16633b5ac258cad6b0d63335ac5d8c8d6b0ae33d5ac284cb56b1e93355ac76cc956b0c73395ac2fcca56b080b315ac7c4c856b170b3e5ac2accb96b0b63365add754996b22fd3a5ac5e0ca96b0b11325ac7d74896b0d7d3c5ac5f84b16b0be1345ad80d4916b17d1385ac2c3492c150b58494982d6123a1de8a05ac21c4fe6b0bff2f9ac298cde6b1e63279ac598cee6b09632b9ac2b4cce6b0bf3239ac7c4cf66b1f5d236056cd61a9a6b358bff92cd63b5273358fd494cd63dd263358bd490cd6f46a7d358ee6974d69a6a6d358ad285b7a9a6b65353a9ac7e2caa6b0a3b04ee594d61002453586009e4d6169a59358bc59a4d63eb649358f6d9c4d6195a5135857e984d62fda41358f329f8d615ca5e35840a9b8d62c824e3585999d8d63c823872ab1ac2d34cc6b17dd231ad32e44dbd7a358b39968d616e66a358631928d62ec672358ef1948d62ea6623585b19b752846b15bd3e1ac2774b86b0a3b361ac78ec986b1f8b3a1ac592ca86b15bb321ac5aec886b16833c1ac23f43d8558358bae82bb2d06b0801241ac218ce06b0cd3281ac96942e0160358400900d62ce67fd58f3997f5612e66fd585b993f5618c677d58b3195f5612c667d58bb191f563bc67bd5864996f562ea66bd58f7992f5615c673d5856994f563e2663d586a990f5616c67dd5b6ea97756fe4a2182b6eac20049bab0ae9187a5d756100255d585c19975617fe45d58fff9e7563cba59d58ba19a756a3aa49d58bf09c7561a1a2af8a8eac2004c3ab087120eaca844fdab0af12f6ac2f84ddab0ae1276ac5c04edab1e29044c55b56438e66d58b5d91b562c967ad58f1d82772b5ab45e5356ac5ffc95ab3f272e6a5cb56122652d5b97498b561ac642d5850e9f35618d2307aae6ac3534d9ab0cf9266ad6a54e9ab0b6d2a6ac5d3489a964d58bff8b1e289ab17ff3c6ac2cdcb1ab0a1d346ade15491ab2c79386ac2d34a1ab17ff306ad0d5481ab5c013faac80f4beab0cad37aac35749eab17dd3baac78ecaeab164b33aac5aec8eab0d833daac260cb6ab096d35aac5b7c96ab1ec339aac7df4a6ab0c3f31aac7ed4e9c9435584009f556169a5d558bff9b55611b24d558f079d5561aee55558fd499556c12a4555a24c9e55610a6595586299a55614a6495586319c5562cc6515584b19855610c6415586719f9563ea65e5584f99b9562fc64e558f199d956e8aa56558b809995617c24655b6329e95616ca5a5585889a95654224a5586ae9c95612425255917e989563ba2425586569f156187e5c5584679b1563eb64c558b7e8a752e8ab08712a2ac2e0cc8ab0bff222ac7ffc8cc978558bff961562f6a68558fba92156187e70558b2f9415612ca605586aa90156fb2a7f95846c97e563c1e6f9586bb93e563f527795b04a95e5689326795842991e5614a67b958f2996e5618c66b9584b192e562ec67395843194e5619c663958bf190e5619666064becac2004bb2b0c0136cac2d349b2b17ff3acac2f74ab2b0a3b32cac7e2c8b2b178b3ccac7d6cb32b0cad34cac3574932b74e538cac2994a32b7ce530cac5904832b) (ReplayFast.packedGroup 6 0x771d858995c762fc6671d9df191c7618327b1d8f2c96c762bc26b1d860892c761022731d858894c761412631d8b2090c7619d27d1d8fb09747614ca6d1d8bca934761112751d84c48ea7aaa3b1ec523925947617fa451d85d19e476659e711cac8ec2004d23b0ba1248ec76842e01711d8bff94476e09a611d8ff690476163a7e1d9cb5978763eb66e1d846d9387619b6761d856d95876166e661d8fc59187618967a1d8b25968761a966a1d8fac928761056721d8af5948761556621d85d59087614d67c1d85759707618f66c1d8695930763f56741d85dd950761296641dabf6910761692781d8ba4960763e8a681d9df1920761626701d8f899407618c6601d84b19007610a67fed84b997fb62fd26fed86bb93fb61a9a77eda5728f1eaafdb0cf933f6c20048fdb0d4d3df6c2e0cb7db17ff35f6dd33497db4f2d39f6c7894a7db15c531f6c236487db1e0f3ef6c35dcbbdb696d36f6ded349bdb0a453af6c2514abdb0c7932f6c563c8bdb72ed3cf6c76a4b3db7a3534f6c5ea493db1dcd38f6d1bb4a3db170130f6c798c83db09633f76c5c2cbddb1ec33776c5b7c9ddb08233b76c5d0caddb165d3376c7af4b41946ed86009ebb63c825aed8b209abb62c624aedbc1a876e2e5db0c712976c3534c5db17ff2176dcdb4f9db1dcd2e76d42d4d9db08532676c314ce9db0a532a76c318cc9db16632276c258cf1db08632c76c338cd1db0b132476c342ce1db1f532876c5f8cc1db7b6d2076ca844fedb0b112fb6c2e24dedb22fd27b6c2824eedb0c3f2bb6c2d44cedb1f7523b6c24c43b617b6d85c196db62fc26b6da8ea92db62cba345eb9b6c2004a6db167331b6c79cc86db0b733eb6c318cbadb166336b6c5d8c9adb1de33ab6c214caadb0ad332b6c2d8c8adb1de93cb6c78a4b2db230934365a5b61a9a496d8bff9c5b62e9a516d8fd4985b68d5a416d85229f9b618f25e6d8ac79b9b62cbe4e6d84389d9b618e2566db836999b610c6466d85319e9b63cc65a6d86319a9b62cc64a6d84b19c9b63bc6526d8429989b615a6426d8f899f1b63bd25c6db4369b1b62bc24c6d8bf09d1b615e2546d8b04991b61412446d86189e1b61292586d86c687b0ad0db0b112436c28641731706d8400941b61802606da1d6901b612c67fad8b7197eb614a66fad8ef493eb63c5277ad8b8095eb62f8267ad85f091eb616ca7bad849096eb62c826bad847492eb611a273ad8ba894eb63b7263ad8f81876c2875b08013ed6c21c4bb5b0c7136d6c5ffc9b5b17e33ad6c7c4cab5b099332d6c7b0c8b5b08fd3cd6c328cb35b090d34d6c3634935b1e8d38d6c2824a35b0c3f30d6c5824835b3af905785fab617065ead85ff9bab63ffe4ead8ba19dab63cba56ad8bae99ab66f2a51d4a356c2004f55b17ff2d56d1264d55b60952556c214ce55b0c532956c294cc55b0c632156c598cf95b09632e56c218cd95b0ce32656c7d4ce95b09f32a56c5f8cc95b1e332256dd154f15b17012c56c5f04d15b0be12456c2d94e15b09212856c23a4c15b2a112056c2344fe5b0bd12f96c76e4de5b16fd061f53cb61a9a772dabe695cb62e9a672d8bff91cb6ef9a7b2d8b2f96cb6b45a6b2d8f0792cb63f52732d85f494cb610a6632d862990cb614a67d2d8631974b62cc66d2d84b1934b610c6752d8671954b61626652d8fa9914b613e6792d8bf1964b63c66692d8400924b62ffe712d86bb944b63d86612dba2a904b611fa7e2d85c2978b62e026e2d8651938b617c2762d85b2958b61242662d8f46918b654227a2d85e8830fab45b08013516c3004945b17ff3916c2614a45b544d3116c5784845b08113e16cfd04b85b16413616c35dc985b1ec33a16c76a4a85b1e413216c23f4885b0be93c16c328cb05b08533416c294c905b1e8d3816c318ca05b09633016c30fc805b08633fe6c338cbf9b2a1137e6c25949f9b28690b805df362ffe5bccabe6c5ffccf9b61cd23e6c783cf79b55cd2de6c31e4d79b158f25e6ddba4e79b63cd0b2f54f3617221db0b1e6c31c4879b1ec33ee6c23f4bb9b0b8536e6c328c9b9b0b253ae6c363461ad55cd8bff997362cbe45cd86aa9e7361a9a59cd8bff9a7361aee49cdaa629c736c12a51cd849491092c39b098520e6d4b34fd9b0c712f66c5ffcdd9b0c792766c563ced9b76e92b66c2c94cd9b0c192366c2c14f59b1ec32d66c2824d59b08fd2566c7964e59b1649065154b362ffe62cd9fa090b361aee7ccd8f61973363b526ccd841193336f4f20be8ba66c5ffca99b08cf3266c5ee4899b534d3c66ded34b19b70cd3466c783c919b664d0b2f5c3361a9a50cd8bff98336175240cd85f49fd3610a65f4d86319bd362ce64f4d8ee69dd362cbe574d86aa99d361aee474d84949e512f69b17ff2da6c2364d69b1e0f25a6c35dce69b4499284a54d361a9a634d8bff90d362e9a7d4d86349753617d26d4d84299353618a6754d85299553618c6654d8b319153612c6794d8431965361626694d8fe9925363ea6714d84f9945362fc6614d8f19905362cbe7e4da7269793611b26e4db5268783a9c9b17ff3b26d6934ac9b1e0f3326d51348c9b08113d26c33a47e815a4d8bff9a936110a4a4d86bb9c9361002524d86a698936e8aa424db41a9f1362e025c4d8bb69b13617c24c4d855c9d1363ba22a10aa26c3064c89b47010f61511361002784d860a96136142a684d8610921361a821700b826d6b54a09b0bb93026c5d14809b1f453fc6c2914bf1b094537c6c5ffc9f1b0b373bc6c59e4af1b17b933c6c31e48f1b08cf3dc6c563cb71b417535c6c2974971b0d5d39c6c35dca71b0c0131c6c31c4871b0b4d3ec6c5ffcbb1b1ee536c6dedd49b1b7bf53ac6c7dd4ab1b0c3f32c6c5b7c8b1b165f3cc6c3554b31b670d34c6c2db4931b0cad38c6c7d6ca31b08db30c6c336c831b0adb3f46c7e2cbd1b0c4b3746c592c9d1b0d4b3b46c20acad1b1f2b3346c28ec8d1b09cb3d46c2bacb51b1e1b3546c7a6c951b0c7b3946c34aca51b0bbb3146c252c851b76e93e46c7b0cb91b0bdd3646c23f4991b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5b2081c7e2cfc071e2b2f01c5c6cdc07169b2701d680cec0708952b01c2e54cc071d952301c2704f4070c6d0b325680e169a6a03abfe9280e2dda5202b901c5c342b69520390608be42c40717012101c96247d917c0384009700e17fe6c03a8e09300e77c67403a9ee9500e448a64038b519100e1a16780385859600e2e16680386319200e2cc6700384b19400e3bc6600385699000e17e67ffd8f3197ff616226ffd8fae93ff619c277fd9cd283162affb0c7133fec2d348ffb0cad3dfec29b4b7fb086d35fec31b497fb1ec339fec3234a7fb2f9131feccf34edf943fd85a69f7f62c1a5dfd8f619b7f6146e4dfd98569d7f6191a55fd8f2d997f63f1645fd97c89e7f62dda59fd86569a7f614da49fd84369c7f618e251fd9856987f6191a41fd8f2d9fbf63f165efd8f159bbf62d364efd97c89dbf6141256fd860099bf695fa46fd8f6c9ebf63bfa5afd851c9abf61462370ca57ed92f4e5fb0c31297ecbe844aa162fd86448278285fb0a3b3e7ec877c76015cfd864d9b3f615364cfd8fc59d3f6189654fd8f15993f612b644fd9a4f8b802f1fb08632c7ec798cd1fb0b63247ec318ce1fb0963287ec5d8cc1fb0c0b207ec5c2cfefb0b732a5e57df62d7a6f7d9a6393df62ce6777d84b995df618c6677d84b19aaf28efb0c013dbec7654b6fb0b9535bec27042cc94b7d84009cdf63e62537d8b9898df610a2437d851085c02fafb17ff2ebec31fcdafb1e7f26bec7e1ceafb16672abec215ccafb08af22bec27bcf2fb15ef2cbec5cfcd2fb651d24bec35fce2fb70bd28bedd6f4c2fb52a920bed56f4fcfb433d2f3ec7fb4dcfb0b37273ed9354ecfb45bd0b6f559f62ffe4e3cb33ec214c8cfb16533d3ec318cb4fb0d63353ec59cc94fb0d0b393ec782ca4fb22452aee589f610e2427d9d499f1f651265c7d8b149b1f6180a4c7d84b19d1f677c6547d86a9991f611a6447d8f199e1f62e16587d840c9a1f6448a487d868c9c1f62d8a507d85708f992c0fb0801203ec3004ff7b0d4d2fdeda774df7b609527dec5d34ef7b09292bdec214ccf7b0c5323ded3de4f77b0c632ddec598cd77b086325dec7d8ce77b170129dec7904c77b0ce121dec2e94fb7b16412edec2304db7b1e3129e6536f66b2a0c00badec5ffcc17955bd8bff996f63eb20b36a2dec2004f37b0d4d2cdec5ffcd37b4ebd24ded0614e37b0be928dec5fa4c37b7d2520dec29a4fd7b08ed2f5ecd744dd7b7a950b8053af610a676bd8b2995af618c666bd86b191af62ce67abd868596af63c1654bcb55ec302c7e354abd84389caf6431e52bd8b6895e92c57b1613215ec344cf97b0c632e5ec5d8cd97b1673265ec342ce97b090b2a5ec8914eec164bd8600912f618e278bd8bd8962f63f6268bd8b18922f618625f3cb85ec5ffca17b4f3d305ec79e4166d40bd8f189fcf614625f3d8b209bcf61aa20a08a79ec5ffcee7b591d2b9ec218cce7b1e63239ec2d8cf67b0c632d9ec258cd67b1763259ec302ce67b170b299ec2dccc67b6d9d0b6f50cf697ba7d3d9967974f6f07a6d3d8b12934f6138a753db26a954f6ffba653d8bff914f6404e793d8bff964f6166e693da0c2924f6fa4a713d85ee944f61476613d8fc5904f62f567e3d8635978f6cc7a6e3d94a8938f63b52763d8fd4958f666821e0eb31ec5ffc8c7b08533d1ec594cb47b0c63351ec358c947b1673391ec342ca47b1e0b311ec8914847b0d033e1ec240cb87b167d361ecf0fc987b08cf3a1ec35e42b1d543d8600990f6169a443db9a490462f07b46dd2c1eda1e4d07b15bb241ec2eece07b1f8b281ec592cc07b0a3b201ec336cdfb97fdd8bff97f761a3a0b36b7eec5ffc9fbb52a93beecb1e4afbb0b4d33eec5ffc8fbb0b373deed0614b7bb0cad35eec35742bb94bdd84929cf76184a46dca9eec5b14c7bb163321eec78ccfbbb0c632eeec258cdbbb167326eec342cebbb160b2aeec340ccbbb3c3f04815177619a21730bceec78ccb3bb170b11795a776c12a49dd9d499c776512651dd84299877612c641dd9df19fb7618c65edd8bf19bb7611a64edd8f199db762be656dd8b8599b762ce65d5ca36ec2004f5bb08712d6ec3534d5bb17ff256ed4574e5bb0d59296ec2364c5bb0b37216ec783cf9bb0d772e6ec79e4d9bb1fa1266ecea4ce9bb28932a6ec3474c9bb0963226ecef8cf1bb60952c6ec5f8cd1bb08d3246ec5b4ce1bb1e33286ec57ccc1bb17f3206ec5c2cfebb08532faec8914debb0c6327aec218ceebb16732baed7574cebb174d23aec24a4f6bb4f792daec5c04d6bb0ce125aec2c44e6bb17e129aec2bc4c6bb1e0521aec5b14fabb1e99068c575761a9a6d5d85c193576e8aa755d8ee69557688ba655d8fd491576188a795d848296576d06a695d8bae85d0a92bb175138aec2d446dc9515d85a6985762ffe415d90539f9769b3a5e5d8f079b976973a4e5d85e69d976155a565d859b999763cf2465da4ce9e97614765a5d849d9a9763f164a5d8f259c9763c56525d8bf598976c9aa425d8fd09f1761a3a5c5daa8e9b1762ffe4c5dbb749d176164a545d8402991761aee445d84009e176c12a585d9d499a1765126485d84299c17612c6505d9df19817618c6405d8bf19fe7611a65f9d8f199be762be64f9d8b859de76e8aa579d843199e76448a479d8b809ee762d8a5b9d85f09ae76150a7f00a5ced9354e73b0b4d29cecc0f4c73b17ff21cec2db4fb3b0b372ecec7e8499716d9d8b3a8f8fa9b3b17ff3acec2cdcab3b1e7932ced86748b3b178b3ccec7e2cb33b0a3b34cecb1e46dd9499d8bff9c6761aba519d963c85f72c33b17ff20cec7e84fd3b6a9d2f4eca29cdd3b0b4d274ec5ffced3b0a3b2b4ec7e2ccd3b1f5b234ec32b4f53b0b6d2d4ecb1e499716a9d860092a7618e2729d85a694a762ffe629d85e690a761aba7c9d8b2f972761aaa6c9daa8e932762fba749d851d952762c76649d8fc5912761896789d8f15962763b56689d8bd59227618d6709d854d942766682609d8ed49027652a27f1d842997c7614a66f1d863193c7612c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ed3609c771498272a291a4f5d04e1002541386a69904e170644138fff9e04e2f1658138f659a04e3c56481386559c04e2f56501386359804e1ad640138b4d9ff8e3e765fe38add9bf8e10f64fe39a4f9df8e3d8657e3841199f8ea9c647e385d09ef8e3b425be38fd09af8e3b8e4be3847d9cf8e2e0253e3843198f8e3cc643e385b19f78e18c65de384b19b78e2ec64de38b199d78e126655e385999978e181645e38f899e78e2e1659e385b99a78e77c649e391229c78e2e8651e3a3719878e7c7e41e386819fb8e12065ee3b1719bb8e2e7a4ee386889db8e3b9a56e38fd299b8e3eda1fe4a371c21e4f5c71dd72d71c2e14d5c70ca32571c5ef4e5c716372971c7cf4140562e385c190b8e1a067ce384819738e17866ce38bde9338e2d8a74e38f828be42a9c70c013271c31c489c70b4d3c71da18cb1c70b6d3471c2f3491c71eed3871c5bb4a1c72a693071c595481c72f913fb1c7b64bec715e137b1c7c149ec71ec53bb1c2714aec7084533b1c7e148ec761433db1c2824b6c7236135b1c593496c7160939b1c5f04a6c71f0131b1c256c86c70d5b3eb1c312cbac7164b36b1cc89c9ac715ab3ab1c56a4aac7646332b1da58c8ac708fb3cb1c7becb2c7586305fd5a58eecc6496384eb9c58e3dae51638eeb9858e10f241638b1b9f98e51c65e638aeb9b98e2d7a4e6386029f00aecc708012b31c7ffcccc71e792331cd3c4f4c7355b2d31da814d4c709632531c5fa4e4c73be32931c578cc4c717e32131c78ccf8c7170b2e31c2c44d8c722452631c2504e8c716e12a31c24642d8964638ee39118e2c4e786384139618e3cf276a8b431c7a7490c70d5d3831c7774a0c742fd3031de50c80c761433fd1c2e24bf47084537d1c328c9f4717bd3bd1d768caf4761a333d1c771c8f471da73dd1c7d64b7471e7935d1d3af49747295139d1c76a4a747334131d1c209c87471fa93ed1dc68c2f8d5da3847d9b68e190e4da38fac9d68e3cf255a3a75e9968e52a245a38ed49e68e668259a38f7d9a68e3f5249a3857d9c68e6db651a391b78f422c347080120d1c3004fd470b832f51c5ffcdd4767232751c58dced4717752b51c78dccd471dfd2351c34e4f5470c312d51c2524d54715e12551c7f84e5470c112951c5904c54709d72151c7904f9470b592e51c7b5cd9477f232651c7d14e94708c52a51ca844c94709632251c798cf1471f332c51c2eccd147160b2451c5c04e1470a032851c3594c1471f3d2051cb3c410297f23975b97c8e7a526f23950893c8e12c62330bb91c7d24ae47097932a159c8e3eb247238f3c9ec8e5d6e5b2386009ac8e2eea4b238efe9cc8e1862532384a498c8e2bc243238ff09f48e18225d23bf809b48e2c824d238f209d48e2cee5523853b9948ee3421eb6a291c2d34f2470c2d2c91c24b43d39692385ed9248e2fb671238fc59448e2c9661238f159048e1ab67e238f1d9788e693e6e238b269388e152a1ddcbb11d188cac471fa13311c33ec9f85462386009e88e169a5a23a7e19a88e3f024a238b309c88e12f652239ba09888e2d3642238f4d9f08e13365c23867d9b08e3f164c2386259d08e3c9654238fac9908e3cf24423851d9e08e11b658238b3d9a08e3bba482386ae9c08eaf8650238b7d9808e195a40239b559ff0e16da5fc38fc29bf0ec13209faa7e1d8f0cef87230b2be1c3574cf871ec323e1c56ecf7871dbb2de1c7e2cd7870c4b25e1c2f6ce7871e9b29e1ca32c3d3963c3ace190f0e85fa7dc38eee9770e1aba6dc3a4619370e3f1675c38f159570e2d3665c39a4f9170e519679c3be618e232b3875ac334e1c357493871ddd38e1c28eca387093b30e1de50c83871f8b3f61c792cbd87160d3761c78ac9d87169b3b61c2d6cad8767433361c7e548d8756293d61c26d45f215ac3a4619ab0ed9864ac38fc59cb0e458252c38b4d98b0e1ab642c394659f30e2c965cc38bed87a72d9870c712661d230ce9871f8b2a61c78acc987161b2261c5a6cf1870a092c61c2114d1872ca117c85230e169a70c385ed9430e147660c38f4e9030e125a7f43946597d0e13366f439e3093d0e3c967743842295d0e2cf636aab3a1c31c48e871e2b3da1c586cb687169b35a1c2824968728cb3c945cd0e1802534385a698d0e2d4a43438f529f50e105a5d438f169b50e3d3a4d4385ed9d50e3f16554398e0835baca87080122a1dd90c10e17943851d9650e127669438fc59250e3c9671438f159450e16b64e42b0a1c31c48287160d3f21c2a54bc870a093721dc3243bb94e439a4f85932ec8778fd2b21d8af4cc8717312321c7cc4f48708512d21c7e44d48717012521c5884e4870cd12921c2bc4c4870b132121d4704f8870c632e21c7754d8870b33040a5310e2e7a1742ba21d5b44a88742fd3221d010c888715bb3c21c7eecb0871f8b3421c352c90871e5b3821c5caca087349f3021cc2b4146d4043ae7e9fe0ec5065f83933f9be0e3c4a4f838ae29de0e184a5783846c99e0e711a478385f39ee0e2c965b8386159ae0eeb064b838f619ce0e13ba5383851b98e0e615a438386469f60e3cb65d838fc59b60e2d364d8390508be42eb070c012ac1c2d34cb071e1122c1c2534f3071e5b2cc1c7e2cd3071ecb24c1c5a6ce3070a3728c1c7b0cc3070c8d20c1c2774fd072f912f41c3574dd070cad2741c57b4ed0716552b41dea0ccd070a112341cbe8440c17a83863896a0e10926a838ff08954295070b4d3941c2774a50720d7195058a0ed606428386ae9f20e2dba5c838f619b20e3d924c839c469d20e2c96548386159920e146e448386009e20e169a588386469a20e615a48838f2d9c20e3f1650838f659820e2d364083843d9fc0e17ce5f0392209bc0e195a4f039b559dc0e3dda570384e299c0e108a47038b2a9ec0e46c25b03869088182d6070be72581c3004e6070b4d2981c9104c6071ddd2181c7894fa0715c52e81c7f14da070c252681ce234ea07164b2a81c292cca070bcb2281c30acf2070b6b2c81c23acd2070a1b2481c22ece20743fd2881c2534c207) (ReplayFast.packedGroup 6 0x57f3846599fce3f9647f386159efce2dd65bf3848d9afce2e764bf38b5d9cfce3c5653f38b4d98fce2b7643f385309f7ce3d865df386469b7ce19f24df393c89d7ce3f6255f3b8f9997ce2dca45f38b2a9e7ce109259f386989a7ce11fa49f385c2826e2e3e70c7128f9c7df4c3e70a3120f9c7a0cfde70a092f79c2d4417796ef3863593bce14d676f38fc595bce189666f38f2d91bce12567af39a4f8c2b2b5e70cfb3579df3cc95e70bdd3979d0bf4a5e70af53179c331c85e709e72b495f3ce2d6e5cf385f39b3ce72d64cf3846d9d3ce19b654f3ab68993ce189644f38b259e3ce3e0658f3863d9a3ce177648f38f619c3ce191a50f39770983ce108a0ca2a079c7fb4fee70bdd2fb9d5dccdee7569327b9c5984eee74773066355dce12f6677384f391dce15ea42fcbdb9c2ff4b6e7669335b9c243496e70a8d39b9c5c34a6e70c8d31b9de64c86e744b33eb9d95ccbae71fed36b9c34749ae751133ab9c771caae708fb14c2595ce1002457386a69e5cedb66597385d09a5ce3b4249738fd09c5ce3b8e5173847d985ce3c6e4173ab499f9ce2e025e73bc599b9ce10c64e738f319d9ce16c656738f6b999ce3d3a467386319e9ce12c65a738bb19a9ce16da4a738bb99c9ce181652738b85989ce16e6427391229f1ce3b9a5c739b679b1ce2bae4c738fbc9d1cec7665473bc39991ce14064473865e858daf0e70c712c39c2e0cd0e717fd2439c21f4e0e717432839c5974c0e71ec32039c56ecff671fbb2fd9c7e2cdf670d4b27d9c5dacef670d3b2bd9c5caccf671dbd23d9c58dcf7670a092dd9c5694d7670b0525d9c2d44e76717ad29d9c28a4127163b385c190ece12067db38681976ce10fa4c42b6d9c20049b6708713ad9d2cccab6754b332d9c78048b6709713cd9c23ecb367168734d9c7d6493671e7938d9d86cca36758b3057d586ce14fa41b384b29face85665eb396ec9bace3e924eb385629dace120656b3860599ace3c1646b386319eace1ac65ab386099aace2b664ab38b299cace3d6a52b394a898ace18d217d0a159c778cf96717e32e59c318cd96709632659c342ce967160b176d552cead2664b3a291978ca8967211105ed5e2ce1aba230aac59c2004d16708712459c2e0ce16742532859c844cc1676b932059c21f4fe6709632f99cd56cde6708d32799c5c2cee6717e92b99c5d0cce6775052399c2414f6671dc32d99c7984d6670d610f8c52cce10027333843894cce152263338f4890cce3b8e7d338bd3974ce3eb26d338f3c934ce8a667533853e954ce2f8e6533b0999ae4a8a670ab53c99c56ccb2671db33499c318c926716633899c302ca2670b0b176d584ce84a64133843e9f8ced4a61da6af19c3004dc670c712719c2d34ec671ec32b19c56eccc671dbb2319c2eecf46717bb2d19c7eecd4671f8b2519c312ce467164b2919c792cc4670d4b2119c20acf8671f2b2e19c5dacd8670a3b2619c34ece8670a6b2a19c7a6cc8670a4b2219c336cf067086b2c19c5cacd0671ddd2419c2824e067349f2819c2974c0670d5d2019c5824ffa7160d2fe9c3064dfa70cad27e9c2db4efa709ed2be9c82dccfa74dd323e9c2ee4f7a71e792de9c21e4d7a70a7925e9c775ce7a715d729e9c2d44c7a70b0521e9c3624fba71e952ee9c7b84dba73dfb0b205374eb8a675d38f1b9574e3dae65d3b1a99174e5d6e79d3a1699674e10e269d38b1b9274ef1fa71d39ad89474e7a1261d38b5e9074ed4a67ed3857897b4e12c66ed38aeb93b4e2d4676d38f4295b4e2fc666d38b4991b4e11a67ad38f1996b4e2fe66ad38b8592b4e1b1672d3858294b4e56fa62d39ee185b1285a708713e69c3534b9a70b833669c2ffc99a751c13a69c780ca9a70af13269c302c89a70a0b3c69c582cb1a746533469c318c91a716633869c258ca1a716733069c77cc81a70d0b3fa9c7a2cbea71f7337a9c78cc9ea776533ba9c58dcaea71dcd33a9c89148ea717833da9c2c8cb6a715a535a9c5b1496a708dd39a9c5eb4a6a7091939c958d4e1002435384389f54e1a9a5d53843e9b54e2c6e4d53bc7e9d54ed4a65553a8e09954e77c6455385789e54e8ca65953bb299a54e12c649538f999c54e12e6515384799854e3b9a41538ad29f94e102a5e538bd69b94e1aca4e538f9485c02eca70b832b29c78cccca7170b1c445194e3e0a7a5385429694e14b209d6b529c353494a70b833929c7cf4a4a70cbd3129caa942e8542539b6d9f14e46de2112ae29c76f4d8a740532629cdb6ce8a721132a29dae4cc8a709632229dd414f0a7170b2c29c5fa4d0a722452429d3af4e0a7355b2829c240cc0a7087d046f5014e14ee7f93a75e97e4ef1fa6f938bf493e4e52a27793afbe95e4e1452679384db91e4e3ef27b9385a896e4e160a0938b5c9cdb6c9727209b10895ce4e10e2539385c198e4ea38243939df19f64e15e25d938bf09b64e16224d938ef19d64ee7c2559386319964e10fa4593868585d0af3270c012cc9c31c4d327166124c9c2d84e327176128c9c25ecc327569320c9cdac4fd270b4d2f49c786cdd271e9b2749dec04ed271eed062a55a4e7e7e4c90b349c31c48d276e133d49c2f74b5270a3b3549c58ec9527093b3949c7e2ca5270c4b3149c792c85271e2b3e49c32acb9271dab3649c5eac99270c6b3a49c35aca9270ceb3249c586c8927169b3c49c7d6cb1271f3b3449c56ec9127087b3849c5b6ca1270b5b3049cdd04812722c13f89d0bf4be2779433789cd27c9e270a093b89c7b0cae2708453389c208c8e270ca33d89c5ef4b6272ca13589c2a5496270c953989c2d34a62741133189d444c86271f593e89c79e4ba270d1d3689dc44c9a274c913a89c7b1caa271da73289d3af48a2729513c89c76a4b2273b213489d918c92272a6927c05c44e16f65da2a889c771cc22708fb32645044e3f427e13add49784e3b8e3f3eb709c2d349c271fed3b09dd88cac2717153309da48c8c2745233d09dd04cb4271f8b3509c796c94270a3b3909c7774a4270d5d3109c2a5484271e9d3e09c5934b827)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58eab4f5c2a34e1d549ebbcb59c7ae3bba51ebbca1987ae191a456aa0f5c2e24fdd766eb2f75d3bacddd742eb048753baefcd676eb854295bae2fc239e6b375c31c48dd7160d3d75c5e34b5d761433575c282495d73c613975c7e54a5d7336f3175c58549f8542eb85a69f3aeead65ceb867a9b3aee1d64cebbca19d3ae78c254eb9b76993aed49644eb84f69e3ae519658eba5059a3ae183248eb98108fd02e1d70c8d2875c7e34c1d725e12075c3004fed70c712fb5c2d34ded70a0927b5c7b0ceed715bb2bb5c76ecced70bbb23b5c5eecf6d71f8b2db5c312cd6d7164b25b5c792ce6d71f2b29b5c28ecc6d70a6b21b5c292cfad7086b2eb5cdbb4dad70c1926b5c27b4b615756bb4b5955ae191a656b867a915ae4616796b86ae965ae5a16269eb4b5c2d3492d7794338b5cbb84a2d732a10eee585ae3e26416b9b63939aafcd708012f35c798cdcd70a532d30539ae10e2766b8f89959ae11a623c2b335c21c48cd778fd3d35cc8c4b4d7526b3535c258c94d71f133935cdb1c98d5526b86a6989ae12e6426bb4e09f1ae3b9a5c6b853e9b1ae12ca29f0a635c7c4ce8d716932a35c234cc8d71e332235c5c2c584d786b8400961ae10e2686b86a6921ae2b92706b8ee4941ae1792606b86bd901ae2d8e7fab8b0b97eae3b2e6fab8bf393eae3bd277ab842995eae18a667ab863191eae2cc67bab858996eae3ea66bab857892eae15c273ab8f0283462a757087d352958eae3f7e43ab866f9f6ae3cf25508aed5c21c4db570b8326d5c2ffceb571fff2ad5d1264cb57609522d5cef8cf3570af12cd5c214cd3570c5324d5c294ce3571e0528d5c318cc357166320d5c258cfd5708632f55c342cdd570a932755c7d4ced5709f32b55c78cccd5738c52355d4754f55716c52d55c570c3cb96aab84db92aae14ee72abb33e94aaef1fa62ab8bf490aaebefa0be8be55c89a411315cab840a9b2ae2c421700a655c31c4e9571e11317e552ae180264ab8638912aef6e678aba079962aeb5e668ab8fac922ae3f4270abb595942ae3f0260ab8b30902ae16c27f2b8bb097cae12f66f2b856393caead26772b9cb595cae11b6672b862591cae3d367b2bbf4996cae2e1a3740b595d2bcc96576c0b3995c5b5ca6570cc73195c279c86576a4b3e95ddd2cba570bb93695c7d149a5708c53a95c2914aa5709453295c31e48a5717b93c95c313cb25715cf3495c7b2492576ecb3895d3f0ca2574a0b3095d682c825769233f15c7e2cbc571e2b3715c32ac9c5715bb3b15c21ecac571ec33315c208c8c572a693d15c2e14b4571e9d3515cbe44945736ab3915c2ab4a45715fd3115c24ec845779433e15c2cfcb8571e4b3615c7fd4985761433a15c2d6ca85717df3215c2e2488570c313c15c2bdcb0570c193415c252490572b833815c5784a057088f3015ca84480575f753fe5c258cbf97096537e5c7ea49f971e633be5c5b8caf970a5333e5c7ccc8f9708153de5c77a4b7977dcb35e5c2c4c9797171339e5c318ca797166331e5c778c87970ad334365f72e10e25dcb85c19b72e15e24dcb917e9d72e162255cb8ef19972e17c645cb86319e72e2cc659cb86699a72e1a1649cb85499c72e151651cb85cc9872e2e8641cb8f849fb2e2c325ecb8eea87f0add970a8d2765c3234ed9778b33e6555b2e162666cb8f8991b2e18c67acb84b196b2e3bc66acb842992b2e2ea672cb8f7994b2e3cc662cbb6ea90b2ea16a69b4be65c31c4b9971ec33665c56ec99971fbb3a65c9654a9971f8b3265c352c8997178d3c65c7cacb19709ab3465c5dac91970d3b3865c5caca1971dbd3065c282481970b513fa5c2c14be970d8937a5c24e49e971ee10ad45dd2e169a574bb62599d2e85fa474b8eee9ed2e1aba5b4b857b9ad2e5a164b4b85b69cd2e3dda534b8b7698d2e13da434bba929f52e77c65d4baca59b52e151a4d4b86469d52e3d86554b8fdd9952e4b2a454b86a59e52e2e56349eaca5d3f0cd2974a0b24a5d842ce2971f8b28a5c5a6cc29715bb20a5cbe44fc9716552f25cfd04dc971ec32725c2e14ec9715e12b25c223ccc9715cf2325d8254f497430b2d25c2ea462a16a4b86359292e14d6724b8fc59492e1896624b8edd9092e3d867c4b86469712ec21663c2b625c7b24989717753a25c5f7ca897468b3225d3f0c88974a0b3c25d842cb09769233425c7e2c90971e2b3825c32aca0971f3b3025c56ec8097087b3fc5c7b0cbf17082337c5c2bdc9f170c193bc5dce2caf17093b33c5dd62c8f171e4b3dc5cef8cb7170b5b35c5d126497172b8304475ce2e3bba538b9b5598e2e1aba438b8fc29f62e3d3a5d8b84479b62e16da4d8ba96c98252eb170b4d2ac5c24eccb17794322c5c792cf31761432cc5c2d6cd3170b8924c5c2114e3172b8328c5cbe44c317088f20c5c5bb4fd171dfd2f45d8254dd170c312745c294ced1709492b45c258ccd1715e1150851a2e169a7a8b854696a2e191a6a8b8bc692a2e8966728bbc5994a2e15ee628b8f4e90a2e16da7c8b84f69722eea4a6c8b963b9322e3d86748b86009522e10e2648b86389122e2b76788b85dd9622e2f76688b8fdd9222e3f16708b8b259422e3c96608b86a59022e3e567f0b852597c2e10d66f0b8b9593c2e1832770b850495c2e2c12670b857891c2e86167b0b844796c2e2cb26b0b852c92c2e1022730b8f6294c2e2c82630b8f708ad6a861708013e85d8254ba1717e13685c214c9a170a533a85c318caa1709633285c218c8a170cd33c85c77ccb21717e33485c78cc92174f793885d60541621510bb96a8c29ac2170a3b2085d682cfc171dc52f05cd27cdc17092b2705c5cacec170c4b2b05c352ccc170c7b2305c7eecf41736ab0f615682e3cb66a0b851d9b88a941717ab3905c21aca4171f8b3105c792c84171e5b3e05c28ecb8170b2b2f115b02e18024c0b85a69d02e163a540b844e9902e99e6440b9cb59e02e3f92580b86149a02e1502480b86c09c02e15ea500b86389802e3c22400b8f649ffce615a5ff39c469bfce3cb64ff38b259dfce3f16) (ReplayFast.packedGroup 6 0x165d2e7dc5694d9f768fb267dc5c04e9f70ce12a7dc7ca4c9f70899227dc5eb4f1f708d32c7dc258c11e568fb8400923ee140270fb85f0943ee1aca60fbb41a903ee10b27f7b840a97dee46626f7b8b9993dee12c6777b8b3195dee2fc6677b8fb991dee16227b7b850c85eb2b6f70d4d35bdc778c96f71fe339bdc5d4ca6f70b3331bdc5acc86f70c8b3ebdd69ecbaf7467b36bdc2f849af70d653abdc2c44aaf7081532bdc7d848af70ae13cbdc2694b2f715a534bdc254492f7179538bdc7734a2f71ff530bdc79cc82f709733f3dc7f54bcf71663373dc258c9cf71e353b3dc2cd4acf71e93333dc7e245421467b84009e9ee98f61700ad3dc2004d4f70b83253dc3384e4f71da5293dc2054c4f70935213dc20d4f8f70bd52e3dc2d04d8f717c3044c531ee1a9a747b8531951ee16c6647b8b31911ee2ec6787b8bc9961ee16e6687b85b4921eeb9761dccb83dc3534a0f70b83303dd6ea480f76ba93fddcc77cbf7722f737ddd74ec9f770af53bddc5dd4af771fa133ddc24dc8f770cb73dddc771cb777163735ddc78dc977716b739ddc275ca7771ed731ddc768487770ba13eddca614bb77591d36ddc218c9b770a633addc798cab770b6332ddde3f48b770c633cddc598cb377096334ddc5d8c937708c538ddc2914a377094530ddc21e483770a793f5dc564cbd771753375dc7bcc9d770c0b3b5dc322cad771793335dc262c8d771f133d5dc5c2cb5770b73355ddd2ec95770a7d395dce8fca577087d315dc773485770b693e5dc5d0cb977165d365dd02d49977080d0fe15d2ee10e254bb86a6992ee170644bb85ff9e2ee3ffe58bb85019a2ee197a48bb8f9e9c2ee3b9a50bb8654982ee3cba40bb8ba19fcee2eba7caaaf9dc2e0cde770823279dc3234ee7717432b9dc328cce771f3d239dc5ef414057b3bb69d96ceeb7526b3bb5d492cee63be733bae9d94cee19ea633bae1d90cee3f427d3b849b91f6aba771fa10ef35b4ee10024d3b86a69d4eef876553b8ee4994ee2c2e453b8ecb9e4ee14ae593b8bab9a4ee3bce493b8fac9c4ee15ea513b85c1984ee15ae413b8f3c9f8ee1a3a5e3b94a89b8ee10a64e3b8b299d8ee18c6563b86b1998ee1a16463b8f059e8ee448a5a3b86819a8ee12064a3bb11d9c8ee10fa523ba11d85d0ac477177504cb508ee3e7a1696be1dc82dc88755c3b84009b0ee10e24c3b85809d0ee2ee2543b8fb8990ee19ce54aaa21dd0f6cf07717372c1dc2004d0770871241ddff6ce07757db281dc2c04c0771771201dc7dc4eab57fdb840097f6e10e26fdb868093f6e11e277db867898d6aafb7093733edc2f5cd7b547dbab499ef6ef9e65bdb8feb98f6ad7b71fd725edc33d4e7b7569329eddf3ccc7b70cb73db950f6e10027ddb86a69776ef6b66ddb8f929376e114a75db8b039576e3e4e65db8ee79176e19de79db8ef79676e143e69db8b009276e120271db84669476e159a61dbbfcd9076e1a3e7edb8f3c97b6e19ea6edbab4993b6e3fda76db840a95b6e166666db8b9991b6e3e667adb845996b6e19666adb863192b6e2cc672db84b194b6e1ac662db8bb190b6e16267cdb85c99736e19a66cdb86859336e3b2674db8bf19536e3c6664db8f059136e3ca678db9df19636e448a68db94a89236e2fd270db84819436e1a0660dbafad9036e15527f5b8b5e82dbabeb7675b37adc5da49eb739453badc2a14aeb71599150859d6e18fa475b859c9d94af6b708712daddf56cd6b7655b25adc23c4e6b70cf129adc311cc6b70b4721adc7b94a9557d5b84389756e2ee26d5b8fb89356e12ce755b86739556e19ea54aab2addc56c8ab71fed3cadc2bd4b2b70cf534add5a4c92b70d1d067f5c56ec236515bbfcd9856edf36415ba92d9f96edcb65e5b92208b10adcb71f5b272dc236cecb70cdb2b2dc7e2cccb70c4b232dc592cf4b71e5b2d2dc29acd4b70d2b252dc7eace4b70bbb13c15496ead26625bb5259096e3d927c5baa2d9716e2f1a6c5bb30d9316e9f86745b8fc59682aa8b70b4d322dd27ac88b709ed3c2dcec84b0b7485b342dc3234c1d5485ba7e19c16eb416505ba5059816e3f16405b8add8fd02ff3708f52fcddb3ccad256f9bb88d93e6e19ea779bb84d95e6e1002679b843891e6e1a9a7b9b85c196e6e17fe6b9bb74d92e6e2df2739b8f7c94e6e2bf2639b85d790e6e1ae27d9b85219766e3b6e6d9b84fb9366ec12a759ba04d9566efcd6659b84299166e2e9a799b84949666e12c6699b86319266e11a6719b8bf99466e10c6619b868c9066e3eba7e9b867097a6e746e6834b74dc20049d370d4d3b4dc2e0cad3754ab334dc20f48d370c3d3d4dc7d34b5370ccd354dc57fc9537170f394dc23dca5371e03314dcbadc85377e6b3e4dc302cb9370963364dc318c993717e33a4dc7c4ca93708d3324dc5b4c89371e333c4dc57ccb13717f3344dc218c9137745522fc5c26e83c2509b8f3c9826e2bfe6b2aa04dc21c4fe370b832f8dc2ffcde371fff278dd52acee3716f92b8dc7be4ce3715f9238dc59c4f63708432d8dc76dcd63709f7258ddf9ace6376095298dc258cc6370853218dc234cfa3716d32e8dc57ccda370c63268dc7974ea3708632a8dc59ccca371f19228dc2c64f2370ce12c8dcc91cd2372c01248dc2f841731711b85c19446e168663aab08dc353482370b833f0dc2e74bc37179d370dc7e749c3709433b0dc350cac37441b350d5986e2f1a461bb3759e86e18225a1b8bc29286ad437781b05bb5286e1802721b85a69486e1956621b8ed59086e18d67c1b8b4d9706e5f226c1b84a49306e7642741b8b2a9506e3d42641b8ef690c9288371e79128b5e06e1002581b928b9a06e17fa481ba0f59c06e19ea501bbef59806e12c6401b8f319ffae14a65febbf359bfae2fd24feb85f49dfae121e57eb8f1499fae3b5247ebaef59efae2e025beb8bc69afae109a4bebb3759cfae10d253eb8bc298fae199e43eb86188af42fbd7616b0438577ae169a6deba4f5937aed3d675ebbca1957ae6dda65ebb525917ae13da79eba7e1967ae7642)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcd37b3c56949ecf50b53bb3c24a4aecf081533b3c5ea48ecf17013db3c3384b6cf08c135b3c294496cf0af139b3c5f84a6cf0b1131b3c778c86cf0be33eb3c318cbacf166336b3c342c9acf1e8b3ab3c7d4caacf087332b3c22648acf0d193cb3c7ab4b2cf165d34b3c5a6492cf174338b3c2834a2cf0d0d30b3c2f5482cf093505915f99e10025e6784389b99e2fc64e6784699d99e2be65667b6ea9999ed36a4667a85a9e99e10a65a678f299a99e18c64a678bb19c99e19c6526786599899e45fa4267a1bc9f19e16225c6786b29b19e2fc24c678b809d19e15e2546785289ae62c8cf0af50bef5119e834e7867bcd39619e1a3a6867b4d39219ec34e7067850e9419e123a60679fa39019e2ce67fa78f3997e9e12e66fa785b993e9e18c677a78b3195e9e12c667a78bb191e9e3bc67ba78ba996e9e2c666ba78f7992e9e15c673a7856994e9e17e663a78f8990e9e16c67da79df19769e101e6da7987e9369eba8a75a785229569e128a65a78bdc9169e3dd269b4bcd3c2bd4b34f0d1d068f5a69e1a3a49a7b0d39c69ebd4e51a7857a8223ac34f17751e3b5069e1a3a7ea7857a82bdabd4f3f473753c28749d4f091d3b53c59ccad4f1e733353c25cc8d4f0b733d53c318cb54f16633553c258c954f17633953c778ca54f0c933153c5d4c854f16333e53c7bccb94f0ae33653c2b4c994f0bf33a53c7c4ca94f0b633253cef8c894f30fd3c53c828cba8958a78feb9a29e13ae48a78f6b9c29e15ea50a78bba9829e2d6e40a78b1b9fc9e3c6e5f27aae39bc9ece4e4f279c2b9dc9e788a572785a48a2c2ce4f71272393c2db4f64f0a7d2d93dcc9cd64f1f452593c2514a64d732791a49131aa64f0b4d3193c2e0c864f08c53e93c29e4ba4f77473693dcc1c9a4f7f873a93c3574aa4f0a033293c32b48a4f1f3d3c93c336cb24f17433493c592c924f082315fc5c49e878e5127a0939849e3e8a7e26a093c8d24bd8d7e2784629789e128a6e27843c9389e14f27627bba39589e3bae66278aeb9189ee60e7a27852e9689ea44e6a2785019289e197a72278f9e9161aa44f0d4d3113c2e0c844f087d3e13c5ff4b84f60073613c5d0c984f46fb3a13c318ca84f1de33213c5d4c884f0b333c13c5accb04f0c8b3413d69ec904f467b3813c7f0ca04f0be13013c3594804f08153fe3c5694bf8f0ad537e3c77349f8f1e733be3c25ccaf8f166333e3c258c8f8f1db33de3c7c4cb78f2a1135e3c2e24978f0bd139e3c32d4a78f090d31e3cc7a4503143c786229f71e148a5dc78b229b71e3c8a4dc78b429d71e469241c6aae3c7fb4cb8f16dd22e3ddd1cf38f23492ce3d131cd38f5ec724e3c3114e38f164528e3c7914c38f168520e3d31acfd8f6a53356357b1e958e6ec7843e93b1e3cfa76c7b52995b1ea38266c7b00391b1e77c67ac7912296b1eeca66ac79f6d8340a958f08013963c21c4a58f2eb73163d0acc858f35b13e63cf424b98f09633663c264c998f4c6b3a63dd94ca98f1e053263d275415e144c784009e31e10e258c786a69a31e2e9a48c7853e9c31eccd650c7975b9831e856640c785389fd1e2fc25f4785429bd1e16224f4786709880aee8f08012ba3c21c4ce8f0b8323a3c7d14f68f08c52da3c2914d68f094525a3c21e4e68f0a7929a3d901cc68f730721a3c280cfa8f0cbd2ea3c7cf4da8f458726a3c2594ea8f7f872aa3c5d0cca8f175d22a3d811cf28f52472ca3c318cd28f086324a3c304ce28f0b1328a3c56ccc28f0cf320a3c7a2cfc8f17012f23c2bb4dc8f0b232723c3384ec8f23312b23c3434cc8f09632323c5f44f48f0af12d23c5a4cd48f16b52523c2944e48f16d50f845491e100262478ac99091e2ea67c4785999711e3de66c47840a9311e3b4a74478b809511e14c664478f319111e16c678478b319611e12c668478bb19211e131670478f899411e16e674bab023c2f84808f09693ac35fe1e1a165f8785859be1e2e164f878f859de1e11165787863199e1e2cc6478784b19ee1e1ac65b878bb19ae1e3bc64b8786499ce1e2b2653878ba998e1e166643878f799f61e15c65d878f319b61e16a64d8784499481aeb0f0aed2ac3c3164cb0f29e70b795161e1a9a798785ff9661e3ffe69878ee69261ed4a671878b399461e3ce6618784b99061e16e67e87863197a1e2cc66e8784b193a1e2ec676878ef195a1e192666878ba991a1e16667a878f7996a1e15c66a878f4992a1e2f26728784c594a1e3e26628785b190a1e3cba7c87aa439721e17c26c8795089321e17a27487868687e22a90f08013243c21c4890f17013c43c2da4b10f0ce13443c7694910f3c833843c2c44a10f1f193043c2054810f0b413f83c5784be0f17e13783c26649e0f1e653b83c2bc4ae0f0b233383c7c248e0f090d3d83c7fd4b60f16553583c5934960f3a910b4d5cc1e10025307843898c1e1a9a430786059f41e14165d078b059b41e3c164d0786319d41e2cc6550784b19941e1ac6450784319e41e19c6590785899a41e12a649078b399c41e3ec6510785499841e3b2641078fa99f81e13e65e078bf19b81e11664e07a9039d81e3b9a56078ad29981e102a460786b29e81e2e025a0786709a81e3e524a0785889c81ebef208c0a903c2004c40f0d4d2103c5d34f80f09652e03c2054d80f1da52603c5c04e80f0ca92a03c25a44305640785c19101e14fa7807843e9601e2ffa6807b0039201e2e867007a8fd9401e556e46fab003c2004800f08713ffdc3534bff70bff37fdc342c9ff70b0b3bfdc5c2caff7088b33fdc318c8ff716633dfdc258cb7f7176335fdc2ccc97f716b339fdc2b4ca7f70bf331fdc798c87f709733efdc8cc4bbf7089336fdc7d749bf71dcd3afdc3164abf715a532fdc5f848bf70be13cfdc2054b3f70af134fdc5c0493f7093538fdc2944106951fb85c1987ee2e8641fba37d9fbee18c65efbadbd9bbee19364efb8fc59dbee2b7656fb843d99beebe761ec2a37dc2004f5f70d4d2d7dc2ffcd5f70863257dc334ce5f71673297dc77ccc5f71dcd217dc7d74f9f7) (ReplayFast.packedGroup 6 0x457784299e5de3ca6597784699a5de2da649778af99c5de18c651778bb1985de6082417784319f9de2ce65e7786599b9de19c24e778b809d9de17c25677971882e62ccef0d4d233bc2e0cf4ef60772d3bc5734d4ef083d253bc30f4e4ef1643293bc2d1cc4ef0ce7213bc7d34f8ef0ccd2e3bc32dcd8ef170f263bc23dce8ef78772a3bc7d14c8ef2c77223bc34745d6d78778400961de4b6e6877868e921de3cf27077bf35941def9361e02b03bc200480ef08713fdbdb6dcbf6f0b0137dbc7dc49f6f1dc73bdbc5f1caf6f082733dbc2bd48f6f17753ddbc279cb76f1da735dbc5e9c976f0d1d39dbc79e4a76f4ebd31dbc2fa4876f1fa93edbdae4cbb6f53ab21295b6decb6e4db786779d6de126e55b7857a9c46acb6f49b72d5b516deb36e79b7b1eb9aadab36f56d7329b5a6de88ce5b56a4dbc2004e36f0d0128dbc23ecc36f0afb20dbc7becfd6f0af52f5bc5dd4dd6f0cc7275bc321ced6f16872b5bc3474cd6f1e79235bd3af4f56f31132c5956ade166246d6b55bd1264956f29b7395bc5cc4a56f1f31315bd22dc856f3f473e5bc2874b96f1673365bc79cc996f09733a5bc2dcca96f2633325bc318c896f16633c5bc258cb16f1763345bc78a4fc4948b784009c2de1a9a50b78fff982defcd640b7b04a9fcde12c65f3784299bcde18a64f378f299dcde2fc65737846999cde2da647378f199ecde2be65b378bf99acde18c64b378b319ccde2ec65337843198cde1a66433786599f4deea6e5d378ba69b4dee8aa4d378fd2972aaea6f4f792a9bd0c2cdc6d6537bfeb858da8a6f08013c9bc21c4b26f1741349bc5e44926f0815389bc2bc4a26f1f35309bc224c826f09033f1bc5d8cbc6f088b11225b8de10024e3784389d8de10c656378589998deaf4a1700a31bc3534f46f16132d1bc344cd46f3007251bc318ce46f1763291bc7a8cc46f1673211bc342cf86f090b2e1bd8ecc3b996c3786a6930de2e9a743784b2950de14fa6437b01b910de102a78379c93960de1a2668379803920de2ec670378f51940de12160902b01bc2ccc806f62a904595ff5e10025fd784389bf5e2cf24fd7a24c9df5e536e57d78b9899f5e3e6247d78b689ef5e13a25bd7a55e9af5e15e24bd79fa39cf5e2f2253d7923998252c7af080121ebc3534fbaf7ed72eebd875cdbaf167926ebca6dcebaf44992aebd4364cbaf173122ebc7cc4f3af174d2cebc2874d3af085124ebd76ace3af6f2528ebc334448e561d78f1b9075e16ea16b6bf6bc25e4bdaf7723376bc9c949daf16733b6bd54444c6556d78b3c99b5e536e2c7aa36bc2004f5af0d4d2d6bd629cd5af4467256bd6d5ce5af1f25296bc2294c5af0901216bc2b34f9af17b72e6bc2054d9af0af5266bc2ccce9af1f332a6bc22ccc9af0cb3226bc347cf1af0c632c6bc258cd1af0d63246bc5d8ce1af1e79286bc2c4cc1af0b93206bc334cfeaf0d0b2fabc5f8cdeaf1e3327abc782ceeaf1e532babcef8cceaf224523abc240cf6af5f5b05f456d5e84ae6b578f3c92d5efaae7357840794d5e14ee6357944990d5e77c673c8beabc2004baaf6fe136abd3af49aaf78fd3aabc2fa4aaaf17e932abd455c8aaf60953cabc78a4b2af170134abc5dd492af0a6938abd62cc181d51578f5b9855e2eea41578fd49f95e2f525e5799239b95e2cee4e579a789d95eaa925657b9d89995e2ce6465784b19e95e18c65a578b859a95e16664a5786059c95e448a5257840a9895e126a0902a12bd869cf8af51a72e2bd919cd8af7ea7262bc2004e8af0d4d2a2bdb45cc8af174d222bc2594f0af1fa92c2bdf45cd0af5b17242bc2314e0af0a45282bc2514c0af17b9202bd665cff2f09632fcbc798cdf2f16e327cbc294cef2f1f332bcbc77a4cf2f081523cbc78a4f72f17012dcbc2f84d72f092125cbc2f44e72f6bcb29cbc21c4c72f0b8321cbc8bf4fb2f0af12ecbc2c44db2f1de326cbc318ceb2f0d0b2acbda0d4cb2f175d22cbc5d0cf32f080d3ee55665e10e2699785c19265e2fc671978f899465e2d26619784699065e2da67e97853997a5e2be66e978b8593a5eee2e76978bf095a5e17c26697857891a5e15c27a97a84b96a5e10c66a97853192a5e18c672978b3194a5e16666297850990a5e3b667c9785799725e102a6c978be89325ec92e74978ba19525e12fa5834b24bc2e0c892f17ff3c4bc5e0cb12f080d344bc2c34912f1f09384bc27541969509784009825e170640978b809fc5ea3aa5f17bf569bc5e14a24f178be187c22ee2f0b112b8bda1b4ce2f1de9238bc214cf62f0c63318b56c5e89326b17b04a92c5efcd67317aed594c5eccb20852b18bc218c862f0ce3117e5f45e16925d178fa2976aada2f7517268bc7d1458ed751784009545e10e26517b10b9145eea4a7917a1859645ec12a6917bf359245e15e27117aed59445e10a6611784b19045e15c27e178f029785e12526e1786319385e2fc6761784699585e2da666178f199185e2fe67a1795089685e1a326a1784319285e9ef27217854c9485ea8ce1700b10bc3534842f0b833e0bc2314b82f0a45360bc2514982f17b93a0bd5b2ca82f74e7320bc218c882f0a633c0bc798cb02f0b63340bc318c902f1663380bc258ca02f1763300bc214c802f17533ff3c2cccbfcf16b337f3c7ecc9fcf1e933bf3c202cafcf098b33f3c5c2c8fcf0b733df3c7734b7cf15a535f3d42d497cf092939f3c2054a7cf0a1531f3d3b9c87cf79e73ef3d6834bbcf165d36f3c5d0c9bcf62e73af3c58d4abcf0d3532f3c2c8c8bcf1d99333d5e79e1a9a59e785c19a79e3d7a49e78f569c79e2e8651e7844c9879e163241e784889fb9e2d325ee795089bb9e1a1a0b22a773c3534edcf0b832b73c35f4cdcf17352373c24d4f5cf1f352d73c5e0cd5cf62e72573c7ab4e5cf08992973c2444ccf562e7843890b9e2ffe7ce78fff9739e106a6ce785ea9339e12120a0cba73c2004a9cf08713273c353489cf0b833c73c5ffcb1cf1fff3473df99c91cf09633873c238ca1cf0a533073c7ccc81cf09b33fb3c25ccbecf))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff2a37c5ffcc8df59af2237c7d7cf0df0af72c37c223cd0df30ad2437c796ce0df1f8b2837c78acc0df64bd2037d243cff5f15cf2fd7c313cdf5f17b927d7c2214ef5f0ba92bd7c3014cf5f162923d7d1264f75f15e92dd7cef8cd75f085325d7c314ce75f0a5329d7c318cc75f166321d7c258cfb5f1fd32ed7c2f4cdb5f1e3326d7c2e2ceb5f0ab92ad7c2f64cb5f16c522d7c308cf35f09c304d1566be3cf269af868e926bee95e71af9856946be3cb661af8fc5906be3c567eafb25e97abe921e6eafab5793abe14ee76af8b3a9aaaaad5f28933357cea4c8d5f3be33d57c258cb55f17e33557c5b4c955f1e333957c5fcca55f7caf3157c5bdc855f627d0f7b5f2bec6ae5cafb03e9b2be2cea4caf863a8237ae95f1ff72a57c31dcc95f35132257ca24cf15f63572c57c258cd15f3be32457c31d4e15f17e32857c5b4cc15f1e332057c5fccfe5f607d042f57cbe169a6f2f85fe93cbe1306772f86c195cbe42ba672f8ade91cbe921e7b2f865696cbe2e566b2f8bbe8e782965f0c013997c2d34a65f1fc93197c30a4865f17973e97c235cba5f0d813697c24b49a5f0be73a97c305caa5f1fe73297c2a5c8a5f30ad3c97c796cb25f1f8b3497c5a6c925f15bb3897d98bca25f16d73097c260c825f0c713f17c7b0cbc5f3ee33717c32349c5f1f7d3b17c34c4ac5f084911c8598be3cf2462fb1ab9e8be2cea1e96ad17c5ed4d45f622f2517c5e5ce45f08d72917da6dc17cd622fae17908be196e7c2fb03b828dab85f55b73617de03c985f0b5f34db5d0be1802542f85a6990be2d4a442f8f529e0be3c0e582f86839a0be2dde482f8bf79c0be3c3e502f841b980beff9e402f8bda9a6daff9f0d6f2fe7ce70461596fcfabe793f3e3c0e77cf8bf799322af9f0d4d33e7c2d348f9f0b833de7d073cb79f0b9d35e7c5e74979f1f9d39e7c250ca79f0c4731e7c591c879f1e573ee7c5cdcbb9f1f5936e7d473c9b9f42fd3ae7cf6bcab9f36ed32e7c2f348b9f73a93ce7c2ddcb39f090f34e7c2ee4939f0cf938e7d256ccbed51cf8bda9873ef01e1e5ea0e7d9324fd9f16612f67c2decdd9f76cf2767c5ed4c21d76cf910587c1aad9f15a13367daea4f59d46cf8612884faf59f1fa12d67c2f1cd59f748f2567c7b24e59f0d372967c2ffcc59f08372167d063cf99f1fff2e67c30dcd99f17d72667c2ffce99f0ab72a67c7cdcc99f0cfb2267c2f9cf19f08b72c67d233cd19f17553c875233e2fae70cf85f39433e3ffe60cf861b9033e17fe7f4fbc2797d3e831e6f4f85ff93d3ee29e774f8b7f95d3e3dfe674f84a391d3e3d7e7b4f8bbf96d3eff1e6b4f8ed092d3e1742734fbea794d3e1496634f8b2590d3e7cf2388cbea7c2ffcba9f3e7936a7c2ffc9a9f388d3aa7c592caa9f0c2b32a7c5ec48a9f1fb13ca7d243cb29f15df34a7cb574929f298535475c53e2eaa514f855b9853e3e6e414f849b9f93e196e5e4f847d9b93e711a4e4fbfc79d93eb23a564f8b259993e10c6464f8f319e93e16c65a4f85259a93e18564a4f86319c93e12c6524f8bb19893e2f62424f8fd89f13e18165c4f8b859b13e16e64c4f8b1b9d13e921e544f8aeb9913e5aba444f853c9b672f09f0bff2c27c3094d09f16252427c2adce09f1f372827c23ecc09f08b72027c5d54567d7f8f85ff97e3e3c566f8f869593e3e2e56778f8fc595e3e2c96678f86a591e3e10567b8f8f2d96e3e14766b8f865d92e3e1496738f8fdd94e3ec31e638fb6c790e3e184a7d8f845b9763e2eaa336eb6c7c2ffc9b1f718f3ac7ce4d4ab1f08b732c7c5d548b1f1e4d3cc7c84d4b31f16b734c7c7b0c931f172304c15c63e156e518f865b9fa3ac31f0bff20c7c7e8c116d7e8f8bd897a3e3f626e8f8b1b93a3e11f6768f8ed095a3e1742668f94c291a3ed51e7a8f8baa96a3e426a4c8eb547c3004951f0bff3947c251ca51f3e413147da43c851f0a793e47c21e4b91f178f3647d443c2d9d4c8f8baa9810ae91f0bff2a47c7ffcc91f1fed2247c2adcf11f0c372c47c7cdcd11f08372447c34dce11f17d72847c33ecc11f0be72047c24dcfe1f0cb72f87c23ecde1f08b72787d6474ee1f1fa32b87c5d54ce1f1ec92387de43cf61f56d12d87ce234d61f396b2587c592ce61f16b72987c292cc61f0c2b2187d343cfa1f1e2b2e87c7e2cda1f1e5b30215343eaa1e750fb487858daaa1f0bb93287c21e48a1f64bd0eeb5e43e2f6a590fbc07828dad21f16753c7e5243e1802710fa4ae831c2a21f17511a3c5843ef01e1f06a087de03c3ebd7e0fb2078240abc1f1f5b3707c7e2c10554e0f85a69d83e10ba1ddcab07c910465bd660f8f188c09a8c1f0c713d07c34acb41f0d5b3507c2534941f1e4d3907c58347fad520f8f619883e3c56420f8f8689a42f81f0bff2e07c5e8cd81f1fa304ff5303e3e3a740f854e832b2a81f24412a1e5903e1a9a440fb1d989c02f01f7b3b2c07c3564d01f1e252407c5714e01f1fc52807c3094c01f08d927fb5003e17067ff7848197fde1a066ff7843e8c9829fef0d4d3bfbc2e0cafef707b33fbd67dc8fef1ecd3dfbc2734b7ef0b9d35fbc5e7497ef1f9d39fbc250ca7ef0d4331fbc311c87ef09673efbc5cdcbbef441b36fbc2ddc9bef090f3afbd97dcabef0d1d128b597defcd645f7a7759e7de12c67deaacfbc2004d3ef0d4d24fbd83dce3ef15c928fbc7724c3ef0d7b20fbc5b1cfdef16172f7bc765cddef1757277bc779cedef17e72b7bc205ccdef5af7237bc57a4f5ef44e5357b56bde3cf22276b57bc57a495ef0853397bc294ca5ef1653317bc318c85ef09633e7bc358cb9ef0b13367bc334c99ef0d0b3a7bc5f8ca9ef1e33327bc782c89ef0af53c7bc2b5cb1ef0d1d347bc891491ef786b387bc240ca1ef0a851ca2583de10e240f785c19fddeccee5f778b7c9bdde3df24f778afc9ddde3ff65777849399dde3b9e477785d79edde10865b7785eb9adde3b6e4b7784fb9cdde83c25377840098dde15ea43778bba9f5de18de5d778f179b5de1a5e4d77868e9d5de6a265577b04a995de12c6) (ReplayFast.packedGroup 6 0x4fbf8b7d9defe18ee57bf8fdb9e03acf7f1fa923dfc5ea4f77f32472ddfcd3c4d77f167325dfc258ce77f0c6329dfc5c2cc77f0c0b21dfc8914801d7dbf85a6976fed47e6dbf8f96936fe115a75bf8fee956fe3c7a65bf849e916fe1a7a79bf8661966fe2e8e69bf8463926fe3dce71bf8edf946fe3efe61bf8b16906fe156e7ebf8fac97afeb97e6ebf8bda93afe15ea76bf8bba95afe784666bf8eff91afe1a7e7abf85ef96afe3cf26abfa75e92afef1fa72bf94a894afe2fd262bf867b90afe10027cbf9c49962cab97f6e3f365fc33dc997f573f3a5fc2ff4a97f0a83325fcb844897f22cd3c5fc32ecb17f0abb345fc26ec917f1f8b385fc312ca17f0d4b305fc5e2c817f1e2b3f9fc7dacbe7f162b379fcf29c9e7f16393b9fd243c2f61573f843899cfe1a9a473f8eff9ecfe78465b3f8f3c9acfe51264b3f9d499ccfe77c6533f84b198cfe2ebe433f8f199f4fe2e165d3f91229b4fefc7e4d3f8f879d4fed3ba553fb1ab994fe2e9a453f863a9e4fe8616593f869f9a4fe15e2493f8b869c4fe3c0a513f949c984fe2d8a413f84428273afc7f08d92f1fd432417b96e3f85dc938fe19f2763f8fbc958fe16f2663f8eff918fe109e7a3f84e7968fedfbe0cf6b51fc31c4947f4d9f391fc77e4a47f0bf9311fc5fe4847f08073e1fc281cb87f1727361fc345c987f1f2f3a1fc7abca87f1faf321fc5f5c887f1f593c1fdde7cb07f5bdf341fc2ee4907f0cf9381fc7de4a07f0b79301fc29bc807f0c8f3fefc293cbfbf0bb737efca24c9fbf3a933befd89f4afbf0c0533efcef8c8fbf09633defc2214f3b95bdf84009af7e1a9a4bdf85db9cf7eb4be53df85fe98f7e44da43df846c9f77e2bee5ddfbc6f9b77e3e8a4ddf85229d77e128a55df8bdc9977e149e45dfa66f9e77e165e59dfbd2f9a77e125e49dfaf539c77ec42e51df85b69877e2e9a41df84b29fb7e3f525edfaccb9bb7e12c64edf8f319db7e2dc656df852999b7e3bd246df8f149eb7e2e025adf8be09ab7e17c24adf84909cb7e11a252df8bd898b7e105642df8fc59f37e3b565cdf86759b37e11d21eb8a66fc24c4e9bf16fd2a6fc5ec4c9bf15b9226fca53c105578dfa24c9637e77c668df84009237e2c5e70dfa1af9437e7e8e60df848e9037e143a7f5f8b3997d7e3ce66f5f84b993d7e16e6775f863195d7e2cc6675f84b191d7e2ec67b5f8ef196d7e2ea66b5f8b1992d7e3de6735f856994d7e17e6635f85b19226a86bf60953eafdf9acbabf085336afc258c9abf0c633aafc5a4caabf08d332afc5c2c8abf08633cafc7f4cb2bf092f34afda07c92bf38c538afc2cbca2bf170d30afc9e4482bf29393f2fcb844bcbf08d1372fc293c9cbf17bd3b2fc2ea41571565f8f269997e2e1a465f85979e97e3f6a092ead2fc21c4d4bf0d4d252fc29bce4bf54a9292fc79e4c4bf0d1d212fca24cf8bf08d92e2fcea4cd8bf162f262fcef8ce8bf15f72a2fc258cc8bf6357222fda774f0bf1e332c2fc5c2cd0bf0c75242fc5d34e0bf2245282fc2cbcc0bf430b202fc5c34ff3f0af12fcfca4e4df3f1e0527cfcac9c149d779f8bda95e7e15ea679f853791e7e125e7b9f868e96e7e3cf26b9fa75e92e7ef1fa739f94a894e7e2fd2639fafbe90e7e191e7d9f8fbc9767ea9526d9f846c96d5a9b3f0c013acfc31c4ab3f689f32cfc26448b3f15913ccfc79ecb33f0a6734cfc2d9c933f16e738cfc2f1ca33f1f5930cfd9a7c833f17b53f4fc33d4bd3f0af5374fd5a4c9d3f15e73b4fc2364ad3f0d1d2dab59a7e4cfe469f8ad89ea7e184a5a9f846c9aa7e10564a9f8b159ca7e4f22529f8fe398a7e184e429f8fc59f27e1a965c9f8add9b27e13764c9f85d39d27e3d86549f8b919927e1306449f8af39e27e3cf2589f8b3a98d5ad13f0d4d244fc2e0ce13f1ee5284fdbf3cc13f0d59204fc5714fe3f1fc52f8fc3094de3f08d9278fdd0bcee3f711f2b8fc2e74ce3f179d238fc7e74f63f09432d8fc311cd63f1647258fc795ce63f1737298fd473cc63f0b77218fc243cfa3f56d12e8fce234da3f164b268fc292cea3f0c2b2a8fc5aecca3f17b1228fc7ec4f23f5f2f2c8fc33fcd23f1e79248fc3474cbed711f86009447ee3de611f8fc09047e2cc27e1f85c39787e3e8e6e1f867d9387e2df6761f84fd9587ef3de661faff79187e158e7a1f85439687ea83e6a1f8bdc9287e18f2721f8bfd9487e3bf6621f90e39087e19767c1f8b5d9707e3f166c1f8b259307e2b76741f86ad88f1aa83f4499320fcef8c883f08873c0fda07cb03f7fef0f435a07e1a9a481f8fda9c07ebd4e501fba8b9807e2e9a401f8fd496c5affdf170d1a8857fbe10e26fef86a693fbe3cf277ef868e95fbed3ba67ef9a8991fbe51267bef844396fbec6ae6bef8ba692fbe12c673ef9df194fbe18ea63efa18590fbe3c667def8b85977be3d0e6def8578937be448a75ef8b86957be3c0a65ef949c917be627e16c4bcf7c5ed4b3df0af534f7d6d5c93df0d1d05635c7be10e251efa877987be19e241ef85bd9fbbe168e5eef847d9bbbe15f64eef8f7d9dbbecdde56ef8bda926dacddf56d12377ce234f5df164b2d77c292cd5df0c2b2577c5aece5df17b12977c7ec4c5df5f2f2177c321cf9df0cc72e77c59d4d9df1e792677c3474e9df4ebd2a77c2fa4c9df1fa92277c2ea4f1df58b32c77c2fecd1df09310b43523be2f6270efaf9787ec2a1df5a2f3077d5b4481df388d3fb7c592cbedf0a4b37b7c7f2c9edf0c2b3bb7c5bacaedf16bb33b7c5ec48edf1fb13db7c2344b6df0b9135b7d2cbc96df5f2f39b7dd10ca6df5d6f31b7c7efc86df711b3eb7c59d419bd5d6f84009b5be1a9a4d6fa6379d5be3e9a556f8666995be2bfe456f847b9e5be2e1e596f8f3c9a5be1a3a496fbf359c5be12c6516f8bf1985be3e26416f84699f9be2da65e6f8f199b9be2be64e6f8bf99d9be77c6566fba2a999be16be466fa7bc9e9be615a5a6f8b809a9be3cb64a6f84319c9be3f16526f8631989be3c56426f84299f1bec97a5c6f94a89b1be17521ecea637c2e0ce8df)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d418f2dbb5063c36ad418f4db350617768d418f26bd5063d86b5418f869ec03aa83fa414aa0c5c9dca830d1752a0c7f3d8a831f2f42a0c21bdf28317d75ca0c29bdb283396b4ca0c7d65d2830cf954a0c7d6d92830adb44a0c7e2de2830d4b58a0c20ada28315eb48a0c796dc283094b50a0c7ec5828317b140a0cb665fc831e4d5f20c2365bc830bb74f20c57dddc83092f5720ed9059c83162f4720f1905ec83170d05976d9061802d6418bdca590618f2e6418527a9906a21e0c8ee320da07d0c8344991df17e90618e2ba4185a6b690798829a418f1eba906127aaa418f73b29063bfe8a41867cbc9063d06b241865db49062d76924184ddb89063f16a2418b25b09061a9682418f15bf1061ab6bc418b15b71063c9a9c4184a6bb1062f62ac4186248da5398830c014620c31c5e883f8415a20c3105a8830a414a20c2645c88315915220c579d888315b14220d783c72d5f841a17eae106ada2d8419c46a61062c96e8418525aa1061856c841850da21062fb6f0418b9dac1062d76d041c020a41062d3ae041864ea81062e3ac0418b6ba6c03008347ff7fc0c30057f030c716fc0c2d353f03918177c0c5e5d5f030a8167c0c36051f030c2d7bc0c24b56f030be76bc0c5b5d2f031f5973c0c33e54f031fb163c0c5ec50f03dd817dc0c5715770316dd6dc0c2a5d370330ad75c0c796d5703095b65c0c7e2d17030c4b79c0c78ad6703169b69c0c5b2d27030a9b71c0d32ad4703fd8161c0c28250703160d19b07f60618e2bd818624958bbbb03f9814ec0c5835db031e9756c0fd604152dcd818504a36064b2a520efac0c31c56b0330ad6ac0dacad2b031e5b72c0c7ed54b031f8b62c0c565d0b031e2b14137e606129ab9818f2db66063f1699818f15ba6062b76a981854bb2607630289818acbbc607a3026b2ad8c0dc7cc3d85d1818fda87a5b2303396b70c0c7efd430316b760c0c7d65030386817f40c7d7d7d0330ad6f40c796d3d031f8b7740c78ad5d0317df6740d52ad1d031fb57b40c2cfd6d0396816b40c2715b10196818600b9a0618e2a6818fd8b1a06817a17b0c340c3095f50308d95d40c7ec5b50317b14d40c2e45d50308d126376aa0617faca81b1ffa2a063eb2f2818f3caca0686de8280e940c2d3525030d5d7140c32b545031ec36140c32359101828185a6bf2070602bc81f180b7207f1029c818463bb2063dceac818fe6b32062c5a8c818f72a5203e903088d5a40c28c41769d4818bb29c80b29031e9d7240c31d5490317db6240c34fd0903164b23077e207e102b8818b3a82e9bb103170d4c40f2205d1031e9d5440c35743bb9c88185a6a22062dda2f90f840c7b9561032d3f6840ce2352103164b7040c292d41030c2b6040c5f6d010345237f80c59d57e030c756f80c5dbd3e0308df7780edc055e031f796780c2de51e03098f7b80f6c04169db7018600b5c063f6297018bd8b9c061262a7018f18b1c06169e87018b20bec062ea2bb0184c7b6c06dfbe0a76cd80c3005d6030b4d5580d5b459603388d4580c32b5e603164b5980c2a95a60316a54980c2c6c1229e3018b3a824bb46031f796180c2de4807d83018638bf407a202bd018efcb74062ff29d018437bb4070a02ad018497b3406f1fa8d01a75ebd40617d2b5018bf4b540614529501afbeb9406191ea5018fbcb1407b2022d98c280c2365f2030bb75c80d8d5c2bedd90185a6a64063bd6e90185f5aa4061896c9018b25a24063ed6f1019471ac40610da0a38e880c300522030c717080e1805420309916080c564502031ee77f00c7bc57c0315f16f00c56c53c03082b7700c30ad5c031f8b6700c592d1c031e2b7b00c56ed6c030d5b6b00c79352c03251f0f617980617d2a6018bf4b1806f2fe16fac300c2d35f4031ee55d00ff005b40308c74d00c7f35d403162d5500c2f7d94031e9d4500de3f5e4034ebd5900c5f6da4030be94900c5fa5c4030cf75100c592d840342bf4100d183c1a7dfc018600af0068ffedc01f800a7007b002ec019c46ab0062c96cc018525a30061856f4018bedad0068a46d401fc00a5006f6e6e401b87fa90063ef2c4018bd8a1006cc1e1fb0fc00c3095700308d9400076006110e98018b86ba0063c9aa8018f2db20063f1688018b4d8dd03e00347ff5800dcffda0030c254800c2365c00380015000c5bed8003635704fd60006711a7fff8b2597ffe14966fff861593ffe2fb677ff8bd895ffe3f6267ffa291966ba8fff0c013dffc2d34b7ff16a535ffc7a9497ff0d073fe75cffef6e653ffbc3f831dac7ff0bc721ffc2adcfbff08372effc5f5cdbff0cfb3a21537fe2f6a75ff867a957fe15ea65ff8bba917febdfe79ff86ac967fe3eb269ff85e3927fe156e71ff841b947fe2fae61ff867d907fe17ce7effbd9d828dabdff7aff377fc59849dff1e7b3b7fc2decadff0807337fc781c8dff174730875ebfefefe5affaadb9abfecefe4aff85dc9cbfe184a52ff8fbc98bfef9fe42ff8fd7969faf9ff74ff2e7fc29bcd9ff092f267fd83fc191d74ffa73f953fed1fe64ffbc7f913fe88fe70febc7fc2e9cb1ff60ff05135a3fe17be48ffb07f8213ae1ff1f9f287fc7a3cc1ff78fd207fd3af4c5557f7f85e397dfe156e6f7f841b93dfe2fae777f867d95dfe17ce590eb3bfd56dc8eff5e7f3dbfc7ebcb6ff0a6f35bfc24bc96ff0b2f39bfc79e4a6ff78fd31bfd3af486ff0be93ebfc5fa4baff1da936bfd9efc9aff15f73abfc2364aaff2d9932bfcb3048aff31c70af55e5fe1002597f9d499a5fe3c52497f84b19c5fe2e02517f8b85985fe14d2417f91229f9fe6db6400eaf3fd69fcdcff7a7f273fc2c7cecff0ac72b3fc5b5cccff15e7233fc77fc821d7a7f8f3c909fab4ff1fdd353fc7d1c94ff16e7393fc235ca4ff1e1f313fde03c16bd427fbfdf9f1feb6ae5c7f846c9b1fed0fe4c7fbc3f9d1fe88fe547f869f991fee0fe0bdea23fdcd0cf6e5787f8fcf961fee0fe085eb43fc7e9c90ff0ba7383fde3f4a0ff4ebd303fca54480ff42bf0bf45fefe19ee5fbf8fe39befe3fce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3be364b0c31dd12c3085f78b0c7fdd62c3681f0fcf7458616be91618fafb85863cf274aed0b0ce5ad82c3fe6140b0c2d7dbcc1fe61fd30af986184ace60ef30f19853cc30bb97730c30955cc3a6616730cc2b51cc3dba17b30c796d6cc31f8b6b30c7b2d2cc3169b7330c56ed60c1a661e7d087d7b8cc3e2614330c7d7df4c330ad5d30c796db4c3095b4d30c7e2dd4c30c4b5530c7b2d94c31e2b4530c5a6de4c315bb5930c2a6da4c3b4614930c2365b741e2618f3ca8987df42c261ba57a0986615afc618f2daf18612b6dc618fc5a71861896ec618f65ab1863c56cc618b4da31862b76f461854dad18760c2d4618ae2a51863f8ae4618b6eb118348c31e114c3071186169a84618f08be18790c2b8618f76b61864182986197d0ba1862caaa861bd418284390c30c714430c2d35e0c37bfd16856c1863bbad06185a6a41863c22e06186aea8187a502c0618656a01863d86ffa18451afe863ddadfa18422a7e865f4230e0f7d0c23655f43dba167d0c20051f430c777bd0c7e7d6f43690f6bd0c59d52f434ebd73d0c2fa54f4317e963d0c78a50f4317017dd0c29a57743750535c976e86169a9ba1b779bae86615aaba18f2db2e863bba8ba18fc5bce86f2d6b3a18bd5b4e862b7693a184f68fd03c7430c0151d0c7845ad41c3a18600a0e863c22fda18bdaaf68619eadda1857aa76862eeaeda18f58ab6877342cda1ad3fa36878b42f5a18540ad6861b02d5a1a291a568614c2e5a18feda96861a960acae2d0d043d0b43780f7cd0c79e4a7fdb9a1d8d093523b3431fed4cd0f8685d34317b554d0c33d593430af544d0c7ac5e343695b58d0c5715a3431fc548d0c2364b45de1a18600a86863c22c1a1ab68a0686711afea1933fafa862c96dea18ae2a7a863f8aeea18612aba8611b2cea18465a3a862d76f6a18f72ada87cd42d6a18540a5a861b020a60f350eb2854d431f456350c79e50d4317b97d50c31e57543aaa16d50c57fd35431ecf7550c871c3f1daaa19db1b2a867e8e8aa18b39bca8612e6b2a18631b4a8612c692a190aeb8a863bc6a2a18f89b0a86438e82a18f7bbf2862b6ebca186a7b7286169e9ca19791bb286bd4e174ed650c353599430b4d4650c2e0de9430d1d5a50c2475a9430a1d4a50e5c85c9430c3d5250c58f5894315ff4250c5c3df14308f75c50c260db1430d834c50c8575d14321c75450c56f591431ecf4450c32b5e1430ba95850c2215a1430cfd4850c7ce5c143093f5050c7f4d814308334050c30cdfe430a335f90c318dbe4316634f90c258dde430d635790c214d9e430a634790c5c4dee431ee35b90c57a5ae433be3187e65c861a9ae72185a6a9c863b9ac72184b9a1c8612c6fb218f89aec8677c6db219feea6c8676c6eb2184c1aac861b06cb2190aea2c862b7af3218656acc862efad321867ea4c863d86e3218adda8c863f16c3218f2da0c86615afd218ffbaf48618eedd21842fa74878c821f9ef690c35355a430b836690c5b351a430b9d7a90c5e756a431f9d6a90c250d2a430c477290c591d4a430b676290c795d0a431eaf7c90c5fbd72431f7f6c90c5cdd32431f597490d473d524342fd6490d5b451243388d7890c592d62430a4b6890c2c6d224316bb7090d503d4243fa216090c7fb502430d1d7f10d5f3d7c430cff6f10c30953c4308d97710c260d5c43090f6710c5ef51c43215d7b10c27656c4321c76b10c333d2c4317b97310c2ea54c4308856310cc78d0c4329e70bcc7e887e442ba21867fb688619f29a219cb5ba8875842aa218bdcb288642ba8a2190e38333be4431e795910eb085a443cc214910c797dc44330ad5110c796d84431f8b4110c56edf8439c215e10c7775b8432541694067086121eec21b2fb82ddb584357cf6610c2ddd184308d97a10d97dc121db421bedfb50863fda9421d1e0b9086188ea4218b23b108616ce84218f2bbe0863d5eb8218bf7b60863efe98218b9bba0863eb2a821a8e7b208685fa8821ab68bc086711ab0219cb5b40862c969021867fb80861496a0218615b00863cf280218f2fbff06615abfc18f2db7f063f169fc18f15bbf062b76afc18f6fb3f062cea8fc1cbe0bdf06184ab7c184e2b5f07a5021ddccbe0c2005cf83968153e0c7ec58f8317b143e0d92f5f7830a3f5de0d243db7830ccf4de0c79f5d7831d8f55e0c5af597831e0345e0c302de7831e0b59e0c318da7830d6349e0c218dc7831653141b68f061002c3c186a6a0f061706fdc1a6ffaf7077582ddc18feea7706107aedc1861eab706147acdc18b21a3706168ef5c18fa3ad7062dced5c1846ba57063f5ee5c18f0fa97063f06c5c1865ba1706ada2f9c19c46ae7063eb2d9c19cb5a67062c96e9c18affaa7061496c9c18615a27063cf2f1c185afac706615ad1c18f2da47063f16e1c18f15a87063bbec1c18b3aa07063c06fec18605afb061416dec18f05a7b0618c6eec18b31abb061ac6cec18431a3b063d66f6c18439adb062ca6d6c1b173a5b0617d2e6c18ed2a9b062e02c6c18434a1b063d9efac185bc992f3758308716d60eed05358316617560c33c555831e7b6560c2ded158308077960c781d658317476960c23ed258356d17160ce23545831f596160c91050583396b7e60c592d79830cc76e60c292d39830c2b7660c22ed59831e796660e43051983094d7a60c796d69831f8b6a60c78ad29831f077260c321d498316756260d3af509830be97c60fa305718396816c60c5ec53183a8c10b437a306184a54aad460c7ec5918364bd4460d243de1830bfb5860c57eda1830c692f0c6430618e2e0c185a6a83062c1ac0c18643a03062ceaff41fda0afd063cb6df418fc5a7d063c56ef418addabd061412cf418f61a3d06108af7418b46add063e0ed741b709a5d065f22e7418612a9d062ddac741cb40a1d06c97a1dfcfda0cc2b43e0dbb418600b6d0618e29b41d540bad07aa82ab418fc0b2d0610828b418ff8bcd06118eb3418563b4d0672d693418b4eb8d06163aa3418fadb0d0611b68341866dbf5063f16bd418625b75062c96) (ReplayFast.packedGroup 6 0xbfd7328c79e54ca3d2516328dbf3d0ca308d97d28c2bed74a31efb6d28cd44d34a309637528c5f8d54a308d36528cb76514a30d457928c7c6564a30a5d04ee74947fcc21f06c928ed145c4a30d595128c7d6584a30bc74128c2addf8a308375e28c5f5db8a30cfb4e28c2f9dd8a3790f5628fc84598a3267f4628d5b45e8a3396b0b5b6d1461802d4518638a51463c22e451cfc8a91463fe2c45185c3a11463e8ef8518463ae1461102d8518f40a614619f6e851d828aa1463dcac8518530a21463e96f051ae0f8232b60a317b56828c2bd520a317757028c2b1d40a31e876028c2a1d00a30d1d7fc8c79e57f234ebd6fc8de3f5cc019f918600bbe46169aaf91dec8b3e46154e8f918fe7bde462ddeb7918f0fb5e46123e97918b40b9e461702a7918416b1e463c5a8791841bbee471722bb91e5c8b6e462f6a9b91857abae469a92ab91bb4f82c7b97231e1159c862e463c22f391f1c8ace46711ad3918b25a4e461196c5e0f1c8c784547230cf561c8c2bd507230a617ec8f96843d39bd918638b7647bc229d918efcbb64617f2ad918bfcb36462e4e8d91868bbd6463e5eb5918fd7b564610de95918bebb96473322a5918bdab164615ea8591bbcfbe64614deb9918ff6b66463cf2ed00ccc8e5245d3231fed54c8eb2459323d69144c8c2ff5e3230cf958c8ce5ada3231f5b48c8c7e2dc32315eb50c8c796d83232d9940c8c7935fd2308d95f48c2eddbd2315f74f48c24bddd23ce415748c7d159d2308c54748c2915ed2309455b48c5ee50621d69186a6a5a46169ae6918537a9a463cf2c691da48a1a4611b2fa91c280aea46176eda918afba6a4618eaea919449aaa46d3baca918597a2a462c5ef2919df1aca462e9ad2918556a4a46acbee2918b86a8a468616c2919685a0a463cb6fc91bf80af2463ddadc918fc5a72462bc2ec918b4d8595359230c016648c3185192308617a48c9f844881b4918497b52462ceaad00ca48f3c45c9231e795248e8c0589230bb74248d52a5f12328935c48cea4db12308d94c48e1405d1230d1d5448c58bd91233be34448c258de12315f75848c31d5a123565f4848c5f8dc12316d35048c78cd812317f34048c2cbdfe231e5b5f88c356dbe231f8b4f88c592dde23178b5788c30acc0f9cf118537a3c4619f2f71185dbadc4644dad711846ca5c462beee711dc88a9c463e8ac7118462a1c46148afb1184a2aec462f72db11863ca6c46149eeb118647aac46125ecb11fe88a2c47a622f3118597acc46bd4e8310e988c5bf5262309317188c260d462315b96188ca53c19758311c688858bbfa230b4d5e88c796dba230d5b4e88c7e2dda23164b5688c7d6d9a2316bb12c9634461002f51186a6ad4463c9ad511ab2fa54462e1ae5118597a9446c42ec5118ba6a14463f52f91184b29015b7223162f6c88c24bd3223c6417488fc44552230b2f6488c24ed1223170d1a137c446169ab111e320b4446165e911194f4b84462e1aa1118f26b04465c2281118f2dbf84619fa2584df08d437c1001de1185a6a7847a422ee1185e3ab846156ece1185f3a38476422f611ab68ad846711ad6118b25a58462d76e611f908a98462d6ec611867ca184672d6fa1186c1ae8461306da1196aea68462b7aea118656aa8462efaca118f61a2846ba1e15baf908c2ff4c7fdb2118bda9fdfba42308714908c2e0dc423cfe15108c7bd584230a674108c5e5df82315bf5e08c76fdb823ec114e08c5ed4ab6dec1185a6ab046ada2cc119c46a30462c96f4118b5dad0475fc2d411933fa5046184ae411846ca9046141ec411f7f0a10463f7ef81186c1ae0461306d811859ea60462f7ae81190aeaa04613b2c81190e3a20462b7af0118fa7ac046195ad011866fa404675c6e011867ea80467e8ec0118fefa00462ce6ffe18fdaaff8618c6dfe18ff1a7f862d663798f7f0c2ff486ddafe19cb598dbb9fc30c0147f0c31c5efc3c9e15bf0c3105afc309914bf0c5645cfc316e753f0c7b9d8fc30c8143f0c2605f7c385e15df0e3785b7c3ede14df0c579dd7c31e7955f0f8f8597c31db145f0c7de5e7c30b7959f0c289da7c31e2749f0dbf7c3f8de3e18f08a8f861056c3e18515a0f863f16fde18f25af7863eb6dde18665a778648820a60f6f0c33e55bc3396b66f0d783c3b618de18f08bd7864cfeb5e18612b57863b6295e18515b97863c96a5e18665b17863dca0a60c2f0c5ed5f3c30af55cf0c5dd5b3c315e74cf0c3475d3c31e7954f0da1fc3f8dc9e185a6a278749c2f1e18456ac7863fbad1e18f1ea4786127ae1e18fe6a87862c5ac1e1b75fa07862ebefee1ce70afb87b9c2dee18effa7b863cf2eee1c170abb8785c2cee1868ea3b87adc2f6e18fbcadb8616f2463eeb70c21c52dc30d4d7370df8fd4dc30cf76370c7c3d0dc328937d70cd44d75c369dd6d70c24a535c33be37570c258d55c3174d6570c234d15c31e337970c5c2d65c3430b6970c891525c37f017170c2bc545c30ae131ae70b863dca1e9cc170c31c5f9c30bdb5e70f33842fb5dce1867c87a0b39c30c717670c32ed59c316bb6670c7e2d19c3164b7a70c78ad69c30d5b6a70c793529c3094d7270c2a346d29a4e1ecd0b1387874284e1a17ebe386ada2b8e19c46b63862c9698e18525ba3861196a8e185e5b2386185688e185b5bc38611d6b0e1845db43862d7690e18f72b8387c742a0e1d0b0b0386839e80e18ae2bfd86184abf61846cb7d8756c29f619856bbd863cb6af618fc5b3d863d968f618b4dbdd862b76b76185a6b5d86a40697618f61b9d8613baa7618b91b1d861aba8761d230bed862bda0cacddb0c2d35b6c30d834db0c8575d6c33d171ac96ad861802cb618638a2d86169af3618f08acd87a2c2d36185fea4d861306e36186c1a8d8642bac3618adea0d86438efd618656af58616dadd61867ea75862efaed618f61ab5862b76cd6192caa35863f16f5618f2dad5863c9ad5618624a55863b62e5618560a958614c2c5618be0a158616bef961ecb0ae5862f720d4eecb0cd3c532c3096374b0c7c4d52c3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b5a38c792da8e30a6b4a38c21adc8e30b375238d061588e37d254238d59f5f0e30be95c38d3af42dbdd8718bffa61c750e2e87184bfbdcc350e30c716438c2d3510e31fff7838c784560e38bb16838c77d520e30bf57038c5fd540e317876038c7e5d00e31eef7fd8c5afd7f6317bf6fd8c27c53f630a9f77d8c20fd5f630a5f67d8c5d551f6317757bd8c31356f631e5b6bd8c256d2f631f8b73d8c312d4f63169b63d8c7d6d0f6316cb7dd8c2a6d776320fb6dd8c32b537630d5d75d8c765557630b9565d8c299413c18bb1c9d8bcec63e86b3b1d268b4ec6ee460bdec9d8e0ec5c763176751d8e93458763772305d360ec63ffefdb1f2d8af6c6133eddb18b83a76c6112eedb18617ab6c63cdecdb1861ba36c62e3ef5b1d398ad6c65e8ed5b185aaa56c6783621eaf2d8c5d554b63e1b162d8c7cdd0b63163f7cd8c257d7363170d6cd8f26c5336308d974d8c5ddd536363570687726c69c1e89b1849dbc6c63c96b1b185adb46c63d9291b18bba87933c3630c7150d8ef2c58363aab140d8c2fe5fd631ff95f58c345dbd631fcf4f58c2cbddd63162f5758f17459d63170d4758c5dd5ed6322a15b58fe405ad630b4d4b58c796dcd630b5b5358c7e2d8d631e4b4358c31adf563093b5d58c2965b5631ddd4d58c2f75d56309ed111d6aac71562cab1fe58b72c3156382b17958c7895656308d96958d1ffd25631fb77158c2fdd45635b576158dd7048b6d82b1b9a193243f963ccb13db96f2c6fefe63feee58e9345396377230fcf7b2c61936acb195c2973f3996308d94658ebcc5e96394b15a58f12c5a963a001067d652c617cee4b18ff3a92c6c6ae0c16e258de03d096363ff7c58e93457163772339ab762c6181e98b1b1ab859dbd1630d4d5458c218d91631e634458c2d8de1630c635858c258da16317634858c214dc1630c0b5058c5c2d81630b734058c2fa5fe6322455f98c240dbe630d034f98c23b5de6376110ee66bcc6146ecf31863ba3cc6c6ae1ff6fb98c5ffd6e631fff6b98c29fd2e6308477398c799da1a1a7318fff87c7b8e634e0f4398c5dd5f663170d5d98c7b25b6633427049d66cc618e2eb3185ffaacc62ffecb318fffa2cc7a862f331ac8eaccc75462d331fe98a4cc62fe2e3318f53a8cc63ccec3318bb3a0cc73c6208e6fe98c2ffd7a6317ff6e98c7ffd3a63b5317698c79bd5a631eef6698c57bd1a631fef7a98e78c4183db5318400b54c617fe95318bffb94c63ffea531f718b14c614fe85318b3fbe4c612feb9318423b64c618ae99318657ba4c63e7ea9318b4fb24c62cbe893186aabc4c6166eb131c618b44c6830a9131e018b84c6fa4aa131d618b04c612ca8131853ebf8c617d2be318bf4b78c6c06e4300cf18c7e8d51a1ee31cd18ab8c63f46ce31dd18a38c71862f631e018ad8c75862d63185f4a58c62fd2e631a15fa98c612eefa30e318c7ffd0c63c4d10b837e8c62eeea4d0dd18c7cddb4630d375268668c617feea31ee18822db546308016518c7d2514636c377918d18dd6463c8d16918c5cc524631f317118c318d446316d16118c274504630b337e18c302d786345370b80770c718629c31e018bb0c74062ac318429b30c6dbc2f030c618cef8de8632eb75a18c29f4ea49d4318431a50c63cc6e43185b1a90c618c6c43184b1a10c62ec6f8318605ae0c62e16d83185b9a60c6448a7e0ef418c5cc550631f316418c288510630b410b807c0c62ca6b0319aadb40c61ac69031853eb80c63c160902d018c2ffd59a1c03185c1a00c617feffd18411aff462f06dfd18b51a7f4610faefd19803abf468566cfd1b01ba3f461206f7d18605adf461416d7d18f05a5f4618c6e7d18b31a9f461ac6c7d18431a1f462ce6fbd18ec9aef462ca6dbd1e068a6f463caaebd1e468aaf470ba2cbd185e2a2f46124af3d1f668acf462ffed3d18fd1a4f4614fee3d184bfa8f46108ec3d1862ba0f46195efdd18f9faf746166eddd18f61a774617d2edd18bf4ab7463b76cdd18bdda37463b52f5d19923ad7461896d5d18f25a57463c1ee5d18535a974610d63340e2e8e14042fad85d18638be74617feb9d18bffb674713a299d18604ba746195ea9d184d7b274749a21daec4e8c2ffde3a317ff58e8c7ffda3a3aed148e8c2a7dc3a3169f50e8c267d83a3159f40e8c2e7dfda317075f68c7a9dbda308974f68c79bddda32ac7061b6bb461002ced185ffa3b462ffef6d1e268adb4745a2d6d1853fa5b462cfee6d184bfa9b463ccec6d1862ba1b462bdefad18f9faeb46867adad1859ba6b46830aead19685aab4617d2cad18bf4a2b46fa4af2d18556acb46857ed2d19a63a4b4612cae2d1952382aa345a3dcd16168c7cdd05a30be97e68c5fa579a342bf0bbb7734617fe9cd1fa68bb346116eacd185f4b33462fd28cd1a15f87ddbe9a3a4d15a68c34dda9a30be94a68c5fa5c9a342bf04bb693463d929f50e268c31c509a30bff7c68c5ffd71a308096c68c211d31a31e477468c351d51a31ec959a8723462e6288d18f98bc3462da2b0d184e89b8dba1a30c574868c32bdc1a31f3f5068df5f42d3dc0d18f88a0346889a1710ffa8c340d7ea309036fa8c29f4d4a59f518fffbbd4766a2af51864fb3d463d3e8f518ecfbdd46173eb7518583b5d462e0e97518f53b9d46112ea7518617b1d463cde8751861bbed463eb2bb51f9a8b6d462f6a9b51857abad467036ab518bcfb2d463e3e8b519e0d8ab1be6a31fff1e636cd461002d3518438a4d462eaae351da10a8d47da42c351c928a0d462cc2fd518f30af54612c2dd5186b0a75463cf6ed5185bdab546100ecd518f03a3546168ef5518ba3ad54611f6d5518faca55469d9ee551a17ea9546ada2c5519c46a15462c96f9518525ae5461796d9518615a654616d6e9518475aa5461636c951845da25462d76f151aa07ac5472ca2d1518663a454619f2e1519cb5a85461306c15185eea05462f7afe51846caf94642bade518f7da794613b2ee5190e3ab94617f6ce518bdca3946110af65185d4ad94663c6d65194f382e632ca3) (ReplayFast.packedGroup 6 0xbff4bc4c5ffdcf13ab8953c4c57bd8f130c1f43c4c7e8df7131ee56dc46ee267d82349eedc4c20dd37133fe575c4c7d653d11ab8985ffb2e262ffe8b89d1c4bce2618aeb38985abb4e263f4693898f72b8e2743120be6d1c4c2ffd8713a68941c4f9625fb131eff5ec4c76bdbb1309bf4ec4fca25db13177556c4c78fd9b1308b746c4c7d65eb130cf55ac4c34753661d5898481a562610faff50f2c4c7e8d4b13998962c4c7b95f3118589846c99723f31320155cc4e7a25b3131f59069b666270312e9898437aa6263dcac989be14a26262faef189868eac6273662e5b0e8c4dbf8523134ebd70c4d2df417d1a1898facb06261a3a9e88c0c4eba25fd13ee895f44cf09dbd131ee54f44e6cc550e1ee899e1182adb5d13f2896744de03d1d1396897b44f5a256d130d1d0f9b75a2619eae688cb44c5d642eede689cd98af5c34d130bff6344c5ffd0d130a7f7d44c59fd7513097f6d44c32bd35131f3f3ebe7aa2617feaa898bffb2a2612aa8a8986aa859fbe5130bff5944ed025a513b6094944e1c25c51316255144c249585130d254144fbc25f9131fa35e44c768db9131e3f4e44c7b0dd91315bb5644c2eed99131fbb4644c7e2de913164b5a44c352da913082b4a44c346dc9130a4b5244c336d8913172b4244f6225f113543d5c44cec257e11d88985ffa62263fdae889ea18aa2277e12c889845ba22263eb2f08985ffac2269b7ad089d044a42262f1ee089a07f8577b41130c016044d243d011317517f84ca82c2f61bf0985ffb7c2736629f098bac87ddbde130bff5784c5ffd9e13167f4784c30fdee13db095b84c2b75ae1368794b84c7fb5ce137b255384c2cdd8e131f594d9861c2617fefb098bffaec275612a008ed84d0cf5361317597584c7d659011ab0985ffb2c2714128b09ab68bcc271a12b3098f1fb4c27c61293098fac822dbc613ad095184c7b2586130bff4184ce235fa13164b5e84c292dba130b1b4e84d50f5da132b094d986b4263fdacd098f72a6cc31a1374437a84c7d656a13e1096a84ea4252a13267f7284d3b454a131fed6284fa4250a13349f7c84f382572131e2b6c84d8f0d32131f8b30857a427b742f608d484c78959213388d4484c592de2130a4b5884c2c6da213540f4884c34751c11e1098546a8426191ac109df04a04264cfefe098f128bcd37c131fed6f04c91053c13e8b17704e69c55c13aa317718738264bc2349ec704c2365ec139b316c586d826169ad60985ffa58262ffee609842ea98262efec609853fa18263f46fa09c504ae8269c1eda09f1b8a68261ab2ea098687aa8263e6eca09b1ab85ddb14130c717904c28ed6413093b6904f702524131f8b7104c792d44130a8d6104c78ad04130b5b7e04c28257813349f118a7702614769c09849dbb0263f16ac098f25b30263c568c0985adbd026693e1e4cda04c2ffda81317ff4a04c28d5c813f0095204c3565881317594204c7d65f013e8095c04c5dfdb0130a7f4c04c7e8d8e61e80985ffaa026116ec8098bffa202777e20d76f804c2ffd601317ff6804f00252013170d7004c29fd40137d7d0b3f70026169a800985ffbffc62ffebff1f9f8b7fc618ba9ff18bbfbbfc614feaff18fd1b3fc70fe28ff18ff6bdfc77ae2b7f18bb2b5fc63f2a97f18b4db9fc678c2a7f18fc5b1fc619922762c3f8c84d5f7e378c96d986efc63f467442edf8c200537e3087175f8c7e4557e3085135e472fc61a568bf19a4f9183be7e30bff59f8c5ffda7e3f0f149f8c59fdc7e308b751f8e7bc587e3def141f8c5d95fbe3c5f15ef8c3495bbe31da34ef8c7b0ddbe315bb56f8c76ed9be31f8b46f8c312debe30d1b5af8c796dabe31e9b4af8c7855cbe30a4d52f8c32543f29c5f1d4f8a17c6711af9f18b25ae7c61496d9f1858da67c61736e9f1842dafbc353e3349f64f8c332513e31e2b78f8c24ad63e30d2b68f8cc78523e31f8b70f8c312d43e3164b60f8c346d03e31f9b7f78c2e6d7de3fcf1068a77bc61a3abd70cf78c2d35dde31fed5778fb3c59de30bcd4778c31b5ede3c5715b78eb5c5ade3099d4b78c5d95cde3b2f15378cd27d8de30cc94378c78adf5e3092b5d78c34adb5e331e14d78c7e2dd5e30c4b5578c592d95e30d1b4578c7e6de5e30b9b41786cbc6711ad2f18b25a4bc61496e2f1858da8bc61736c2f1842da0bc6122afcf18600af3c619aadcf18edaa73c616423e14f678f15c559e30b4d6678d5b4519e3ad717a78c32b569e3159d6a78c5bb529e398f17278cd27d49e3092b6278c34ad09e30c4b7c78c592d71e31f9b6c78c2e6d11e198f19c46ba3c62c96a8f185cdb23c610b688f1866ab5203e1e39b715878fddc5a1e37d7d4878c2d35c1e31fa35078d5b4581e30cad4078c9105fee308e55fb8c5bb5bee3ef714fb8c7894a955ef719c46abdc62c96cf7185cda3dc610b63632fbb8d0cf56ee31fa36bb8d0bf52ee356d173b8c99fd4ee31e2563b8c57150ee330ad7db8c796d76e31f8b6db8d2a0c7c219b71f9b8badc63fdaab71a19eb2dc63f468b71868e9d10be6e3a37159b8c7e8da6e3c37149b8f32c44cfde371846c8777346e3433d61b8c32757ae183718ad0bf5c6f59e70bcdeb8c2ffdbae39a714eb8c22dddae3e8b146b86b5c617b6cd7190efa0b831ae308017ab8c2ffd6ae315df6ab8d3af52ae317e972b8c2fa54ae3c7a10fbb715c617fe85718b12be5c61a4ab9718ed1b65c64bc299718f61ba5c62b76a9718eddb25c6177689718fc5bc5c61896b1718b25b45c6105691718f2db85c63f36a1718525b05c6173681718aefbf9c6f1fabe71845bb79c618029e718638bb9c617feae718526b39c62c1a8e718aefbd9c619aab6718504b59c69d7a96718bf4b99c617d2a671afbeb19c6146286718bc7be9c63b6aba718ed8b69c619ca3026cd38c5ffdd4e31fff5538f61c594e30bc54538c2495e4e315a35938c7e8da4e30a7f4938c25fdc4e308475138c799d84e30c574138c32bdf8e315ef5e38c7cfdb8e3169f4e38c597dd8e31ec35638c355598e31dbb4638c5eede8e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e77ad4d43dcf0d5b5a9846cb56a6102e95a9bc35b96a62fc2a5a9854282e638b539229064b616a61a9af9a985c1ae6a617fed9a98bffa66a63ffee9a9ee54aa6a63d9ac9a98ecea26a6173af1a98bceac6a63f3ad1a986a1a46a6188ee1a98b23a86a612cec1a985b3a06a63caefea98f57afaa62fdedea9855fa7aa616feeea98fbfabaa618fecea98f4fa3aa6ad9ef6a98fd1adaa62eaad6a9de54a5aa74d52e6a98bac82ddb4d5351cf6354d5b450d5342fd7d54faaa575530bdd6d54c5cdd35530d1d66107aaa63fdaaaa99220b2aa62e6e8aa9e610bcaa63cbeb2a9fe54b4aa6693e92a9e704b8aa63c56a2a98646b0aa63f1682a9b08593f0bf953dba14e106f2a63cf21736ee54c353539530b837654c2ffd595317ff6654c7ffd1953c3297a54c573569531fdd6a54c20f529530c3d7254c790d49530b476254c339d09531faf7c54c2efd715308ff6c54c7d3531530ccd7454c5bfd51531e7f6454c767d115356cf7854c7e8d615317556854e8ca52153a0a97054c79e4196da0a9fb94b02a611b280a9865bbfca749a2bf298b87b7ca611ee9f298fa4bbca79e52af2984ba8777b9e5308014794c3474e0edf729f194adca61002d729933fa5ca63fdae729865ba9ca749a2c7298fa4a1ca61aeafb298f01aeca61816db298f05a6ca61216eb298631aaca61ac6cb298bb1a2ca610c6f3298b29acca61a26d32994a8a4ca7d06217e8f194c5ed4b4fda3298bac823db865308714194c2e0dfa530bff5e94c5ffdba531fff4e94fbf25da530af95694c5be59a531ef94694c57e5ea531ffb5a94c301daa5309274a94c2c9dca5309175294c773d8a530bcf4294c20bdf253172f5c94c22bdb25316af4c94c56bdd25317af5494c59c592530d714494c210de2530a435894c7e8da25317554894cc77dc253a2295094f88a58253fe294094c3564e951fe29cf14af8a64cfede29c914828bb3c5308d97714c2f5d5c5309f76714c76dd1c533a937b14c258d6c5308d36b14c5b4d2c5315f37314c5fcd4c5330416314c33850c539a297d14d8255745308536d14c318d30519a2985ffba8a63ffeaa29860eb28a63c3a8a298faebc8a63cbab2298bccb48a62dd20b18c914c5ed4f01de2298f3c82f5b44531fed6114f7f2504531ee57e14e7f25785342fd6e14c2f5d38531f597614c79e55853a8296614c2365185309f77a14c76dd685360956a14df9ad285308537214c258d48530c636214c234d085316d37c14c57cd705330416c14c338530532c017414c5ea49235a829ffe4b20a63b8a88299a4fbc0a61256b0298b95b40a61896902986a5b80a618f6a0298fddb00a63d86802994d5828bbff930a2f5fe4f6e84af35dfc98b3a878bb3f93780f05177bf261002afc986a6b3f27ab928fc98f92bdf26114ab7c98b03b5f263e4e97c98480b9f26159aa7c9917bb1f263fae87c98facbef263cf2bbc9868eb6f262f6e9bc9d5e4baf262cea0b6ed5e4c205597930b3345e4c7ccde7930cb359e4d80dda7930c6349e4c258dc793176351e4c2c4d87930b9341e4c334dfb930d0b5ee4c5f8dbb931e334ee4c794ddb933be356e4c89159b935f5b14a8637263c9af5c984a6ad726111aff48eae4c2ffd2b9317ff72e4c7ffd4b938cc962e4c22450b93097b7ce4c7b1d73930d276ce4c229d339316a774e4c319d5393166764e4c359d13931f6778e4c2b9d63931fa368e4c5d552393a1c970e4c7e843b8da1c98ee3b07263eb281c98f3cbfb27f992bec9e664b7b26ada29ec9de64bbb261a3aaec98f64b3b26711a8ec98b25bdb261736b6c9842db5b27059296c9846cb9b26104ea6c98be3b1b266a2686c99be9beb2612c6bac98b85b6b26448a9ac98681bab261206aac98bdeb2b263b4e8ac9eac4bcb262f4eb2c985c1b4b263b4e92c9866ab8b263e7aa2c9fa40b0b267e6a1742c164dedcc134dfcc98b3a8769b799324416e64d1b3d3993acc97664c7895e291acc9ab0788a139993780f04d3633272192f4c9c264ad3262f6ad4c9e8a4a53263cf2e4c984bca9327d1923328e264c312c15d584c98bffbe327a192b8c98f3cb632612f298c9859bba32617fea8c9845bb23263f46ba30c464c31c5e1931df55864c2fd41899d0c9c064b4523219317ff7064c568541937acf6064c7e1d06e180c9f7a4b7d23fe93160d5fa4f360418e1df4985ffa7d262cea15def7a4d4aa55e930b4d67a4c7ffd1e931fa37ba4f25256e930ac36ba4c5b0d2e931e4773a4c5d9d4e9317cd63a4c28b50e93099f7da4c5d557693cd496da4fcd2536934e0f75a4c789556931ee565a4c7a75169382e104af7cd261476b3498fc5b4d263c5693499a4fb8d270692a3498b1fb0d2610ea09dec1a4c31c5fa930a3b5ea4c24edba93dc094ea4c7e2dda931e4b56a4c22347629cd498638a3526426af549bc64ad5270fe2d549851da55261276e5498fc5a95263c96c5498f15a152616b6f94984a6ae5262c1ad94984efa65261412e949843aaa526111a163ee4a4ec52512931675056f7c52676de388cd8a4c35d549a1d14985ffa45262ffee149e524a85261b0ec1498fc3a0526148efe4984a3af926ad9ede498fd1a792611f6ee4986a6ab9263eb2ce49868ea3927d492f64996ecad9263bc6d6498bf1a59268566e6498631a992612c6c6498b39a19261a16fa498529ae9262c16da499122a6927be620be8f524c352554931f494fa87292706e28a49f124bc9272492b2498f72b4926c102e688c924c3474146de24985ffa89262ffec2498fffa09272892fc498b83af126108edc4986a3a71263f46ec49867dab12789a2cc498faca31263e92f449868ead127d162d449e8c482a1b28930bff7224c5ffd48931fff6224ffe2508930a9f7c24c5a7d7093099f6c24c567d30930b9f7424c7a9d509308976424c30bd10931e6f7824c2d5560931fa36824c806d20930cf57024cc88d40931fff6024e7a2500931f59061b7fe2617febf898bffb7e27d5129f89ebc4bbe263cceaf898473b3e263f468f898f72bde2653bab7899573a7a23af13) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4d178ccc79d563330a75046f7466610e291998b30b866611e2a1998f3db0666100e81998f03bfa661b0ebe998623b7a66168e9e99f524bba665bb2ae99d268b3a6685fa8e99ab68bda663bc6b6998bf1b5a662cf296999cb5b9a6618c6a69984b1b1a666dda86998b39bea6614a6ba99857db6a66a1321efacd4ce4a65d5330af9554cc301d95330b27454cc2f3de533172f594cc2abda53393e9051764a6754d2e299c64ca8a662c8ec29985b3a0a663d5efc998bf7af266157edc99a17ea7266ada2ec999cb5ab26617bacc99c1f48797b19330c017a4cc31c56933d6e96a4ce7c6529331781724cc210549331ff1624cc7d1d0933c6317c4cc7d25713308876c4ce42653133396b744cc7d6d51330cdb644cc7e2d1133164b784cc796d61330bbb684ce7dc460159099a648b82663c4aa0998612b026611b28099bff7bfc662df6bf1984fdb7c66ffae1e86cf8ce97a5de33f719578cc5b9d9e331faf478cc787d27d1f7198600adc6618e2d719e60ca5c6617f2e7198ffca9c662e4ec7198fe7a1c6749a2fb198fa4aec662cf2db19d08ca6c679232eb198afbaac6611b2cb1985eea2c661476f3198fc5acc662f16d3198635a4c665982e3198f2ca8c663b52c3198af0a0c661022fd198b20af4663c82dd19d68ca7466d5d2ed19931982edb5a330801668cc21c51a3308537a8cc294d6a3316536a8cc318d2a330963728cc358d4a330863628cc2c4d0a3317e37c8cc244d723317016c8cc2c4532331f31748cc5cc552330cd114e372466ba0289198f98bc4662e62b119eb0cb4466143a9119ba92b84677c220bb6d08cc7fb58233396b408cc236dfc330adb5f0cc312dbc330d4b4f0cc29addc33094b570cfe8659c3315f7470cd7405ec331f315b0cc5cc5ac330bb74b0cd8255cc336ab7530cd12658c330853430cca1cdb7e1fa198400ae8661802da19846ca68665982ea198f2caa8663b52ca198650a28662bc2f21985dbac86617d2d2198b20a486610a6e2198529a88662ca6c2198f20a086618c6fc1984b1af0661ac6dc198431a70665422ec198489ab0668bba1700e60cc300518330c717a0ce37a5683393e96a0cc564528331d91720cc26054833a4d1620cc7d25083316797c0ce6fa570331fed6c0cc2c753033396b740cc7d6d503308db640cc336d10331f8b780cc312d6033164b680cc796d20330bab700cc29ad40330aeb600cc7ead00330bbb7ff4cc02d7fd31dc56ff4c28953fd31e2577f4e3fa55fd3664d67f4de0d42b718fe98613bdfa611d2b7e9ae80b5fa63d7297e98f98b9fa62e62a7e98f13b1fa6175287e98568befa63da2bbe985f4b6fa65ec66e36cdf4d3245d7d31e2555f4c309597d308d945f4dffbde7d30c2759f4c7f1da7d37fd70fd364fa754d2e3e9ab68a8fa672d6c3e9a648a0fa63c4afde98ae2af7a6184adde99856a77a739c2ede98f2dab7a63f16cde98addaed831bd30c017af4c2d356bd316a56af4c7a952bd30aa772f4eee24bf9da5e98b17b17a61ade85e985afbe7a733d2b9e99cb5b67a62b4e56d0ccf4d3245d3d31e2554f4c309593d308d944f4ea925e3d30b4d58f4e9345a3d3167948f4c569dc3d30c7750f4c7fdd83d356d140f4ce235fdd329b75f74d1265bdd36ab74f74c592dddd32af35774d43659dd316bb4774c7a3dedd30b6d5b74cd64c1b05d6e98638a5ba617eae6e98bfaa9ba62f0ec6e98f77a1ba63be2fae9c464aeba63cb6dae985ada6ba63f16eae98f25aaba63d96cae98b4da2ba63eb6f2e9849dacba672d6d2e99b76a4ba677420a5ef174ea9a545d317b56174ff3a505d30af5043f7f3a754d2bce997bbb73a719d29ce98b23bb3a616ceace98f57b33a62fde51cec674c3005e9d30c715a74ea9a5a9d3ff694a74c5e05c9d308415274c598589d31ff14274c301df1d309075c74c7d1db1d30ac74c74c33edd1d3c6315474c23d591d30b754474c7d25e1d316795874c7a1da1d30a874874cb1edc1d35d015074c221d81d309fb4074c2364a955ff69d534afda73ed2df69857a82c7b3ed3cf6977b4c2f1d5ed317d73c8773da618028f698638bdda754d2b769d2b4b5da62b2297698ec8b9da617e2a7698f3db1da6164e87698653beda62dcebb698af3b6da749a29b69847abada616eaab698fa4b2da62cf28b698fd3bcda6174eb369a885b4da658f693698f13b8da62c26a3698489b0da6ba0283698bbcbf5a618c6bd6986b1b75a6184e9d698b39bb5a62ca6ad69846cb35a6130a8d69b574bd5a6c992b5698ed4b55a672d695698f5cb95a7899208dad2b4ea9a58ad3f96942b4c2bd414ddf969c914ae5a754d239b6ecb4c7ffd32d3aa6974b4c5bd552d30b8764b4c299d12d3179778b4c7cbd62d316ef68b4c32fd22d31dbf70b4c327d42d31fbf60b4c5d5502d30af57f34c2d357cd3aa696f34d5b453cd3396b7734c99fd5cd31e256734c30951cd3388d7b34c592d6cd316bb6b34c360d2cd309837334c85754cd315bd6334c32b50cd3177d7d34c7b0d74d315bb6d34c7e2d34d31e5b7534cc2b418bdaa6985c1b29a62ffe8a6985febc9a778d2b26985a1b49a610ce92698ecbb89a619dea2698b9fb09a6ad9e8269849bbf1a63eb2436ede34c2005b8d30d4d4e34c2ffdd8d317ff5634c7ffd98d385a94634c2725e8d315c95a34c7725a8d30bc94a34c35edc8d3177b5234c5b1d88d309c74234c585df0d31e175c34c2c5db0d31f174c34c2e5dd0d308575434c295d90d316574434c355de0d317575834c7d5da0d31fa34834c5d55c0d3c5a95034d5b4580d342fd4034d74edff5397a95fd4cdbb5bf5332274fd4c2f75df531de757d4c79e59f5315e947d4c214def530c635bd4c334daf530d1d5ad465ea63fdae7a99220a9ea63bcec7a98faca1ea63cf2fba98af4aeea610a6dba98529a6ea62ca6eba98631aaea612c6cba986b1a2ea61626f3a98669acea61a16d3a98bf1a4ea63c66e3a98f05a8ea677c6c3a99122a0ea76b52fda9eed4af6a62cea1696eed4c240d3b530c9776d4f4aa55b53dba166d4c205d1b53) (ReplayFast.packedGroup 6 0xe6b985a6a9ae617fec6b9da5ca1ae7a972fab98ae2aeae61abedab99856a6ae63cb6eab98fc5aaae63c56cab98655a2ae62d36f2b98addacae7d972d2b984b6a4ae62cdae2b98f61a8ae6191ac2b999e6a0ae61412fcb9bd41af2e61292dcb98b2aa72e63d423ed0f65cc2d3559733d170656732e6144a8cb98f12ad2e3e9734c0f05a66d2e615eae4b8ea5ce6ce52973ab3904c1792e78972a4b98f64ae2e389730bff425cc360df173cb394d9c6e2e617fed8b986afa62e7d512e8b985a6aa2e73672c8b99c46a22e6615af0b9ab68ac2e7d962d0b984c1a42e62c96e0b98f2da82e612b6c0b98bada02e61496ff398615afce63f16df398625a7ce61a96ef398b4dabce62b76cf3984f5a3ce63fd6f739eb9cadce6758e0caceb9cc2d352e7315bd739cc25b54e73166d639cc7b0d0e7317237d9cc7c8d76730b256d9cccf342e099b39865dbace66a7e16bad59cca4451b91cb39f5448357b1673d969799cf0ce566731f59699cc771d26731fd7719cc2f5d46730b315d1870ce6169a83398fffbf4e754d2bd39cdecb74e6165a9d398b96bb4e63b3aad39842eb34e618ba8d398561bd4e62d86b5398523b54e63c8e953986b3b94e62ecea5398b57b14e617de8539847fbe4e62f9ab9398516b64e6133e9939857fba4e63e6ea9398baab24e615ea893984afbc4e61002b1398638b44e61a9a91398f08b84e754d2a139c504b04e7c6e28139909abf8e69c1ebe398687b78e63fda9e398b4ebb8e63c4aae398fe2b38e6184a8e398bbbbd8e78fb2b63984efb58e7087296398fc5b98e61036a639864db18e63cb68639a3bebe8e63c9aba398b06b68e6151a9a398b86ba8e61412aa398b1fb28e612568a39e320bc8e63f6ab2398625b48e63e8a92398522b88e6128aa2398bdcb08e6c42e823984e5bf0e63c36bc398f4db70e62e9a9c398fd4bb0e612caac39accbb30e612c68c398f31bd0e614a6b4398ef4b50e63c5294398b80b90e62f82a4398b72b10e614220c54c21cc31c5f073aa695c1cc7b2db0731e2b4c1cc586dd073169b541cfdf659073163f441cde4a5e073c641581cc2825a07317b9481cc31e5c073160d501cc2b3d80730b8f401cc2535ffb30b515fecc256dbfb30d5b4fecc312ddfb3164b57ecc22ad9fb308cb47ecc30ac7481f7d9e5f8adf662e1ad7d98b25a5f667742e7d9852aa9f6618567a82e3ecc7d250fb316797decd740577b3b2596decc79d413bd9bd9f9ecbaf663d8eabd9848bb2f662e2e8bd98fcba4963e7b30c7159ecc2d35a7b31fff49ecea9a5c7b38cd951ecc7f7587b31e3d41ecc24f5fbb30d3d5eecc230dbbb30cc34eecc5d1ddbb308c756ecc2b9d9bb31ee746ecc5ebdebb3161f5aecc7dfdabb30b9f4aecc77fdcbb30ab752ece93458bb3175542ecc7d25f3b316795cececb65b3b317b54cecc2dd5d3b30d3f54ecc2f7d93b3510b44eccb1ede3b309cf58ecc5d7da3b3161348ecc244dc3b35d0150ecc5de583b30c6340ecc358dfdb31f0f5f6cc218dbdb316734f6cc594dddb308d9576cc26159db33f47476cdaba5edb317e95b6cc76a5adb30a294b6ccd31dcdb309b9536cc213d8db30ceb436cc2badf5b316eb5d6cc7e2db5b30c4b4d6cc592dd5b3176b556cc24ad95b3166b456cc28e5e5b33b21186b6cb6785b2d2d98512a4b66693ee2d98f41a8b6663aa1e2ae16cc5d7d05b39ce17e6cc7a0d79b308f96e6cc5de539b3084f766cc273d59b372d5666ccabcc17bd8cd98fffbd36754d2b4d9e46cb5366153e94d98f4fb93663b3ea4d98583b13662e0e84d98b53be3663d4eb8d98417b6366185e98d98b37ba3663cdea8d9942385e7b91b30801446cc21c5e1b3aa69586cc5d55a1b3e2e9486cf7565c1b30b01506cc224581b30a91406cc5a45feb3097b5facc349dbeb308a74facc319ddeb3096757acc339d9eb309e747acc771deeb356d15bacd0bf5aeb3396b4baccdbb5ceb3082753acd2d258eb3388d43acc592df6b316bb5dacef565b6b309834dacc5ef5d6b3215d55acc871d96b3162745acc2215e6b317b959acc2ea5a6b308b949acc7f4dc6b3083351acc318d86b3166341acc214dfab31e7335746f566184a34e6eeacea9a53ab3d55976acc5c955ab3090766acc329d1ab317cf7aacc347d6ab3f79904b77556754d29559ecacb95662d6ea55985e3b1566106e85598bebbe56619f6b959fbcc828dbb2b3aa694cacf8965d2b30c6f54acc21fd92b30cc744acc2c7de2b30ac758acc579da2b30a6f48acc33fdc2b315ff50acd5b4582b342fd40ace9345fcb31f495f2cc59e5bcb3fa594f2cc7fb5dcb32441572cc7d7d9cb3aa69472cc5f7decb31e755b2ce5965acb31e2535956596754d2e659c930a9966111ec659ae80a196764b20af6fd2cea9a574b336ed6d2cc2bdd34b3088f752cca6dd54b34499652cef84514b3b259792cc79d42fbdb2598f98b49672c321730c92cc2cc549a1e25985a6a896754d2c2598f72a0967a332fc59cd4caf16710b2dc59857ca7166180eec598593ab166179ecc598b97a3166ada2f4599cb5ad1664cfed4598f12a5166184ae4599c46a91662c96c4598b5da11661b06f85984c1ae16642bad8598adea6166195ae8598f17aa16619fac8598fda834bb10b30c71782cf816560b30c09682ce934520b31e75049778167ff32a0598f77b016749a280598f3a85dbbff339f995fccf18c5bf331e75054367e673b32ef998638abe67a732cf99fbcca3e662fe2a4d0fbccea9a56f33a7996bccd5b452f33396b73cce0fa44cfda7998638b1e663bea879985fabee662feabb998ef8b6e6711929b998f2dbae663f16ab998f65b2e662d368b998fadbce6672d6b399c2c48ee83a7331e7549ccc2e9dc7330adf51ccd5b458733396b41ccc99fdfb331e255eccc3095bb337fef78cc6766614beed99c6ccab66749a2cd998f3a82e9b1b330b4d7accea9a56b3356d16accce5ad2b33267f72ccc78954b330c2562ccce2350b33164b7cccc5aed73330d836cccc260d3333215d74ccc56f553330cad64ccc33f51333)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaaf9da7cb2be779f28af9f17cbcbe705f2b2f9857cb4be61a4e92f98be795b3bc5f30891517cc2c9d85f30ca72b6760be6ada2fcf9cd9cbb3e379f317256e7cc229d39f30bcf2b677b3e754d2acf9917bb33e709f28cf984f3bd3e618de56ceda7cc25eda9f30c074a7cc241cad9de4f98f63a93e6122ec4f98b8b95b3b09f3396b7c7cd2d2571f3388d6c7cc592d31f30a4b747cc30ad51f3bd592477723e6100288f986a6bc3e617feb0f98bffb43e754d290f9f1bcb83e61392a0f98ae4b03e63b9280f98be4bfde62ef6bf7984e3b7de63c2e9f79858bbbde610aeaf7986abb3de615ae8f798baabdde73672b779ab68b5de685fa97799cb5b9de66ddaa779a5a4b1de6102e87799913bede617babb798612b6de613069b798ef3bade62f7aab7990aeb2de6438e8b79850bbcde62f72b3798442b4de62bd293799d6887ce3c6f317ff51bcf15e586f3d57941bce2ce5faf30c7f5ebcc79fdbaf31f874ebcc211ddaf3166756bcc799d9af30c5746bcc22bdeaf30caf5abcc27bd82f1d57985ffa55e62dfee579840fa95e616fe9978e2bcc2ffd0af317ff7cbcea9a572f309ff6cbce2ce41afd997985ffba5e62ffea979ff3cb25e62cfe89798fc3bc5e6108eb1798b33b45e63cce9179862bb85e6115ea1798657b05e62bde81798b9f99473fcf30b4d5f3cc2ffdbcf38b394f3cc251ddcf30d47573cc7d9d9cf308e7473cc2d5decf315af5b3cc76bdacf30c1f4b3cc7afdccf31ee5533ce06e58cf31fed433cc2c0df4f3086d5d3cc320db4f393094d3cc2ffdd4f308b7553cc2d3594f3a1b9453cc32b5e4f30b6d593cc7bb5a4f31ec9493cc2ffdc4f3d079513cc59cd84f30c63413cc357df8f308535e3cfaa25b8f330ad4e3cce235d8f31e5b563cc592d98f31f8b463cc2dade8f308eb5a3cc5ceda8f31e2b4a3cc5a6dc8f315bb523cf61e588f317b9423cc5b3df0f352035c3cc2e143d85d8798bf4a61e61452e8798638aa1e6a406c8798f61a21e6177af079a2f4ac1e6670a24e0e83cc353520f30bff703cc773540f315df603cc200500f30bff7fdcc56957f730d5f6fdcfaa253f7330ad77dcfb2c55f73388d67dcc796d1f73164b7bdcc7e2d6f730a4b6bdcc30ad2f730a1b73dcc2e6d4f73085b63dcc78ad0f73169b7ddcc56ed77730cd56ddcdc80d37731e3f75dcc7ed55773a5b965dcc214d17730c5379dcc794d67730c6369dcc598d2773176371dcc218d47731f7361dcc32cd077308157edcc35957b7317016edcc79053b73172976dcc59955b7317ad66dcc29751b730c717adccf45d6b731ec36adcd17a52b7308a372dcccf341411a5b98638b16e617fe85b99e8bbe6e63d86b9b98f82b66e68bd299b98411ba6e63f0aa9b985c2b26e6141289b98587bc6e62d9eb1b98b04b46e62f7291b9a708b86e6175240b4d0dcc2ffd8373cb392b68606e617fefeb9e65cafae79672deb9ab68a7ae7d962eeb99c46abae62c96ceb98525a3ae61856f6b9848dadae619f2d6b98600a5ae618e2) (ReplayFast.packedGroup 4 0xb976902c5cbd240b0aef2b67788163b3aa20586b3b08162cae82058b57bf01617de7acede02c2ffdb80bac054e02c595dd80b8b390bbf6b01617fecc05d534a3017e00af40584e4ad0162ef6d40584e3a50163c2ee405858ba9016172ec40586aba101615aef805cb7cae0162eaad805ab68a601685fae805cd9caa01672d6c80586c1a2016184a0bdcf802c2ffd600b8b396802f15e5200b0d477002c239d400b0b576002c76bd000b0c1f7ffcc26fd7ff396f96ffcf2ce53ff356d177fcfb2c55ff39b3967fce37e51ff30b4d7bfcc7b956ff30cf96bfcc360d2ff31e8373fcc5bb54ff30cad63fcc7eb50ff30c6d7dfcc7b2577f3388d6dfcc592d37f30a4b75fcc30ad57f3091b65fceace517f30c7179fcc2ffd67f30d5f69fccc2b527f31e5b71fcc7e2d47f31e2b61fcc5a6d07f315bb7efcc7b0d7bf317236efcccf353bf32fa176fcc28255bf316e566fcdea0c2ca98df9867cbd7e6169ab5f986c1b57e63d0695f9fa5cb97e62ddaa5f98656b17e63f5a85f98636be7e63d92b9f99c46b67e62c9699f98525ba7e61796a9f98615b27e6180289f98638bc7e7adf2b1f99856b47e63cb691f98fc5b87e63c56a1f98b4db07e62b7681f98f61bfbe62e46bef98f91b7be62f629ef98fd8bbbe6679aaef9a487b3be63ea28ef98504bdbe63e02b6f9bd4188e43adf30bff06af65be6167ac8f8f37cc2ffd4df3daf9637cc7d9d0df30d577d7cc56bd75f3081f2b6776be62eaa9af9ae9dbabe7c9f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc305d534a0c17720afd05863faf41614fedd058b3fa74163cfeed0584bfab4163f0ecd058423a34162ccef5058f33ad41610aed505862ba5416115ee50584f7a94162bdec5058b9fa14162d3ef905b28e835fb720ba6056c82f0415320b89057482c7ffd520b1f176482e84157809890585ffbc4163ffeb105c59cb44178af291058acfb841615eabc04d082ea9a444edc105d534a04162b42fe05c702af817d40ade05f702a781644eeae04f702ea9a45eedae05917bb381663be56cec702c7ffdec0b1e9f5b02c5a9dac0b1f174b02c20bdcc0b166f3d676981617fec6058573a18163eaefa058bd7ae8162c3eda058f7fa6816ad9e8b38f502ef015540b15a16502f8815140be6f97902c319d640b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16677f82c799d7e0b08576f82c315d3e0b08af7782c32bd5e0b09ef6782c57bd1e0b173f7b82c7cfd0a09b70585ffb5c162ffe9705cd82b9c17260aa705857cb1c161a4e87058f0bbec162f9ebb058657b6c17340a1daecd82c2ffdd60b17ff5582c319d960b0b974582c5cbde60b0aef5982c7cfda60b9a0504df64c1617fee3058bffa8c163ffe) (ReplayFast.packedGroup 1 0x6c42c2ffd310b17ff7442c7ffd510baa696442edc15110b7c0f7842c31fd610b0a7f6842c59fd210b1e7f7042c25fd410b1f876042c211d010b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b39 : f 39 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b86 : f 86 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b119 : f 119 = false) (b125 : f 125 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 78, 153, 168, 172, 193, 212, 238, 251, 252] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| pos 119 ||| neg 125 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 78 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 238 ||| 2 ^ 251 ||| 2 ^ 252).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h238 : (2 ^ 238 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h73, h78, h153, h168, h172, h193, h212, h238, h251, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b76 b84 b86 b96 b106 b119 b125 b126

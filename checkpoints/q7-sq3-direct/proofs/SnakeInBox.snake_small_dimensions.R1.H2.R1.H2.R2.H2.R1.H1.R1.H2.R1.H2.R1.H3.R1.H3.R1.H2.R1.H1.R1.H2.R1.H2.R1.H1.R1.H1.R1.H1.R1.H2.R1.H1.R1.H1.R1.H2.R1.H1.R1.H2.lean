import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 1187857)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985488007) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 52232104501263))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 64327672078421)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254295)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 123709622493385) (.fork (leaf 136903762026697) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946225)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440393785)) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4538783) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4555263))) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10010a588fff31822205c09740e9b077783cfc0f400f4603d503d5d1eb607b025e201e91be6689eb0767b6079bbb804b9b8f304004244a14b11ffe62e9440b01198123c074a077701df01dfc0f0e03c423c581e365f3344f583bc91d96cbc4025c81e05b03c8b1602d7016b308b4122519548fff3155a145014540a2b03a903a9c1df407a107c503e2c1f3607ce47cf81f401f4c0fa72cc9a15801e4ce2cd029621a000a2062c70c98e2b88296212c414f604b9076b227aed9141b450d0c0d6e315d98b0509723b5a0a588510315d83b59ab485c889f43052c44f5825a8ac0d6a840a58bb6842d7016b01e4c8f9643e621440144c5ae9076b227aef54414b11ffe609645a398a451d34074e03bc01e881e8e0f5603d621ec4be8289eb079da1da109726025458b028982922b33847052225c0dd858ca0802848a47ff98989104c043e022081108125c0756075f21d840ec40764076516595b232852c42d7016b01d2e8eb643ae21a000a200c0f0c98a1b491b4e86d468ae2343c1a2c068c06a581ac81abc0d1708b701d2109720b162d59013d8144c42e5311987518200a12290a588fff31162105008d408d70495024ac0e920eff03c4a3c5c0f18078e078f188b50b5c0eeb478521440c464052c711ba27ac1de68766458b0f730144c22244376037b81c5408ca5092228ec09880e1f453fa375813bea576bcf08602051312368779d5bbc200414b1096204b903b3227ae470d2f103c1414b11ffe621c47db81f700ff08ff307fb17ce513d60f6f43b8212e4144c5faf458b61318200a14b1173c8fff30f4a3e381f7687e007e303f1c08220bba05df97ccd13d6053602970299c0f688eda425c9369516be05ac058b03ed909f00a26051d8131027fc0f7b463f987d8136c84de426401808ac3c12291c0e8704470521ba41bac06ec070d8387c1bdc163244f7854404ff414b10b9c8caa47ff982e4c3a2862a062b0315c0c5807d402ea03fe9be6684f404f5027ac0a6c052e053383dd91dce84b91a2e0c9e87ff985401fee0ffb03af03e781f740fff026b181e81f9c8a260200a12290a588fff30c901a00c33089eb30cb81ee10ee2d5af28d6b6b6cc26286ec1081037e81c2c0e1a0715039bc0e74074030d18cfbd14ac0a7f451f8126108b2046242250271a45cc29d814f4619a4655a1344abaa8cbb026215816aedc1310ac0b57ea1fff77ba0a588fff04f581dc58c04d0020a588fff05ad8306816bc0feb43f8a1e65c2bc077144f5825a8bcf0daa72d9116a6809d2048a4296232ad1ffe2ef04376037e81c1e0e2a03a0185ad143607c255b48293c137e0a7f428f028f809308ccf4643c8d8a740232ad1ffe05220527829580f848ccf447b94b24bd6c5eac64704b8ea5cd83ffc5de086ec06f7037e81c540740167b01ee1845033ef452b1231853fc14b1c29087c603f117ccd13d60f67705e076c8296384f51d8e5f3344f583a791d1e84b925e203abd259784ca0a58e12f47d517ccd13d60f66476ba12e4978807c8458b02898b5b655af2cf74bc40296384a0be6687ea43ce22d7ef17414b109e809ea04f5829ac0a6c052e02988299cc17e85ae02d61844c9d04079c03c8a3b39162c1923216a8d33706e583980ed28edf476f21dd00ee40a2623020f730a35a86ec0715183e51814193143692369db5640d0f068b01ac81abc494e027b01da911ee8cd60912b1364b3981b790dc286860346035680d620d36113d366bc09ec3dbb64a7012640ed48490463fd83e825c82c58173c8cab67d0a316818bc0f7759f38bb8ac12c1005173ce0cd59f3826281316582557b3820ad179686ec02af01c601c7405560ad5040145cf2cf9cb04a86ec0705038d81c7404dc44d3013481796882b4553995983f503da91db684b9051312b25a6442e7919568fff0307018440c240c27033301d801f7c0ffe03fe3827c1dcc84b903dd29fd10dd80dd725e201fa1162c167b437b237580e14598e0a5889eb2f3c23cd912d44b9d03f4216b88ee03f9ac0a4609147df03ff8c0743cda0a588fff3042a3aec1e1e0f5607db81f700ff08ff62f9ca27aefd8582051e8e07b1301d07908200b81f508280effbe750fff303c83eeafd64158273ac14b1c0c66060303921f880ed889ebbe67052c45cf381a5178e062a03ff01dd113d64b9db061052c6f99a27ac1db44bc42c0f0edb845b812e4c0bc876430268e978200a2e79bf445e4e302b21f180fc4603c1ecf605465e207c8851312f12fccc3a681d560eba03b01793a730c14b11ffe603a42a001d581dfe0f4703e303edc1f748fbe03f117bd113d60f6743b6212e4144c4ac99cd10a260200a14b1173c8fff2fc9a27acc04884bc04bd01d380ef007a207ab01eb10f5c0f5e03d901da19d348b1625e20f4a85cf232ad1ffe5fb742f1018380c22061206138332c0ccc076203c602edc0bbc07fc477321ee94fe884b903760375c1c140e6b2114a1808bfe807e8458b067482cf68deb437b21ba41bac0df7070b81c28bff28a76053d013c509b4139abfc619d844f3228fc202e43de0914862102b00d08d183685a6034201fd9bfc65fc96fea01ba433a40b9a4cec237dc0b88ad960914853802950cfe4bf7c86e906f581c24ab7204e6424c213680df89a4146eb070c824537f250dd20df7070b8279909e28461022c8136856cb2f0e08028deb03848389c14fedfc104e7357004db41005131404e44feb048a46fb8385c09309a41444b8136a5e1c3ffcbf5c8ebb078781f700ff08ff628fe92f103f343ffcbf560fbbb06904016f9d81005bf4a88260765591c8200a2e79bf388544054503e381f8e51ff42b04da5a5e2160780f900c8e03f503da91db684b92564ce4987ff97d04bf145f8c430701d841e2f7cfebcf08602bf130ff3be7304016fc321052fa0414b1173c8cab47ff97d490bc406120613819980ec407fc4d7392f100a20193143f43439c1b4c8f864344834e823205f672fb417cf4bed20ee66faf2495c80e42c2e98dc2c1efb2429f8bea65f61458b10a7d84ac3b9aa6360ee66fab010059cfe8dee4376038281c7409bb607d900b8375237580e18b8320b0942a6191c052c47ff97d281d7c068025e201442e6ac10050a58868025e201440181e5c8743ac2209ac0f41eba79741e32f9d41ff8bdde3fde0802cf3ea2b5041425e25f3487ff83aec1e1e07f847fb5f33ac0f0782af94a3ae81e1c07aa07db81f701fe407fa25e2178fc29641001be3e881703bb03d181ebe4bc403d223c7db54d7a7e0b9c8caa6f7f2176018ac0c57076303c680fa80fc62f8992f103f4c14b10ac006802c0f22d1c0b581945479ba3fb90a200c9e436f21b850d0c068c0685834d891960ee769c4812e67d0c1001bde88408020503aac97880eaf6c69014b10d0177320b9cdeeb45d701e280f34cbc407e7b7a7d16bf47c2bdbe877c03e3179e11e4ecbc4029621f21b53c0680060781442e2157b690ac04e5f25e22303af3dc10010912dec3440b02338119e0efe0403810180f02de784775214b10a2004d616c08346c1a5e5aa1029628b6d090c896a10f5052c6f5ea15000facda9e03405d36af4037a881f560f2b426b014b10d017a9622dc8431068721a291a1e0d1606a581ac81abc15492a05227a5a30234bd9cd213da0a58896a24688a6f8296232380a217156bd3c58f22d6ca6b9ee97c10010a5885ce440782ea8bd20867e029f01a10181e5ad9428815fb1168f722a0a58d81e45a382d7c0b58079443ed214400d000c0f2f4101db109720a26b7ab04e905135bc5af3c23ead0a5886802f0a5ad9829621a00bc281e521ffe5e262f139799908cc0749077781e250f1807666f3612e743c141580b5b2852c44b51184516174b120a588fff2f2ca1dd81e8c07aa07aba3d6c978807a46c0f22d7cbc5c3c7ebca68760078b014b11e6c8680bc290fff2f2501d780f105e4d0ee30560b03d0fff03cca2c2e45d414b1bc7a8eba078701f701fec07706f1f22d1cb37e856003405e01a5ced2978200212250a58de3044670233c1dfc0ecb434012f109cbed81e45a3bb4ba31e92f12f16c1a02e97c14b1b52ede2945355df4829621a02ecfc22def11c1229125c0e9bb3991ae7029623ffcbc308466078701e2197880781458b0807aeec578490e920eef0775a14b10a21767e19568fff2f04a332c0ff8cbc403f422c585c1d77621ffe5dfe475d01ea80fb807f847fb12f100fcc87986c795d2f8296377b4bbb0aa7b0296377c93de25df525e25a9782b003238ba5f6b661ffe4e7542b003238ba5e1e661ffe0b0720e997770bbca4e7542c49633c3f642c580b145ddf6d4ea2d1c9b4b60e20fc8cbb1138dd91287ff83d5d97880b160f495dd12ee5a1dd81eb64bc40647174bc78fc100108100760064712f10ba5e3a5abb928efebb3f052c47ff9768d168e34a01ad317679bb3e877c03c423c581e365c88025c816b81e1687844c9328274626c85322ed22692576e619d20ce8176a02d8a8deb4374837dc144c200d953306e84374837ac42043bcab5b83c1abb3e8f1625e21607aecf4323aece432389cbe0fff2ec0215001dfe07c607db83ee91f7c07e22ec0a22dc09725d8c42b011724161489161f568b162e4401e510fb48b4e026b15d810b5c5bd542894456a2f5076c85cf232ad1ffe4bc42e9b175690bc20c2703c601ff10fd08f366eb703b99b54a48952d51a16b87f3412e4162c5d6403fb216b091b685841bf708778349374ca169c5d6117d4c8db82d703f9961000fdb43dd228ec0988d40ebab00782ba670fff2eaa81e26e9bc10050914dd376d6ca235811ae092b078f16079168e05ae02d60c4c46b4c0f0a43c33193c626cae2e643e828980dbc868606ad13aac1dec84d113f5a1c4585da1c4aba5f74c60f0007e02e978f2aae978f2ba5d8d8df87ff96b643ccc12290a588cab47ff81440b9ca85b105b303ae80f5407dc03fc23fc81fec0cbf03f334a5d168e05ac02d703fa90fe0dcfd18988c4d9912a44c31ad3121f44432464f273b21b790ee08686025c835689d5607c1428910b010dd80dee0391039bcb9d6860c05678bea863543f5e0c041931688d01b450da887c1434301a300a240d2f068b9232c0ee084b9058b10b010dd80dee0268826ed1c0e86e90374059ec7b7c17391ffe5cd545d783afc0fa20fbf03ff03fdd1f9ed1ec45a3816b0144c5aea425cdaeb8200217391ffe5c9544bb025dc0e9807a007a303d5d0f6007a46e6196079168e0a262d5111358bde41808144c5cba2e5f172203d441668169c581e6e5ac8fa8296212c412d40ecf6dc0c2c48244a32a9144c5aa2226b1726511ee0c7f106121ac50d648d6743430343c0d180d2f036f01a701b8c06cc02432327911bc0b1e0318812410b3c85c11975079e6e4b22c5ad7456ecc767c3ffcb9120ffb03af03e781f760fce426b16079168e0a262da45bd5826b5c8782d6581e820021225b8aa887e043f83a981d560ec70757b71e01d1e84b9058b0d3c50b593e860a58896a268b22c380eb2d1f442d6118411d6e8c060c98a1b491b4e8d0f068b0352c0d640d5e0513013e0b54444d6027b03a79147604c40b3f21bb01c54494e053fa1d410a444fbb063fd11d829622e791956dc4245e3833280fd4dc4b44b5170d6c1841dd109720b16254da2d1cb6acdaa04289149883e256a61168e5b8b46d321a241a7411902e1a970ad14f604b92cc123b6ada442d1cb540db8b639a01b450da897dd034301a30b5dc64c2b820040145cf3707908220bba05df9480d4b3e0eda45a396a81a4c56902a5268b472d5021808a4c40a262dea81ef9b82486ec06eb8382a90641d002011268a09148caa4655a28b8145e051807c701f21b0528ed742d7016b0168e0b1607cba3e69b540db8b4301030180da286d246d32369d0d0c0d0f0344834580dbc0d4b035901ad81b8e0d5e2d59013d8144c5be303de33eec18fe511d626f160f8843632ea8580b38e0376037b8119698c64703a1c110dd20dd6038884d69134e333a0a13040042e723ffcb7385bb247dd2203c1754076c42d601f6909d251ad437601d00201004f82dda16e291ef486ca46cba1b3111ee0c7f0687834580d180d5b06a70359c09ec099e418505020585ca5fad5036e2d0da28da6436a21a180d12068c0349034bc1a740d1708c816e750b5852622dd0168a83b55352c8e684874a0010fffb5ff08b707ff813e0aaf244d52dc2246410d388d3a468781a240d940da62dc5a3ee90b585b57b7151931b541040042e721508150e07da61618f7a87ff96e011f7485acb5d35aa04301064c50da28da6434301a241b8e5b6b2dbaa16b27fe43ffca35a86ec1a0d037b8917607ec6a1885815ab5e1ee21ffe05022160325f00dd80dee070b038681cde073a2dab81344917609bb43f62381d0b0806e92a6d81ba0b02d135ace5c2e7919568c5a062f03b1c1e360fa703f101e71b540860207bba1310672084be0a588cab47ff812c4b66a8664076383c6c1f4e07e207fda1e71b03c84b902d702d1c0ee887f463b85aa0829623ffcb6448eba078703e6c1f6e07f843cc34a5d097205ae02d601a000a20077043f823fa98e691bb60a588fff2c0f22d1cb6228514075301df00f8c0f9e4793a12e40b5c05102d5023b5d8e683e5e1ffe5b0e6d51078887ff96c2db5441f3a0a588fff2d5101d781f7407996d7f01f0914360fff2abc8d000b5ec1dc60a588fff216021bb01bf4340003b8a1440b540c7340c98afb490da286d4434301a300d240d2f068bc874ad7496b883b942c5ace1c12298580c97c0376037b81bf53eb20a58896a0585853391b5e924275f30584b1850deb68ce1a08829621e700f300f27079501e501d2e0eeb2c0f21a00168e05ac03c8b1810b5900ece458b59c18513113580988167e4376038a8929c1a4c0892913210c041931426f21b451c0e8704434301ba41bac06de070d8387e10ac1b451b4c8da7434301a241a2c0d4706af81b781b8e0d5e84570c4aa5890560b1a5056e05875997a14fc8dbaabc904785a3d81e829621442d4856a66c79539d5b37ec2fc83ab44d559ed0b5fa4075203a52f0fff07e721f580fd007e603c101faaccf414b1191c068025e20d69862625a036d4381faacdfc14b1173c8cab6d2c22f1c18b40c5b03170317819945a7066a5845b812d44727231103f7971380a2603fa21f115f7ec1d659f10774425c82c58b03c85ac02d703fbd0fe8c87d23278c4d98ca886de4343035689d5607c442890befd0e248e2646eb01bb00dd5609608028b9e6d1f23e3808220bba05df9480d0b5805ae07db21f6590fa46ed23278c4d98ca8c4c3076d21b790972068606ad13aac1ef6851227fd529342d6016b8b4484622076fa3b5c1dbcc87d23278c4d98ca886de4343035689d56076a428910b0125c042c04376038a80e80100824a707698245232ad09720b1627d0a28bc0a300519024a033181f348f97643e9193c626cc654436f21a181ab44eab03de21448858086ec06f7038680e7408ca4268813c508b03e370a269465865523ffc1ff60f9e07dd939d5942e07716cf3b60b9b3ac06d146d321a180d120daf036f0371c0ca286506cf48fb490c620a26065d231eecebc3ffc18ff6752b05cd9d62cec236bd0db286860344836fc0ca286506ced8ba35f69417392baa8c662f870a26b3a159d20f850a7b2abcb40083e122898858086ecb39f51ae07ff922ec5f541fb20ec56596858090d5216021bb01bdc0e2a072b0396a4a2d0b54699b3ff20f22bdcc9ead052c65e201f580fd007c803f303d281d5e599e44f583da91db684b91db4366550b93660e08e206340328a1b791b7c86e143430343c0d180d5a0358034d813f489fb4243262e508f4d35aa526d9956cb422c1c862c858a03f232ec44e3763f6168e599265e20f8f8296365fd13d6598a2cc601f22cc4cd2801daf6626888e1f5ab30484b91a5003d281ed4d981051334c8a5e20edb853d014fa551d2f100f0207d603e403d281f9e0eaf2cb4365c41db684b90296214405c2ec2460a58896a2cb505f7432608680028846eda308ae796732414b128cc068095d50401424523ffc08240826021f011040884088603a503a9c1d7c876103b203b28b22c8b472c9312f100a58875842d6016b80eb88e97475b21a000a2031364b3990af090fa06de4370a1a180d180d5a0358834d891964e7643a4212e4118c8deb46f721ba40dd80e172c9813aac0ea2851285cb052c429703a7d4448b3a1029c81d4509e08c7f02641941829622c1cb23c0758458b01d211d2e89eb91755914152c875a83a436461162c4bc40eb14bc42be58758a5e2160783ac416289d081d220a58d906475703bf80f0007e007e381f59a40685ae07953629c3ecc14b1b1fa8f0e078b01e05b03c85ae07753629c3c24122935ce48b81713163cd1256078c03c123badb1a7607a191d63c616bf4a5eb1d4075803f401fa80fcc52976c69caeaac6f83a5c0f3058e045a3962ac32868f2716efa1432c5c43cdac0f41229916858d32c68960a4b1aa52974773212e4144d629a19568664afdf0b47b1750b5fb03d092e03b1581e87ff81eb01f76052c434012f105c4c24d342880b780b0688b471112bed286552bea9a8be3ee0036c232e91a1e0dcb7dbf052c428858afac5b2a964a3352f1095d4994356efa1e7095c2bdcc0f234185032825f74418c64c20a5885ae07f323cd90a2106160a588b9e4655b60d1b070861206138332c0ccc066225e201fa1b0445832479b246400a20418507f3213a433a4584e453b0bea9aaee545f13200b25c975a0daf436c21b650db48686068781a241a2c06900697035281ab40d7e06d581b980d8206dc06e581aa00d70586c07c32b8311c2e870c4374837581bd606ea3391048942962173969be8b4e2c1eab93009ec5859424c82ddc0920974063922291cb07c8b7e05f9091e52cdc12294a6c86ec06eb9613d1bd686e906fb8385c4a6212622cf61eea8f9e0b9b45cd2b83016ee0f8642452d37d169c07f642e2012611bee86e906f585f583dd53a04296414b119548cba50a7814912aed60d51fec4bc4a52f4bc4b0614e7542b0582eac183608c77354a5db03c1faa1ffe07fc07fd81fe0afd83f3a1ffe0f9e43e903eaab2bc37b81bf45816161d607e160e0b16077334c6c79b414b119568fff2bf6218a819940ec7076503c6c1e3c07b007d381f880ffc0ffb6bf7a27ac35ce580942c415fc07ef5601509620a7b2bf8879c829635fc01fbcd7fd429f01e7112d40b0b84e357f44286014480f88879c6931122540fe885ba83c7052c43ce225a816170a5a9a961e720ee88b16025cc1cd829623ffcac8257d4428a01d481d4e0efa079f83e280f9c8f9f07d315f6913d6053628b513d3076b414b18c4a068027a603b599b1e3c9a0b9c8fff2be5a17600bb20ec603b203c680f1d4df60b9c8fff2be022eb8175e0ebf03b081e281e2e0ff768f8079a829621a000a588fff2b96227ac14ce57ad075f01e241f3c077143dc359650dd80dee06fd0d00067ce85a60802848a6ba795e29088204420443012581d3e87484463af73009720deb437b237b91bde86e906eb01bb01bb60e17039881ce00e140e3a11122397c699a0ad742b6214e414ee57666b2f0b9aabaf95e1909720766a2d5048a690221248124e0ef343b32f730144c22244376037b81c2c0e2a072b039681cbc10d1446522e69aee0d76a1104962e8655a88100b7c8a7f433882778b31432ad1cbc07401a6610d185cf213c509b209a60273217c05e5cd3c43b64122919568efb0493012500cc00cc6076ba3d99acb284b90376144e11bdc34cd56c6967b82b715d290ea80efb03d04863aba1212e41d1e0ecb03b603b3c0e900766a2dd573e264923bcd8d681d9a0802848a422081108110c0e9f43a4284091bd686f646f721ba41bac06ec070b81cc40e140e0a65d50401424523ffcae0e843e022081108110e074a074d81d581d7c881b051303a5d0a5885102b88b5b250dd80dee03910231c8c680748475b225aa470c1d699a9607484463a37ad1bdc86e9037601cc4aced5ab61ffe56542b7581e200f120f5707cf03ee8acb286ec06f7037e80a588fff2b7bb4c3645743ffc0fd8879947ff9352c0ee2b40007ffce77847b831fc9f7625a04185040142453598108cc046a0236024a81dde0eff020701248ad840f07451303bad0a588510064711c590c04193146d321a241a7411902b6303c298e680766425c95b250dd80dee10810ef38705038e81ccd220e0b740a9f0597ab7202b6415b8ad7e84b9ad6756b44804239f90dd20de706f583bad9a9607664465af73022755ac40ecccd4b1dd7052c59c895ab00b095a02699b5a1a0c0419314369236991a1e068906e70371c144c0cab6b4bb59d90dd806f406f7038a80e8010d14465a2dd86544113a1954d6864376038a81cac0e5e0868a2e69440805be45bf029fd0cd00a4f0291032e97b703bda173c8718071d059f90ad88be70aad2e260775ab7801e14cbad1ccea2898acec86ec03a0566d85cf238281c740e661a6682b5d0ad889bb42a934ce8655a38a81cbc10d145cd22dd8199e8ce7052b02e1c14fe878645a719efab2b91896b2c42e7919568621033e017f83104375eb214b442931c1df00f4007c6a52f04004244a3ffc0812040a043f021fc0e920ea603af332488c4a2e4320e9a18089e8c52f0668e0e9687335295829623ffc160e5631423301d241dde0efa077f81e251e2e078e058b01d9913d6531b1dd704014245214b119568fff29809568513d60a6729c495690ab5a0ebe07cf01dc50f7085890513155e409880a3b1a2608891ab5e34000376037b81c2c0e1a0715039bc0e745605023121128112e082b424c213480a5409e7453fa33ccabab57ea0802848a422c8116008c204984415b5798ab7e8474055392838200a12291956846242250225c105684984269156d513ce8e074382233cc0dd20dd60667a386c1c3e066e5b4b0ddf437821bc50dd20dd6037601cc40e080e161a668401c26e432ad08c489e759d0a33cc138d13760802848a45cf232ad0c420ccf532fa148019bc55b9144001261105684592adaa23f813ce8e07431021ba40bfc865209a4970619568621051f956e54ae48cde0c330401451f8225c51009fd60802852a022c81189089415be67e306ee6458c228858b01d201d9e076c074783b2c1dae077228c78ece87ff81f39162c3b5a0a588fff2aca214500ea40ea7079f81f39162c0680076b23c998c09367a0a588fff29c314e24a7160ff703af03af80f100f5707cf03ee80ee28589034001fb1a8be530d027c03ffc0f328a262abc8d000aaec919056b42fe486fd3134c6fdc303e72d43ffc09ac0a262a3001f09858086ec06f7037e81c1e0e16070d038a81cde073a03a01536c44c641850d2492ec45f54cbad03f8a36bd0db086da43430343c1a2c06a006b5835a80d820daa035c012290a588caa4655a13a4149e04d12a8a829bdaa6c8656033402939199e894b024c2147811d60a7f46798279d09e2846104dfa1310136cc30c6a6f07048200a1229173c8caa4655a3ffc0c420cba4673896592dc28ccf424c82d38147c049843dc34aa11fd6845902400337808c489e759f8aa2007c6e06204703b08a00bfc06e910ca082b8296232a919568fff028d0296814febf2307f5b53c819748ce72739a33780802848a45cf23ffc0c4207b8451d2131009d0a880024c826d908c204984703a279d090006e9031021ba00de54d260912848a4296232ad1ffe0668028e0333d0f708490467981310129609e744db2126108c20704447590c311bac4e89070f85018244a14b119548cab4301064c50da286d246d321a181a1e0689068f01ad01adc06c006d7837280d420d3a2a4ba146814b40a4f0268829fd13768e07437481ba00de407111a09952b50cd00616028e03368199e8c4f4248296d919e4057c057d0b58c50bc100509148b9e4655232ad1ffe0621065d2339c9ce68cde03dc228e909d0a880024c811841056849844f3a23f8a69018820a588a6f4291010050914852c45cf232a919568fff0310813a409a209bb5a0d0381d0e088a7f4374837580dd007111a098387ca8dc0cba4673814989ce6904b466f01264093087b8422c8a20013ce882b4310223f817f6285e09148caa47ff819587dbe42bf43f8a252c0f70849844758225c0a02ce8986190502a8b106e246e3a1a180d120daf06d3064c57d5410010a58d406428d02968a86286860685834dc1a9406aa06ab835680da206e6027b064c4830a1a4917d521b610db48d0f068b01a580d8206dc035c0f0c878702cec43272147018fc174044cf21008084c08e79771048a4655a3ffc0c4206b406b7036bc5f54860203dc213102cfc84de43760381d0e088dfa070b038681cde0e8e0374837581c360df2070f827bc4248a12f6744813a151000461044b84d6908ec8498426914aa10c72052a0685233cc4f3c10010914852c4655232ad1ffe53c24343034bc1a7c06b406b701ae40d800daf06e5029bd5f5485220523814900c040c0a0c98a32e9681486d246d32369d0da88668030b0fb7c0dd80d0f0344834580d180c4f46f7037e80e0407400365034e80d8c0d170667ae58520968b1703dc34aa1192e0c8f0335012648450067a0bf5012610818854e2567053d055f28feb42be059e8245214b119568fff069b835680d6206d106d5813d83262418517d52d37d0fe286d8436d22d381a1e0d1607f5a35a81b9606b80537ae5850a440a470292019202096a2024c09212640cd00bea030e01ee147188a3b03760d1301bf40702070d14aa1199e8498433d033cc08b204b044f3a23b80990830a162c0748a5e10fff07fd22c58773c17391ffe08b729bda17600bb20ec603b203c681ff4d1f01e6f0fff29ba23a6c0f400f5763020289a7a6c10010912d30c29b22102810fc087f075f9074d9a2c0c0f0c98a1b450d0c0d1b034944398200214b10b9c8fff299da15040a840a86054381df80f8c0fba43ef02028101e05d205d5016200d000fae429621e5112d4051022f521808144d4d1e105685fe086153434823a37e9a67e37ee5934900843a021d050dd80ddb07b3a399a270414b11ffe533143c503fdd97320588034003f69a3e61e6a0a588fff298ea1df00f108680077521440144c531e4823a37e91bf686ec06ed839982cfcb4cd214d8ef2a902c2c1a94b8934d0800852c44b5122e9326286d146d321b510d0c0689034601a481a740d17850105100f33052c47ff810f80e940756075f21d840b10068003ad3352c74bc10050914d2fb422082218144f0bca1ffe52f3428a03a980ef807a003e314a447cf54ba90d080a27a3dd0ecf03b603a3c1d960ee703b95297829623ffc1fee0ffa03af01e201eae07ce07dd0289ca568077144f594b1d14fc0c1a10d9086750dd8074012b681951194e8cab6733218d80e628ccf4374832181c0e04de610e09bb847b82d2a7fd4934d91748602a563052c452f8299814d41451610581b891b8e86e4434301a240d180d1e069781a200d3d3ce218344e7b1a0013e5459ec0cab5a0d0be9191c006544653a18d90eb437e81c5407400245214b119568fff03dc228ec14fe8522052b014a814de8ccf424c219a22bb54a4da5281f9a699b3d22a3e01e62a52087c868f80f278d7394949160e527a6941214300a58d2840288014380f24c50895c3068428f8527fa93ea1a10a3d80a27279cce68a3020eebc144d3452a4a652612931a29d814f4053e0683840211cfc8e7f43a021ba41bac06ec070381c240e6c070c06eb839981e56d23621873aeb85134e68830150e7853d812e4208e8f2b476da37dd1bf4c30e437481bb00c040e0706eb8399a91ad27ac29654825a3e0052c42881483c0fc8d240076da12e495383dea18dc0eda120100602287393a0d0a241efa0a58896a2919a29eca2b486ec06eb838281ccc461143011439c77c81efa8c22848a430111cd03262d0e707e521b451b4c86d443df216e80d0c06890346014481a3c06920697834e81a2e487408b703f2d9cd09008485321d090b880dde058581bf808c088bf424c212661575352c1db684b9a4170e6677c9197505134e83a903229eca3e23caea4083cae0c054722144d088a1ffe0fbb43eb347c079543b690972d3ea09148cab42d8816c80ee084b9058b143e5a33a2e5a0b111c8a161c51b5299d2c6ba2b5052c428851eca73429164823c1005173cd1d142a202a281f1c07dc07df83f180a58d1d6425c8411d1db48df744f581ba41c6e352f456b22c1c0c053cea0a58cda26118a27ac12d5451a0a58d1c743ea01fe80d0046042160a1808144c4b9f9cd1052c42e7232a9a2b251a9460f0307c1fe451ac03b9227ac12d41ae723020b6981fb48b0e0627a36bd1b6c868603460342c1a6e0d2a848306ec06ebbbdc8296212e40d013d320914852c4655b463d0b6205b228cc81a00a33607705f60343e51cb6a0ac699b052c44f5d0fb8296212c409722dcf43b822c1c0b1009eb07ebb0936531d45b835ce460428be2b6988582860228c19352ca1ce0f7e42894ce4829f04021a1ce074066a581bb085803dfaa2ea4e68433f04021858287404301340b8296214480d0042c167a601808a1ce1daa0a5889eb029b014ba8b3429ec0972104763140769a8ae81da57b985160453d918a0823d0b050c040a26998504b99e992f22446f14d7853f2e2d8245232ad125e0a2e028c014640fa20926024a01980198c052c68a283b5d13d6096a28a301f290b11446e161d096e09720b162890b1b001eccd1385a66a1cc51cce86e906ef037ac0ddc59eea25486e84375308a10dd20dd6029f01ca41cb6072c05cd22e6d1716d1280b7d167b4871cf4885cf21ba10ddc86e906ef038dc1cceb372a236856e05130a06d635414194944282e90b01f2a09148cab42d8816c80fb80ff307fb01f99181e19314368a1b491b4c8da7436a21a181a1e0689068b01a301a5e06de0359034e81b8e0d5e068b84640a1f050f903b83352ca1663f5e162d43b619548b4702d6016b81fd487f0447b831fc9cc4cf8f21198c9ea3922396d1cbc86e9037601ba27a441225a0cc8b470607864c5180c0c0a05a7016a0192e064a0368a1b491b4c8da7436a21a181a1e0689068b01a301a3c069206978357c1adc0dca06a581ac81b0e06d0069d0371c1abc0d1708c8013a4a0f650a04477011e808f0154902483428c72c250a9285901dd01db40edb43b72162242c412e4a05c423127a603f290fc88a2602c512e7da5dc2e790bc205e207eda1fa1853f1ffa0a588a5a051b15828200214b1a12e8a5a02832283d4abc099e4213090a8200212250a588caa47ff829bd0a480a47065d22e180920d08842370242950fae8be08008489427b08309133cc2b002130215c1214893b066da18900c44160a0912852c66a5845b8a0d43b726836029bd148e4e6e0248213d8093820c2615808bb82962296a833c100108f40478748b2e4d76e504004244a14b132628c0a0368a1b491b4c8da7436a21a181a1e0689068b01a301a5e0d3e06b7036381b6e06de06e501ac81b0e06d0069d035fc1b8e0d5e03630345c2320501d423d023dc08f0040c42c60124111b62f22420c940d814decfd0028e024fc164d3ece0a588caa452d01490140e17ea465d219a864f42e7919568bc7062d0316c0c5c0c5e02ee02ef80cbc066103fa23fbd0fd4877445ab02c5a05d410010912852c465523ffc121e8486441781031084c084a27fea29680a480a47065d2124108dc093b027b0830918fe0c8f05c30336d72c206240311108202c0c64c01f96ada61fad4fd02a030b1625cfcf618200212250a588caa4238812191a5e8698434ca1a181a1e0689069b81a801a9406b1036881b881a7e06b0035d0363c1b960d6f0a6c8e7a89fa68a5a02920291c9f5a0cba42482d3d416d60c6a1d04a2ca9106e2a6e0912852c67ce0caa8244a14b1195499314368a1b491b4c8686068781a241a5e0d6e036f01ac81a740dc70537a4038146c0cba4c9784908c98a1b491b4e8d0f068b01ac81abc04f69f5f0caa465d231ac18f6327a11ee0c7f21630471841d0e56072d039780e8008ca4465a40209eb6849104a30686a26ec648c85aa10081a668289a7b0c29bd201c1941451b032e985603a070921074043a0a1bb01bb60e661128167e8244a14b11954847127b7012191a5e8698434ca1a181a1e0689069b835280d6206b0035d0363c1b960d6f1cf513dc114b40524052390838197484905a7a831a816d6646672a415493283052c4655211c4090cc8ca4697a1a65146e06860344832e91ade0c7b9ebf19d20ce84f518296229189194900e8469048a424c214a012bc492914ff19d2216a86740699a0a261a0521bb01bdc0dfa97473baf9c930b16216233d190a19201e0802cf41173d040145cf240790dd80dd70705038e81cccd3a20dd80dd70705038e9fbf522e876d53cbc823c10010912c24d08b701181117ec2ae424e04101679c3ca922cc1005173c8fff0415012f012f4074e03bc01e881eac07ac47af01ec8103c041005dd817809daa860219a8012290a58868025e2064c51e9486d146d321b510d0c0689034601a481a740d172774216b80b58079047a7a46408e680768458b012e409b88e074382238290e0c86e906eb01bb01bbc0df7038c839f81c5e0dee072f01c78201008ca4465a2afc0ad48556457781130218017329c784e9a453d814f80f209190276f01da1420690bd09b94d4b239a045b80f4c8f4f454f816e81736c721600b4ec719a8014b1191c068025e203d298c5ccec8645a01da1162c0a269d35383d9d270b4719a8014b10d004bc418988d6981e9485ae02d601e411e9e87a9643e918e02ce6468f189b3130c9cb88768436f21a181ab44eab079f214488c4f3a8e080088f71bb5a11c008e2040c427b01099a6c4144829228e07470521ba40dd80df706f7038a89c5d189c0a588c8e034012f101e94ce929c9347160f4d04b91716a1e410ed086ec26a5838280f4cce678e2d0b9e4655a188419be0bdf0c330761974d07829cd104b91d9d04784373341a14ff08cb4465263195c8afd8e0dfca45946ef01d0967b499883dc4464272e43ffc97883f3a1956862106852333d262e1d1a0800848942370237c90da12420d0c356a191d39260c0426de173cb5341957052c45352ecd97472f2282002102a5e2c1001102c4bc40f030b4e1747048897d532eb40b082263164b8653c1b5e86d8618481a181a1e0d4a06dd01b880d4806c1036e48af8296338e109740e9a077701e841e8e07ae03d892f100d000f4a5d3f22c58707a876866a587908200214b10b9ccdcf440b825d812ee074c03bb03cfc1e8c0f5a07af81010101c0ba605d592f100d0007a466ffa18081e3e85101a0521bb01bf407400244a12291e74ce0c46e321b911a1e068c035901a7831588a4f029501e790930956624b90caa4655ab0a519ce0c3b223a85cb10f3c8522063d8282d972aacd91acd052c616203b3d13d60f1f4288025a88b4e85a805a70b69884448f4b45838b25c9bb68686034901ae40d800daf02a7018a10c52cdd046e321b911e748d0f0346035dc0d3c055c15fca2be80ae098be195686e2079d288910dd807401614032a9197496c80673972c961d8caaa6d1936949b8e4dc943b62d3207b3d2f1069923b6e0a5888b704f5814b10d004da744b5136a897880fcf075781e040fd20f8f26d7922e9326286d1436a21a180d180692068b845ba18bc2c1c6b1286ec25d20f899db441f844ac02c861f57079425e20f2b82a012f103eb415826cdc1005173c854405454d4d87c503e7c1f4d363e0a5884e926c421d481f140f8b07cf83e980d000f26621da27ac0a58851004b510b056f50993148988d6e8200212250a58cd5b440b02338119e0468024703bf80f140f1a020301a001dd4cce7028810b05858806020603064c51d96b40a4368a1b4913d6096a037601a181a1e48e446b70352c0d6406b602d402d380c94099e03c223c2d4184077a4527bbdb8200a14b1173ccd4742a00151015140eab07df83f188462868007953352c1db4a59f271d052c44f582c3812d5096a0a5885ce465533499175c0c1e060f83afc0d0042c403b9227ac0f34852c4288025a88582860221112b69868148b0707ed21bb0189ecc6d072f036bd1b6c868603460342c1a552536080084896632134510814087e043f83a599a3822751d1f052c44f593459160e0b0e24328759a0e9b08a9317c14b199c8079403401339513d64ce721112b698160e0796657090b050c0419315a0521b491b4c86ec068781a241bf40e2a0350834e826923a7a43c8a9ba4080084894245212414322894b04530222c0930ad66451f8212c14fe8522052b0a9744ad4cd44181f0b0685883b3a99484ce16162076c8244a12290a588caa4655a1a000a2042c14c98a18080da48da6468781a241b9c0d3a06e390b10681486ec06fd038a80e8007695c730124112960498451f829fd0a4532a60912848a4655232ad326286d246d32343c0d120dce069d0371c8588340a43b4a1bb01bf40e2a03a00e3980920894b024c228fc14fe8a4f052b01da9199eb90a67d1052c445b827ac12d40b0b0200217399922854102a102a18150e080a04078174817542cd062ac015ba432c14b18444ada62633288910dd80dfa0381038a81cbc0740212d8f7790a2006020c98b08a00da28da6436a21a180d12068c068f01a481a5e0d3a068b921d022dc0fd64230222fd855cbd940aad0f7e869ba34e90d0c0689034901a2022dd0a6a5b4c425b1ed7052c42e7232a90bb00c56062b818b01d8c05d4079ba1a000a2042c143010303c59fc42225a0530b100fdc8b07037603b9d1bf407020707838581c340e2a072d039780e7407400743827ac12d40f764200a1229173cc22825fd330687bfc84984295068d414fe8b9742700271c138c04de4703a1c110e0c86e906eb037780e6206f0039a01c7898360bcb42a902b590be885960423820ad10b6085e83ff09a698170400424c828fc14fe85220527829581f0ea47e45bf12f890d0c0d4a03588d138ba04100509148b9e5eff212610a541a35053fa5cb197180c3f04f3a5f6d08b40bff0415a2a9856b4122997bc89a625f9812610a5417612e590401424c828fc978e0a7f4415a1488149e0a56021203e1d48fc8b7e25f121a181a94099e2e810692036f10a698628327a0802848a45cf25ae509220a3f053fb2e2114ac2176123f32f1c1056bfe10269026ed1c0e87064374837780e62071e10df8bcb84c50226d8b943abd0ac12e1242c884e8437601c291c140dd604db21bd80e28046244ef8a7f8244b2ec4092084780485234bd4bcb18f20d3cbd2c434601b90a28c1b451b4c86860344836bc1b8e14515f55052c44f5c2098301340a82452232d2c648946953310085a0587408296227ae5c7cbbc12c6ad0020a588a6e09a4a5218a67432a919568ccf523f219a016fc494a161f08260c6c0c770ca5048a4655a14840ce507ce0914a120509e085d824c410010a5885ce47ff832380d000c0e259c212e812ec097703a603a6c0eec0eef079f81e801e8c07aa07aba3d681eb60f5f03d801010174c0bab25a3a12c40a74053c053d812e4208e8ecf478fa37dd0df88dfa46fda27ac161e08760288016a40dd20dd603760376c59ac2ac91669a381c0e180e6603840bba90d0c4a3f0371113a43cf414b11e3e851002d492cf513d617bc479d23b3d144d2b2696728f3a4bde214fa564d16f0767c32a91ffe4b174315032dc1d8c0764078d01e380fa807fa07ff03fe91e6e852c4288016a4249221cc585281b791b7e86e15db421a180d12068c025c8342c1a4e0d360773a2c3e163c14b10b9c8caa6583a3afc0f1405d005d3832bc0cb2079a4288016a495e630c144f58772a58183ffc0f32879895d5052c4288016a495e64af744f582c3c12d4087624d208b60324d0ad61d960e8f076b12bc98ea422de15b414b11ffe04f404f5829ac856c0771476b38cd829623cad95bc84b9074b03ba81e4c0ece44f5c2fc829621438952a69321e4e052c655ba27ac1e6c079c079512ae41dd60e9603c803a5c76d08ece43c8a289a5654100508b204b062168462a217229d814f40d070804239f91cfe87405ef401ba41bac06ec070381c240e6c070c06ebb3c085a392a6876743a581dd4079c074b83c981e6c0790077583ca895448b47254d03b39161e44bf43c8a143034988a3b2514ad1308044eda1161441d407672fa10144d26866396f7c2839a1dd2116ecf8a09149a144b3b8686824c412290a588cab652fa16c40b640eba078701ea81f6e0ff203fd01a0094fe07e6460701e610a58851002d48e82c67c41dc20a58c2c04376039780f3085102537929d00ee084b9058b05cc8296225a884e8ca6305a3c7248c98a45d40a58851008c81298c8e4885cc42d7012e40fe0c7340ee10b1602c401dc184b43f5e92ea1ae724d2128a50962053a029e0411d09720df7437e237e91bf686e906eb01bb01bb60e0703860375c1ccc0708251f81e040fd20fcf076da1e901f560f2b645d21809df243038946e8ecf478fa1344552409bf215633a18296217391954ca2b42ec032d81e3405d1065703b9d1e6e851092c149a724e249d882963270893924a1f47af81e91181c0f1f4288016a627ad27a80f0207e9076da3eac93f8ca160795b18482964100109129931464d01b451b4c86d4434301a240d180d1e0349034bc1a740d170795a4d2484b4116e0230222fd855c8916024e0b491109e242a0a58c9ed4c98a1b451b4c86d4434301a240d180d3a068b84d241e56851008b735408296316f10a203cae0b9c8caa4607127650bb00c56062b83c681dcec9a9064da1b791b7e95e7434301a2410dd080e934e052c64e5214400b522e7624e7912fc88821bf475b104004244a2338119e376c1d970eea861b05ce45d702ebc1f9e8c0e1d0f216a43cd41739116e49ba42eb02eb8175e0fcf615b079a8296326c91ebe07a4460703c7d0a2005a9619f05ce465532699181c49a842ec031581e34348d42d48f37a4d1ab2183ca41fa41f57268e840a3abe93421aeb1ed50c0e215b0cf89168e0b4b221523ba833e4c4351baea1bb07be037ee132001e595f54bd2c164b836bd0db086da43430343c1a2c0d2e03550355c1ab40d6b0368836ac1b7406e20360836a81b9606b8870f0e27471521ba40dd806e8039883829df2414b10ac042c04376037b81bf40e2a072b039681cbc0740082392514929c496347ad03d7c0d0124e235ce495d07bb493890e621b792484f4560b9c8bae075f81e280ee494ce46d7a36d90d0c068c0685834dc1a54134924a6879a851d944b82962144022dc37d1559e82d1c1fb485888549048a649f029fd89ba8528024c22dee474412291956851e051f0126121a924a609148cab4a25a14681476051e051f01261199e894b05c50339c91f2c91003b4a2c58858888ca44578232d0b9885ae02d60881190dec867457781ba90ddc86e906eb037781c0e0e37038d0399c699a056a44dda135055fc57d0080084894779124190814087e043f8b60c4c5e3a5a0f22852c4288025a81ece2df2612d11cd033e087b6614e816b96ec416b87a7457d091ea0769458b163283c8a14b112d4052c428810b64857e0f670c989074c1de4193108b73a6b858b10b110b9885ac44133b1a4c98a499c24351cd244ac39e90e7c86e906ed81cc618cd1ff87edc1310672084920914c2f142688256c13768a1749a28e0786b7235bd0d0c0689068581a6422dd0b320a5888f70523045cc2434100509148a3f21140126108b20462524082718105684d24281058931f3395874d715be09e105ce4655236695c44366e0a588b0e04b5425886ef0399da66cee997dac3ffc144c48a342589223c0ee2c8a507ff918443ccc3ffc0c0522621ffe48934301064c51b4c8689069d122380ee2934907ff81e658e6848390fe3052c44b54727829623ffc0f32c88e90d92d8568012c6a4376037b890dec867437721ba41bbc0e07071b8399c173cb4cd02b622b5d13768550699d119045a7034dd0d0c06de0328a194118f4063e2fa10b4e08b7089655e44b57929af0dee06fd486ba261040ca30907718200a12291194adef43bf08ca5813a1dfa42d8b7610a588ea603be01f1890b489eb2360212e476bc1e816ec521601e4eb76209148cab50620b761125e05140517014600fa207d4049301980905c867e029f029f80d08471f4c98a18081b4caded434481bb01a740dee08c8120dc1daec73407cba2a7c903615b21194a1df444b11b510dd20e3702b622a7c0aa11b2a0a58c814034011c7d3262860206d321a241a741190241083b5d09731b0e8e680f97454f8b4150ad88a7b071ba1c790dd20dde037401cc40e0ccfaa18340a271faf120191c6e8e3b438f21ba41bb60dde039881cf80e0c86260c050b060802c6c542b622b5d0dd2055107038b5fc415c14b1173c8cab47ff818380c22061206130309c1996066603b003c581eb607d007df03ff8176e05de065f019880ff8ae0b23eaa12c414fc0a7b025c8411d5c5a8ee6479b237dd0dd806e90390064241fcc85102393a18096f6c3cd9144c477b23d611c948f943f9a1c2e870c4374837580df8fdba8f908c1a8ed504014245214b10d00051002d41193c23204727077331e9962bc101c45cda2e690dd80b7a04af8375c0e300e36071d012618e520df74415a1ba41bd6ff160a58867e053b01a100a2046120200a3b995f0c858e02d40d6988c9e313108c8119518ee886ec06eb838281c4c0e46072701cf01634478d0415a1544112c0af3492ca1df8200210900818882f0243223b88f0207f64645023dc1f0c89a7142f0abb02d12322d134e09b6426207ba830111dbc1fccc77207732b7b50dd80dee108107ba8296225a80a211cd2153e190942b621c851bac1c728ed047588eb50401437421ba91bae86e906eb01bb01c6e071a168482b5d157e885b042fc7358200b1d34415c10050aa2056c438e21c791bac0dde039081c1815e6883f09bd048a639d238dd1c748e3b437481bb01bb60e57073b839785a12073e05cd2329d1716864644af0269e39ac100515ae885b042f8be941c3413ca0b5019314368a1b510d0c068c06978345c22dc0488423836199fdd822590efc14b10d0118e20b750772172c8a7e0b952d625b27044405858460a38b214500ea40efa03d083e2c1e4c852c42884639a387a1e001f1c42315a97a29f82718b8b60a58c7084286014400a1c07900793c2fba381a3b180f1c07b103ea46398245214b11956c6bd4517028bc0a300519075301df01df607a203e8824980cc00cc62376212c409720ed74793a27ae308d1ba0200414b18d8046e223718ed785a70d6986262225948b7444ba3090f27a361a14f858d486ec06f70877d11948896236a21ba41c0e0e1e17d10cdfe365410050dd007312362a20ad699a071e442d037780e0c26ee0df00e1e073b011d818ec14020dd0073159cb0a2613fd24359635414b113d632781daf0401429631a7513d646b0441381d991de684b91081237b90dd80a264449040145cf31a7c59e42d8f4376038281c740e661672a12f012f4097b079da1da16a068a77136d04b903b42e0b8200a2e798d1684bc04bd01de08d268a7e053d86561716cb63d0dd80e0a051309b68258812e40ed0c6380f2104016321211981e2e081f231d212e48d0410088cf70e7e43a021ba40dd80e3707330d336330d19a90e628732473321ba41bac06ec06f58381c1c6e071a0868b18c811968aef0513087396b542e79699a4661438f237780e0c0a2610e704d8826f42e790ad88ad742a802f2d0c020a2604dda38290dd80dee0868a2bbc465c10010912af4a02442ba70487c17391a6e8d3a434301a241b5e06de06d3019410ca28c660bf10d06c5db518e583a68b0b0747a12e56c9d1338747c34bd348e1a668c2c1d9a5ac50b060b50351a02d40c4c5da5416e8153e2bca19568e5e03a00f7b0868c3ca80f2042c1453d8411d0f22ab851bf506820683ad7e853f029ec8584b1aa168e35a618989186c8bde079c074bc6108296225a8269299434b39c4ca83a483bbc0a588eeb44b502c2de8a42d1c6b4c3131230521d248bde3bae8c008e9a075303aac1d2cc506453d8411d1beebbab1bf545ef079383ca80f2044cb453d8411d1bee8dfa46fda1ba40dd80ddb070383998699a431809bd0400512ca45b87694444b324b040042e723ffc0a80054102a102a18150e0eaa03ab01df81dfe0f4703e303edc1f748fbe03f102028101e45cc453d8411d0f288dfa43761173944483d9e1f5685a9899945c807d5b13310b521e528b788b4703ca214b112d43d2b4583816201f5c8f675ee60289961ec10050914852c6268225a88b4e846a023601d241dde0eff213a2c4c422dc3b4a225f8dc00160e0f0a43c12bdb0783c10010b9cc50642a0015040a840a860543817681d540f4704050203c0ba40baa2266215808a8a456d07bd314951954993342d601f692ce604f80288915d4197486e2434301ad01adc048a429630b010dd80dfa071501d0020100f67451d829fd0a4405280537a1261093228ea091286310328a36f91a1e0d8f17f391310248414088aacc56507d72b6990b5c05ac222b07da8244a14b1161c061610bfab3582dd20629422301b6909208d16052396cb858381621668432a9197486e2437221a180d1806de034f056cc0fb485ac16d303eb9161c0f6745130f72e181c14b11954865622919149918f60524032821b791b7e86e150b921a180d12068c069b81b880db20d362295210e85b4c0fae45870b9a0206a180d2b0f0489495c2243d127449621ef4c5090289450c8244a32a9326685ac03ed231e844321673032821b791b7c8686068781b241b1e0dae059f22ce908f20676024821899590430ba8444ada60583acd0829f0402185ee1d020800c4df2280a1024888c3abe89fe84ba89eb04005ad30c4c476d0a25948b70ed28897e17dd22258fcb87a305ef114f4053e0804239f90e8086e903760381c1ccc2a921e750caa4ba02df280c52c4e2065d24c34b2f432a90cac5f0a853659fa899d136e11ee8df21956a12785814455425d03d182f78853e080421d010e8286ec06ed8399a224c1e40899a8b0b83a7079489972560448b0a2689910f2b42d60f2f877583c7c897c44bf1e570b0b2c590b075c310489448b0227e16b42c3dd05c15800800852c42e7232a976d0b13102d603ca80f2299434797a88642ce6313649a481b791b7c8dbf43430343c0d120d4a03550355c1ab406b1036881b881a340d3f035201ac01b5c0d6f04df111c119ce0656063d0f7d488f60bb66242240d50c3c0a4b0c70a18992688045c0229022e80bd405e9020624b2108e4107a0800852c623a81e490a484476027b0561d689a8df20b9c8b9f08fda6ec9161c30ba0c6908ee149e42c0437601d0020105cb219548cba4334018c409ac445e03c9244945c8404f62231a14887b9662b20912852c4537a14190a3854121956c2c04376038a80e8010080667a14a4b174b3607bd4100176d0b5a61898889650b5c05ac08b70ed281fbe88f61b24840c8b3f2d3351284d28076d5074d62a48b0705878ce60747c14b10a20313102962144022febae21f1ec2c41dad040044030202c10f642b60a58c2052215a27ac181c3b6842d4bf059a643e278225023fc415d1098181c3b6842d482d3c797414b11954c31f077503a581e4c079a079b81a00181c37ee1db430c350b140796426b0f4b0592e264017d5236bd0db086d9436d21a181a1e0689068b034b81a9406aa06ab835681ad60d9f0368836ac1b7406e20360836a81b9606b821c3a1bb01bf407020715039780e8043e4452d814c0192c064c21f4832e9429e21d1467382df9640432ad0cd006160667b0e5466dc14b1877a079261e8a29787ea28c3e0655232ad87ac0cba43340333d0a530e3219ce2c8045bf084d1137cefe20a58c3cd0537a1468a25c12290a588caa4291029fd77b6963a0525812611974ac8c218f21858113c3c1551251812a1d190eb0877285228719052c4655232ad14de851a053fa2958199eac80433402df819748c7b43a30cab430e030ec429e981203340e585199e851a2c69052c42e7232ad14bc053221ca218701876214f45db260480cd03a2d4667a2d9d0a0c12250914c38b1f4a012410932049842950682c53fc12257ca2894e092db9f88244a14b11bae0e0a038701c401c4c0e360727039987d96435d21b901e4986528a5e02990fd457ca2891604a74221829621739173c85021df230d4d14bc3f515c22026d912fc0bde05e5a2fa8176c8c2b02a4017b10c6018124673beea864b10d6909881e460b9cbe9844db2179809900bb6552e05fa824530cd8867a0498437f237780e8443450274832ad7ea28a4e5f81a339cb16c12250a58c3381fa8a14980958095611253e008244a12640920c338028f3f038296229292cec171009000528218aa10051c0ca43046ef019101d160b46450ba444d090c14b1349809ef03c9307447ea28a5a1cb0a317c425e1e46181d0c6e0b88048020ff8b97a0e9816a5db44382d41050a6c3c8d082845fd0c3876dc1164258445b90908086b0218834394368424a72b10bfa83a83b3a091484e8575c846286a7a1a180dc4145106a7a691c354414b159a08fae452f04d25664c1e041f1ee9ae161f07520f248e97077590bd90dd90b021bf40740082384021baf50ba074fc134467428e17438621ba41bac0e0703990d3344ddc131014762e8c2cfd0b9e4463237ad1bdc86e9037601cc41c14167e5a6682638343a26ee0a588d0b4b420d0e822408bb8398a39991cce86e90376037781bd60dfa037716058200214b112d4225952d904888296227ac12d4deea0972d28611ee56aa0dd8b8b67bbaeda21baeef8e0a5886d14b4206d28685a345d0d0c068c036f01b511354303a0e7414b10d000c0e1c258bfb1d8cc1001085055260800c2a8091304f1444f030d835a044a609208448425401069db9412291956ae2d1baea16c45cdc1fa10b103f6e1ed685881ed53b0d173d0460445fa11181116b58219568cc7033210a418480425b1fbd040042963096c1fbcc27f452f8299814d4145161058371d0dc88689034601a200d3c116e74914272429622d1c0a2042744c98a1b450da88686034608935aa04c4c422dceab6847ebd144296218080a2019314368a1b515bda8686034601bb00d240d17071f81c8822dc04605aa0211100b5007f4454f912ca126909583262271b08b7383b8368a36990da88686034481a300d240d3a068bc24182962297c14cc0a6a0a28b082c1b8e86e4434481a300d10069e08b72b3d82c401fa983a888762101149b8296232a918fe2e42065d2149042e48a3643590631027b3b778200a2e790a880a8a03ee01f820f24169210bcb604349467e4200c1ba10ddc86e906ef0381c1ccf08465a1edd7a09128d3703550355c8408124209a4d05e1954865603188896c527432a90c69084a13de0c9e462fa12f8ca02d1185cf2873831a2137a0b9c8bcf05e709fb8aa3852c845341e5a0fac1d482e7232a90c202b6a181d074e137ce7e21a16f86a0da28da660fd86d485bb02e384278853809610686034481a300d240d3a068bc1f4a0f9149b89a4c1e793f20b978368a36990da88686034481a300d240d3a068b84d24211e08bf50f7811456924e9f03eb42e7919568c5a031701fa959f0858881770b9e4655a1844184c07e842c42fa69bd2871199f107749d3eba6b875f83b19373c14b1148c3e4014df05a9688f0b9e4655a18a818b40c5b031703178198e0ec7078d81ec01f4e07e203ff01770177c065e0330906d80fd48c0e1a50216a43ce41e71817488ee207d1069d1c6e8e3a437481bb01bdc406c424521244667413601197048a60b1105ed092241840200a12290c42101c43760375c1bec082b44832112411968deb437b237bd0dd20dd606ed838f80e140e6e072f82e691736c019059f812900c3205694423401182d436d88200a206820389a1603760375c0e300e4a1fbb3ff38245305d912b604ae0d928b9a8245212611bee86fc46fd21ba41bac06ec06f581ca41cb606fa06eb82e691736b33a0200a241910568b3f7ee3048a4296219f814ec0a7a029f01440827886e906f5838b81c8e0e5b04652232d6674095b20a5812610df88dd6037d01c4a099410050914894702248113009420b964415afdd80dd4855606eb015a50df40b3f120d06e806f9838381c2e0711071f0392c0e70412f20988befc241418840c4058820800848942452252c12b604ae046521bd91bdc8dd6037601c281c3e0721073703828821c8424047f823f81fde87c445a7056cd711806de43430342c1a6e040c48c80124111b6121a0802882b607db041c120e850a426d09ff831081681159c0adb207fa225815e6a12f0c350621030c8a200137ea016803610060c0440e8453d014f881e08e37471d21ba40dd806e8809d04016016901e4105686e85fb601ba41c3c14020802848a6069a124481a80ad7442f1036d0dd20deb072d82e6d128e232e1be61360048322cfc17348e5f46ed94c29faf8e3aa036010050914856c456ba2178818886e9072d82e69095c0b3f024c2241924ea1bf20802848a4374037dc0e32082b424c2feec084044525ee21c92816286e846eba1ba40dd80deb0465a58c9112e3dde080286212008229d814f4053e202a901b08110082b604c902811bd686e9070b81ce0604b00ba119488cb5812a1ba41bce0e1e1097844e8200b023c1194b025442d81ba40ad286f8070f02a7e044c1bd91bac0df2070f81c9059f004760a01040142452206880e88551044b015a511968deb4374837dc0e320e4b024c284c455fc10050c04056c421002118cfa418847f5a86f646eb01c281cdc061914400f778200a12291c6e871c471d21ba41bac06ec06fb81c900e540dee072f01261119488cb5812a257808400896041f02e590b3216fa091484912026238dd1c7486e90376037dc1bdc58160802c0260415b011c08b0232a1bd686f646f7a1ba41bac0ddb070b8392c1cae0738071781c901cbe40384475bf76a019a2de8172cbfe102d10b8b8200a18840aac0569442d81881fbac10050c040ad7442d8217c11949263137704490465a37ad0dec86e906eb038f80e140e1f07371006600b415b1108c137a16f40551056d93948310818640a0084014210813a07bbc12290a58901c4376038280e200e26038c038d81c740e4a0727028980d0005101fc00fe3c7fc084910d0b0fdd87fe684490465a37bd1bb60e5f05cda1290280410051056bfec04652232d10b6044c42910deb46f7a1ba41bb60e57072f82e6917368b7a02ab015a515762e2e0802848942452feb00fe8bfbc0415aff151bd68def43748376c1bee0e5f024c22e69129605c404af83fbd142c167303e2246400920b88c047b93928200a23291196b025442d81ba40ad28e5b170905569fd6a12291bd686f646f7a1ba41bac0ddb06fb81ca81cbe049845cd22e6d0b88fdd22b3e3dde0802bfa504652232d7f4c8aa67eef1678080304014245218841bd686f646f7a1ba41bac0ddb06fb8385c0e70072a072f812610c400b9a45cda171012bc095f1fba3f788200a1229169c05a807f7a1fd10b4285a2455d8171010568aa602cca6858107c40aa0802860202b622b5d137684de442f82118415cfdd4415c20f82ccc2ddcd15413484f3c100510340abf0997815a50aa216fa1bd60e5b2033048a43742375d0dd206ec06f5837e81194bb431197040142b622b5d0840b7860dd84072173c86e843772842d0dd20dde071b8399c44d6056c456ba154017fe2f2e5f5485840ca78edc41b5e86d8436ca1b697a582618164b81a181a1e0689068b035680da20d6a0360836a80d700a26029623ffc7df20a6f5f968fc910f328798025c8411d1d9c8dfa5f1501bb1d48c2d1c7daeae73140785ba47c543a765db58e8ac51d41e61f86410010912852c42e7232a95f52bee0065d218580a380cd6066d012410c9c85c0031f02cdc12b48bb6445501031153427b615dd0fff03ccaeda17bba0f2b5f420f8a87c4eb4c80f23079245278134414febbdb4713a1bb00dd20dd707053ece829623ffc0962053209a48fb5c7dbcb1d445a782d2c7dc2079803ccafa107d9aa486091285ce43240857509340936049b890991856d2f22b12f86218f4919a0c2cedda1ffe0799476721e601e568b160cba99c785a38b77c5f5231d40ca183ffc1f9c87f145ab8feb9a0989b69a6fa2d1df5bc17390c380c3b10a7a2ed93024061602f3015200bd8897e7d31048a4655a3ffc0b6205b203fc21dc10fcc8b16172d05ce47ff81e650f303ddd0795afa1033e4be97430e030ec429e8bb64c09019a00c2c05e602a4017b1745a897e05b38fa611c0e8e0a437481bb01cfc0e5e1090258e9667c45518a9c12257d28290f092104004244a253c129c04a602c1289280ac22a5c42ac88d3543268c2b0206213d90c90f6e60802848a453b029e80a7c100843410341c7c360e7e473fa1d010e8287424374837580dd80ddb06ef037f81c0e0709039b01c300e720dd7073301c200dfc3e3442e4016a41e4c0f371f1a82d3c7c4e8f2e42c50a01c67d4aa681f1b826fc13cc8461022c811600930882b4475094a8244a32a9092089371f23a19580c2c0cdb4324091bcc094173919548cba5676231ec48bc8c6748e104894296232a94b3a0490428e028d819748c7b48bd0b9e4310babb82d4be309f14216a41e4c0f3703cd0b71c269226181bf70423dd344e9114e36423e324605a91d9d0b071f10a402116143b3f44990b0a1126216100fc8b4bb1ef821db82d48eea869d04d25cf94f7fc1954afaa564b836bd0db086d952d881a181a1e068906a501b441b7406e2035201b700d5034f204d7a13617bce3b8b432b019091b4cd3108d7412291bf40e0f070d038a81cac0e5e039d0882024c42c2c4c3037ee0abe0e87dd34432ad32ac315e178222e690b784dbe0b520b4e1f97058a32eb040042e722fbc17e604cc0e37870580ac8883b0819058879c1052c5e97227ac14d6052e02988f4bc7a568b1602c401db90ed28772076583b581dce3dc9429f0402128d088921d9c8b4e02d403b7d1dbcbdba437421bb90dd20dde07038399c699a0a2651030a263a5b0a267b6f04c20bd90c3b31a10caa4655a88910dd80dfa0381038a81cbc074007438f6500ed4bd361ecc21b791b7c8686068781b880dcc0dcb1c85032e90cd006160667a312d170e061c05cba6048afd432a97b06bd371ea111da8200a122909a20a4f0b96229fd0c880a3f024c2120068ca8a17422d01c45105686e904c5178b8244a122919548fff1e9b0f4dc7a840cba4371237191b8e8686068781a241a3c0d3e036001b381b6e0d87036801a201b4c2c8c1eafa311c584c247e42e2012610932049042dc011e04b6c8afa511304004244a12290b9c8cab4625a185018560bb6463f0193918be0c6b532b8333d170e0b9745b382ddc0930894b0248211b80940888e02b8010310b02842915fd0cab4673830ec18f6247e4b962333d1896864e45c7014e0b20cb0a0655c32a919568daf434301b880dcc390a58530b077a5704d61e88bd2b9d1b0caa82452f4850dd80dfa072f01d00201022a805cd2b40113041005173c8dd7071d03998699a2e16056ba15b144c0855205532cdd88b73a04930c0dfb822dce9a2160e0b1602c40eebc1954bcb91e702f41d0cb8078a79bf04004244a14b1795286e8437721ba41bbc0e0707338f38d119e0468048f0201c080c09170765a99005f54b4cd06d7a1a180d540d570513026ed1dd484c804b50f399187c08a7593704d103bd2f1510614f34d1dacbb7179470fda776b3cd349a121dc91b5e8db6434301a301a160d37069504d24732cdf4a795286e8437721ba41bbc0e0707338edc47982bcc848b73a449a668289809bc8b9e50e702f2d13161da61d9cafaa530c036bd0d0c0d37035002899de6432a9196e0f1a0773a87310fdc86de46dfa1a180d120d0b069b8349c269237d248b70f379ddaa653c76e23c9f477b83b591e4c852c44b5045b9d3b410010912852c42e7232a94c80261817d52b25c1b5e86d8436d21a181a1e0d16069b81a801a9406aa06ab835681ad60d9f036881b880dcc06b0036081b701b9606b805130f13d119e0468040381018122e0ecb477522d380b50096a0785a1e1178c48c3e1ddc887540ef4bbe344df01bb031c2ba2446fd039780cac099f564602fcc2c14f1750c903c55428328df1e28c19390a588b4e02d4025a81e1687845e2a0ef7c3bd431ec18fc234d4291062b0a414ef301d9c8b4e02d40bf901dbe8ede5e0f2f0c8787839615676214680cd007694e96a889116ee06ec4241048942962f0e1148ee39e0a588caa4537a33581974a14f496304004244a14b10b9c8c3e0523029bd137c13440276227590818845604cd01241176c893f024f030ac15342bba0ed4bbdf461f0ef8d0dd8070207150efd4137cf0360912852c46552296814940a4b02482b0e465d414b10b9c8caa5e002f00814de934404eb23358133e8b9f18d705221c0a0a7f8244a14b11954864e5dfc2296814940a4b72b705ce49a20bf944eb412250a5889be1df68636914b40a36109804ec86552319c0c640cba57192638519ce0b7e044f238e92c184de8705039982cfcb4cd4b070a4f1deda1bb01c14ee9e0914852c46fd038a81cbc0740053fa58e80a3404984537a252c0b880a4e4673ac809d35a4d2422dc0791511221bb077881aeb0f2504894b5ca62b109320522052b0124148fca447045302df84ad414b1187c08a70523108a83b723c180f923a6b5bf7045b83cb414f820108e7e43a021ba40dd80e0706eb83999d934100119548b4e02d4091dc44cc34f704d7a136176ea3b8b432b018587728840202660261d0c848dc608008caa420621341107608361bd102bb90cd4193a08008caa50a7832e97702040c4268213040c780c6b0c9d040042e7232a908040428042b8261d0b048bd70675064e91be0cba82da11568200289e42e74ed1480448e342964342d1a2e86860346036bc0da8e676161637ee0abe2dbc9d3fa19f814ec0a7a029f040210d040d07073f239fd0e8087414374837580dd80ddb070381c241c6e0736038601c980e720dd7073301c20767a8b070585bb469d8d0eea82002bd280818b6196b3d3ae4768931b8303f2d7e768504a1342f2d0f0a752d280637005840fc905ce46552ec9518ac0c57065b83c680f620fc6064da36fd0dc08689068b0349c0db206be1d9403b9d694034a10fd3222f03f4ad3359f5410010912bb0b44670233c08d00469048f03bb81dfc078a73a9376d0a59052c4288025a859a6baf91d11a4a880c50862943430a8c40da26baa1314098b43fd052c42e7232a975e88c1e060f819700f5c0fbf0625a36bd0d0c0d0b069b8ebd913d6134903cd214b10a20116e6fa307725a5034bd82962eb8913d63ae41d728ebad688e07681549076987a503b6d1ed49923553421629403c5245d5d4100575ba2e7a08028b9e5d5a0eae075b28544054503b696940d3ea5afceb5a0a58851062ab3ad107672d2801e568b165a1f052c42880c4c47592917f1167871913db8831e75740edb5d6201f910b14c6e2173c86211a6f81ef9552434094268826fc09e28bf60c41167e5a66aeeb83d083e2c1dacb4a0697d052c5d5723c9912d405101cf3b7a89d53ba6b829621440626235405be881a19be5cea5c753e39581d3e83cad2922079642c42ce58200a2e790a880a8a054583ebd74f61eda0fad27d7138d8b89822dc2d7e1d4781e4544483cae0802852c45cf22a280a8c352f43da22e3c7504850e07bda1344098826da0ca0afa9063ba88a9a8639eb8cac375d9bf7108f87d7a16216c641b452a6286860228967f9d37a1a180d240daf045fae67508a254c61a1606d11be924b31ccece9504c3037fe020021739117e845104530b49074ae868606d7818a13444861c037222ed90d182760034f3a4582002342c1a6ee9160800852c467f829b828a2a18e037121b910d0c068c034901a78117e845104530d930206414b14e363a394537051450dc486e4434301a300d24069e567b0caa5c1da4d251a6e869e523501a180d180daf03721a1c86a38357cae6440e118548d62080084894223024fc117cb4ba04252d66861f09d7834901af00accb9f515972db7269305ce465523078183e078a03b9231391b5e86d946db257810d0c06890346021b81a6e0d7b0695077fc2b3414b10d006b3a0a58851c22a3052c4293017044ad41b791b7c8dbf43430343c0d120d0b069b836b81a4e06d9159e908c8296230f8149413b2080084605b8408bf82002349c1a7408bf42288103143ded932144ce78e1954a0fd03208cba86b72b769be1c45b929125146080084895bd222c1c7190b9d044670233c08d00469048f03bb81dfc078a078d0201c080c0917048d235682962e658737a8fa6076b23c9913d6116e443b0342d1a2e8f8f434301a300b100daf036a01f250d00e6760a58b9b844f5829ac1dcee55e0a5885ce46552e6ad18ac0c570773a3cdd22dc8d0b434301b780d00326e0a58b99c07672dfb8731a908f053704d251e568d3742c401a180f2c8daf449119480b9d39581cc6abf241db6858817f2076e82962173919548c1e060f81dc90f3489eb1857916e82962e55d13d6395803c803ca86fdc108f0795a16200f2c9af00296213a40d00048a4296289211b5e86da4343034581ad606b81a7b01e49149e39660537a1e45444886ec06fd038a82e588a7f4673828fc4454293a0a340a7f471521bb044481e460912852c4655229bd148e05240248232e90b6c882a6fdc45ba0a588eda03b403b390d00e546445210020a5885101ca28c4c422fe0edb42c401db969be076a4527862b03b4c14b109e809ea0297014c40ed2b8d508bf83b6d0b10222443b721bb01c540e5a072f01d0072448d2f434ca34d971180686034481a300ed486e2036c81b84149e06504328a5cb14df20ce73025279a4655232ad71e28686069b835680d6206e203730e41c0ca28dbe46878372c72140cba43340185819b68ccf45b382e5d5b28b33e19ce0c7b061daa5e86552e3fd0c640c67065d2640419ce2a5d42f904894655274b509ec0a3b0c562126442ec04905090211e00cd0181e504d0cba8244a34ac0dbc06504328a31f818f617d01c72a11e0092084993a5b0400465521219105e040c42130e364197497f617f0074b50932239e0b9c86300319054045db4342d0d1086860344836bc0dbc0dc71c662b9d99d743b6d0b10076e5c520caa8296232a9710e89eb0535814d80a620a67076b03b2c1db40768076723b9c0ee407695c4ea342d0d108d17434301a240d180d2b069781af00d9c0daf036f037281b8e06d41c5083b6d0b10076e53caa194518569ea60b9cafec0565a9e9ce32c9e69080084895c4601221121e847a023c0103111b60490469ba1a180dbc06504328a31f8c07434d90d1806e103282da90328c10010912b87744670233c123c078a078d03ba9463422e003c0a8b6d0b10069953170f068296217391954b8601c29a315818ae0ee7479ba25a80d00386a50558d0b9c3101fa50b1007ee5be92349d0d120dbf1937052c428837e382962173919548c1e060f81dc90f348c4e44b5036bd0d0c0d0b028837d182962e0b90a6820c4076723c986fdc1c796ffb0d0b468ba1a180d1806bc06d781b510c041001080284c804d382769105688ab48f10f4a42c407a6865529c6c706086860349036bc567a8629434f291a80c2c47661a6e06e26a8b05ce5c0283b581d9cb8120e3c8e0911a2e9c6f53b0318f82962e04c1db6858803b721a006b4c34df0d248243d0ed4865044770134418ee36a3451d8769939934078296229b82320a576469ba34e90d3c8686034481a301b5e0da603721a2282962df981e4c37ee0e3c8dff514dc2dc726930caa5bfa83cad0b10079655b38df4928a2d50e0b9ca799139902b2d08c08558089906928685a1a211a2e9c6f434301a240d180daf38f9052c44b50df0dbe2410016fb68d274344835ec0accaedb0953840c820021181117ea799422881af908188d16020d345d95268400836ca36d90d12068c034c834a9bdd4b6f8314412250db292eb0344812410d3295866f50dee21adc8d6f435c21a180d120d16068581a640d28090f5bbe848882e7232a96a808686068581b8828a21a491ad301945121e84885bbea525d0bd00669429304894655228acac0c1ba4723cd4a86f3cdde60b9c85f605f90892c314412250a588caa4515028ac1dee0f8b076b23c9913d6096a03400144014de8d6e46b7a1ae10d0c0689068b0342c0d32069408b7089650910b77d5ac4a2c38161e06ec03e4adce87c7c100108c088bf420d130e8200212250a58b76844670233c0f140f1a0765a3ba9463409eb04b5376b8587a9958296214406b4c121a0a58b7544533883101d9c8f3707950dd781e568b0f3c2f2c6b07150397821a28b9a4245232ad56c29108467d16528296217391954b72c462b0315c196c0fc602e8832b81dce8f3744f5825a86e82916e4685a1a180dbc327e6e72b589458702c3c0dd807ee43f4a375d6c84d5010d0c0d0b069b86789193e8dbe46dfa343c0d120dae06938acf4617414b10b9c8caa5b8723078183e0fbf03b921e6913d6096a1b8b8dc786e303f3e161e0c4e436ca57810d1212a72be32c706965116e443b0342d1f9e868616c9836bc1fb48b0e189d052c5b7383b391e5409eb03403707841ba7cc9b7c8c4c46e0007965b7e03cad161e6b3a161c280f166b0525db7d48a40699ab3fa2692acf66262108f0795ab64c0f2c8b0e17130db600ca08f2e506308aa11e5e86ec0bec038e81ccc34cd5c2d052c5b6aadb7913d6116e434421a241b8e145162630eda03b4ab66c1c140e66051daa92829621a005c4cb77e0a58b69b44f5829ac0a6c34b703b4a3b6809880a3b1b578daa80910890f446d0daf10d0c06de0328a317c0a028710497ca1bb014acad86080084894685834dc0818a7df0477811e81dbe849043b521264149ed422080284160415a13486d3e8d36434601b840ca2865053cd231f8c0dc293c142e8a7f486b87118244211c01dbc90be455104014296217391954b58b1b13a10586c9c0eda03400c4c45e9435a6076f28aa10dd80dd70713020ad6ce89190469ba34e90d3c8686034481a301b5e0db7036f036980dc80651432825f881974992a033a0bfa0635c1739195484884487a236c11dc365c469ba34e90d3c8686034481a301b5e0db7036f036980dc80651432825f8819749265433a2fe88244a12294fbe0490476fa252c08f0076a4527826ac142e864409bd0964824c414b112d4d92609128490458590408200212250a5886801ad30ba180910890f420d0236c6c508686069b81b44092084a8045da34991a4e869446952343c0d120d160346035a81b7e06b806db019450ca098b54bf10a3a8585b5408200214b16c3e8eda44b50d8640d0004e96c15052c5af5a25a86c3206801a99360b820021b451b4c86d4579121a180d12068c0349034bc1a740d170487ad81c206410016262040c5ad336048244a23bc6af212420910890f4477811e85d0c359e1afca1a180d240d2b1abc88e78244a14b119548d3706b581241127435794693a1a510d120d1606df81ae0b34c10010a5885ce465521a006262040c42120d6986bac9190469ba34e90d3c8686034481a301b5e06de06d301b90bf4c10050910890f4477023d811de047a076fa1da92fb00a4f0415a1225098c04d11add21b451b4c8686034481b781a7406504248231dc11bc0a17498b0ede82e722e796b3c0ede515421bb01c140e260733026dd142eb4cd05fb831dc1db698c243282bfb00bcc12af176d0d2f469b262c80d0c068c037081945306a604a0b9cb599469b262c80d18bfa6091285ce42442243d11bc08ef0248234dd0d0c06de096101941176c85f62319357b076d358896c7946f9ac003b795d9a35821aa10c5c476dcd5085e243b6e45508c6f0376039981cf641120a58896a6ae904004244a127011b6130e1177040145cf2d5810a880a8a05858d5010d0c0d0b069b81b8828a2354507d7ab63d0dd80e3a16ab81f592298d5566a64354205858d5010d0c0d0b069b81b8828a235451aa9a6a9945b09f96173c87e451480b63d207606ec073d8329d0ca88c6e05e5a18006a1a84c41ed50caa559ea9844a4bc12294c38b1aa080084894349034bc08c088bf42442243d0938041a0427812a0849431b80c6c96e2161608a7089c88bf8200a2e790a880a8a02b487d68200a2e790978097a04bd812f81ddc07a10208017800ed0879059a8014b10d0035196a31313122dd051e343d3512470f24be50dd2052a052b214784ffa518918be08da16ee06518aa989b7845b8d28069feb5071e95172514ff2103437603828144c52464204889a037b2422c4e5c1005173cb4f842a202a284b3e138e0fad0a26699534a9207b34df0f2d052c430b028dd09b491d42e741005173ca10343760375c1c140e3a07330d3340ad88ad75a71a211817ceb3760802b4d4026e2217c415cbea90b08194f06d7a84d50ca28686683315b3463fa261820021060a8742e79699a056c456ba1371154e06011797214e173d0b9a45bb136f9a5083da92d728a3b02620225d75ec36bd0db28686034481b440d50538e69423e3e69423f3e17ac2bba0b74bc120800841904170aee86eba1bb056c29108452b165982962173919548c1e060f819700fe4879a43402ed886d7a1b650d0c0689068581b440d50226629c70b1658d905ce465523ffc0ac03447431503158196e0ec603b203c680f1c07b103ea03f180ff40ffe07fd212e46914852c42880f3782002d1fd0cfc0651436f21b810d0c0d16068581af868dad1d60a5886800328a1b790dc08686068b0342c0d7c346f68dd0b0a176d815990818883a095c0f3798528f379a362492479bc100116142edb02b3210310a92345e0fdd048a453fa58e8093085c40961090f5565050682c53176834d0488820021b790d0c0d4a03588289809880a3b1a26040202d3e8a4f07c3a54210a0c842a133d0e7e43a021ba40dd80e075d75052c42e7232a968468c1e060f83afc0f1405d005d3832bc0cb234274535814d814ce0b0a03cd2d0ac08008c4b46d7a1b650d0c0689068581a641af696fe22fe8d0b4343036bd76cc14b1684885100f3530c10f350fff19f101d780f1007ce1a02814b10d00d03a31ec46321ffe84a218fc0c7b3025040145cf22638098cb63a080284c60262020ad08b0bef20a58a4d3428831d483760375c1c140e6667d50b0a0e3cb3bf8296213d014d605360533b3fd8245225bc096c126267ea856e07ff8ceb83ccc100508b009df0b19882b87ff81fb15e0c858667d904f0427089b686f7037e80e80997e1ffe28d90f3309bb541104de83340cba82452375d2b3886ec02489632825c8ceb5160e058a13738a96467340faf07ef03c180f4c07ca07ed83f5c0f92075a19dc229d814f4053e0683840211cfc8e7f43a021ba41bac06ec070381c240e6c070c06eb83dad500ea9a2080085ce4565a159962e28558041d2f23829621a00676631d442861e178296213d014d60a6703cb2cc7195bcce606734315217e503ebc1fbc07a603e503f6c1fae075a051333a08527940387b5ace7533e0baf21bdc1632487c88cb83a48bf28783c14b10adc333642860299c5d0e338f42880eeb951084de8fb4b37e85cf21ba10dd486ee4374837581bbc0e07070f01c481cce337f05e5a1350503826ee634e2e7a173c8cab59b9a332c0ec40bb702ef032380a58850e19b10f86829622e791956b36145e3817900cc80eca02ee02ef866ca868403ce2286ce90c14b10a1c07c44268af0882962cd2d0d040d0719aca3ab80fb8050e667704014245232ad669a0ccf59a7211040884bede143e14b20a5885100f2131af6371052c428807988245232ad668085b102d903aec1eac07dc02e62396d5ee0397e41880eea079303a5c16147b9628bc3dee0802842c119508cb4931949197438cc2c65c28466077d014b10d00052c599483bad63a884f40535b2b78775a14b10868117f468721a211a2eb131468781a240d1804f40535b314821a045fd1a1c8688468ba343c0d12068c03488361c1afe06d4056d012250b9c8b0a13a5b27e8200a122908240826022081108110c0887024b024b80ec40eca0232237ad0dec86e906eb0385c0e620e7e038501c841d3e8b9e4655acbb0199eb2e305e5a2958134c13c20b7806180af50b9e597182f2d134c04f04279214e54b0430bc1316273a0802848a429622e7963b284f40535814d865428544054583bf81f160f8e03ee01f801f8e110a0465a4e511bd68b7a02dd01ba40fb28df70380039f80930a2ad04a5814a808b204b0447703ca9656e8438021a045fd2124b2161a1704004244a17391614274b177521a180d200d7e06c301b4415b40bb653aea87410ab009570565a22b90d7c884f297d162f199f040145cf2ca5d0978097a03d103d58177605e018c218f985cf232ad6406327a430881848184c0c27033302edc21f607ba53fa21bb00e3008cb437b237580e14072104e7215e915e6898a02dd0aab85db29d7543a08957115d3278177432758200a122964e432ae32461008177c32638517028bc0a320cc607b32226811968deb437b21ba41bac06e8070b81ce00e14c8160802848a4ce90c0b8324619d00c7ca1bb01bae0e0a038c039982d8aae1c46f5a1bd90dd20dd606fb838381c2e0e3e06ff81c841cdc0adb19108c8a80b98b23e444b01130105684985812813480a54bef208028b9e4655a188415e4857a42f802f2d0c3489a6065d8c8b01056b141422c02d585f78852a17170554181185b08655a16f016f405ba11568333d14ac3214444b32178655a2268642685bc05bd016e8455a0ccf452b0c851144c452a0d0c08de44d9303a0b6104014245232ad15e485cc42bd21860199e8b8a024c228fc129484220595b14b9402aa004b3c4100509148b9e4655a16c40b640b66066703fcc1fec0f6f444d0232d1bd686f646f7237bd0dd20dd603760376c0dd00e0e070b81cc40e420e0a072f815e90b988c2f053b014f81796914a0d0424551134c082b45fb0138808b013ca63a68f0e07cd814b10d00317562ad048946552c72114540a2b028b03bdc0cb0c72a637040221e4cb1100a5931a4433f014f80d040d0718d62c7010ef8c5d608028b9e58d78c6c163708544054583bf98d2c12291cfc87424993a1ba41bbc0deb037f2efb98d7317587af2d7e878b03c6c8044c5395d163baa0c420af25782857884c705a3c26f42c28f6d4c5a962e6319c43be014b10d00313108bf8f2798cb21f801f8e2fa3088c84428465c2e79631a8bc618af02e6d0b7431781fcd068c030e14cf8200a2e7962fa84bc04bd01ec8177605e016c7a1bb01c140e6b03108524509b88a271837317658af02e6d0b7407f4429621a0174dcb3c970e414b10d00c4b6623ec4ee147e272e080085ce4585071e45f74276113788acb829621a0062ae316418b1aba2c7954c47d8a84c5855d161e4262bc0b9b42dd3159872da397d0dd20ddb06f7b02997458ba6c7974ba2c793c2c285d1031023c6318c209bd26e742c30759874b03ba816142e880e3ca7ab82260232d1bd686f64374837581c7c0e2f039082b6d89fc2e795f502bca173c8b7a02260bea09c7cba1c0a588f26034003ba9896c32a90ca286505135218c5115cc4ac0b9c8d17492894d085850ba6cdfa417391a168d17434301a301b5e06de036a019410ca297e202f411e58244a14b11954b0d64515028ac0a2c0752077b83cfc1f140f9f07d3019601f1e868002e722c2861dc30fe43430342c0da2310205db29cc9254406be580192c682e722e7c0ab02a311597040046af81af01b5e0db7036f015991596aedb03142194525441262057b815f84f0010320b9c8877021a010e022fe8d0b468721a215cec0686068781a241adc0daf036f0633c0d220d7f0ac0a18a50ca29b67056d017a13c04c3351dde07a003d503d6c1ebe07b0029621a00bde417391954b0ae42eb02eb81d7e078a02e802e9c195e065907e7a14b10d00228009a1236bd0db086d943430343c0d120d0b06dd01b700d320dbf08bf819412672194654be313a61548ec61373a2c28757c1739612285d8078d01fa508008489429621a0043989249036f21b852570868603460342c1a6e0d3608c80243d4fbe0fee45ab0ba747f3c14b1191c300107d581e040f9007e603f401fa81e94078203eb01a0060f807e4583f03f290b08194f5bbf0b5617d48fcb9829a163816ac05ba07e5ac168080299d20c91863e50b9886ec05bf0375c1ccc082b4b62a11601bd686e9070b8c1740f7c88f70ad9a31fc0dbc868606c581b24162e167a149e09ab178e2fbc844b01550272888cb46f5a1ba41c7c2b6e605c05b05811a17180b780b7a181f2225811968deb437b237b90dd20dd60376038f80e620721070502b6c144cbb7e607486e906f58bee0465c100509148cab4374037dc0e000e7e1812820ad09308ccf447f90938727a1ca10dd206ec06f702329119688960226010053414122a0802848a4655a6748324618f942e621bb00b880b8706eb81c60199e96c546f5a1bd90dd20dd606fb838f81bfe072107430126115b62e99422604e3d0844052112950e5b493a072e868b017a0ad1414b15fe08434021c0bfe45fd6040057e4040c82002205846342ff20785a2d585d361e1216142e88444b052c57f5814b10d00ba2e0adcbc1a0d000b0a590b06e122b905e80c4d08de05b58b2685f9099f8296229b8232094865f5504004244a1b891b8c8dc7437221a181a1e06890346034bc0d6406ae034f0121908e008de023885439092084f60213156682c32a5988bfa342d0d108d17434301a240d180daf06e381b517df413457dec2c296b0c293c285438381c2eb9a616141c795db7089a1ed5100853fd846482c209c6c44908daf436ca1a180d120d37034c81aa02320acda0b0889220b08889e155685f00af52f72321306ec5bdb0a274337044c21c30a9f17ca21ba11bae86ee437481bb01bbc0e370390038fc1cce15a9056d99098200a1884105696c5422c037ad1bdc86e903760385c0e700e3a04f32569431042e7919568bc60308830980f1807e847f3264250b5c0a9f02dd01c810e4286e906eb01ba00dec071c16f205698390a42205cdc1ba41bb606e806f796c582dd016b8153e0b2f493810d18200a2e791956af450c7ca333d0dd805bc06eb838281ccc082b4b62a116009a40deb437b21ba41bac0e0e070b838f80e422f4704df813c10a7209bb50e71330823804ae05e44bca6113406182b5b0a560200a2e7931f286ec06eb83998105696c5422c013481bd686f64374837581c1c0e170385013c113ce89bf461f8889111340bcb453b830bc131613a20b9c86514633018c4176c98f625650bb64368a36990d0c06890697834e895842e791956889a0dfda30bc0c300bcb4667a33e8187e279e5e202f065e1f056e05850bbdd4aec9c790565a2bdc0afc9dfe31f286ec4a790586564d089a0c35048a45cda4a091cb68e5f43748376c1bee0def04652232d115e46be144ebbca08008b0a116c071e42fa8159a31f286ec06eb838281ccc1a1b481d8a0884ddc34bc0d789d3e173c8cab462d031781eee98f94376028980e2084be173c889602630450499d42c280ab22b2e1614312e08008489431328a001b5e86d9434301a241a160d37034caebf8200212250a588a6e0a28a1b891b8e86e4434301a240d180d2f034401a780910ae9d121f21644376038281cccaa4a08b2ad96080084895753819450dbc86e1495c21a180d180470046f0342c1a6e0d36020621241232051c20800848943188319831ec11d5492884ac9231812414238023789014ba201614b77e09148cab42e621710170e0adb024c2333d271e852108b80aab93ef890f863d19e593f809cb974401941161498d61614692616149b9e1954ae72168d019452f8e0632065d263311b8e86e4434301a240d180d2f034401a793f6c15b80b0c26e754b321740ca3052c436f21b852d1c86860346012c81a160d36322909bf09e104894296232a90dbc8dbe46dfa1b850d0c0d0f034481a301a6e0d5a03588372c1ade0d3608c80b93019748524063d829bd146c0490423c012194abc141a0912852c4319028dc0c2c0cdb42db212d838f23778383416103acc10010912852c465521958146e100e45238124111cc0b6b0250262d926048836061509868296232a90dc4113042f9119044f5048a4655a37e81cbc104742d8816c82e541739195486de46dfa1a180d1206d1037101b644e1018a25c22990f0b62ab724d08469256efc648c80441005173c856c514f8ad785778b9b8b62a60a5342c44660a5885101e6d0a4f2b7b052c45cf232ad13d62dd843dd23b990c22061206138332c113404b910efa37ad0dec86e906eb0385c0e1409cf453d014e0147e10f713cd10a0089c842716f2c1130112c402a08028dd70705038e813768ad742b62217d0b5445b96d2410052b6008ca442d882b82d4019450c620c66429306de495c21a181a1645ba09148cab56e6216c40b642dcf16bd22e590a7cb67214fc0a7b16ce05ca96c9a29ec5b0a411e16f42e6e21421c721a6e8d3a434f21a180d12068c06d7836980dc8688e0da206e23445052c43400287c5b6e13495aad0d37469d21a790d0c068903460353c1b5e068806d301b9028a206284314a17392ac4957241fd05885b2709ef425f0489445fa410c08a0049056920410032624b8a58d6397a0dd80e2a072d039782210ab6145cd22e1d3f14b3c85b1e86ec071d2d5883a02d86926c882b89b086ee82b4a38dd1c7486e90376039f82010b3361beead0c1bf50692489ca1a180da264c610be26ee195687a207ab01ec9095c1229195685b102d903d581fe60ff607eba2e5d0b100e5b472f21ba40dd806e80398ad69855f8569871d2ce5869d245d0c98c10010818950b10f708ee12b52d5e208f1a2238df08a60228909286fba37e90dd206ec071b8375c1cccb396183415a2080085ce56978b4b408c088bf569d8229808a22d240a6c8b5090c381a2245db255000db2840c434481aa099dc10010c509c6f036ca10310d120836302b06e246e32371d0d0c0d0f03448351c1a9e0d4b03440369829b2acde0d24a5e54b9508bf4244a410c08a02d240a6c853a425c49040092104004244a36990da886890346034e81a2e04904820040c8368a36990da88686034481a301a5e0d3a068ba7ed8b328c9e829f040211cfc8740437481bb01c6eb0fa09148dfa072f08a585cdc16e8153e0b9b42b624e3072f42e1c0b8896e60b1022901666ab3c80dd80e3a59c705ba054f8b2e8655a34180d02333e261c242a1bae92de4376037e80e8022ad21a30caa46d7a1b650d0c06890371036fd10b42e79429c040145cf215b115ae855002a888aac5e5c15b115ae8552439b06891b9f07d8447ba214869ba5bfd0d0c5baa0a58851002d49299964d0fae8245237e9374437e81cbc074012e010d19652a18080a58879448c82259c1a6e869c469da1a790d0c0d0f068b01a301a3c06c0034881ab01b0e0d560372026f8111e0aeb4575218580c440b6710e42160116fc1b6745cba4b0d1cbc84c84187052c43ca2464112ce0d37434f21a180d180daf03722b6484df09d7961e81db159201e5219548d8646c3a1a181a1e0daf06e32c3b82962b1f41f568680590d048a47ff82df8170c8b9744a5933582d4814b10a200c0e448b08de05b50b268655a39780e8057ce0a588560058b01a000a202c7445a3816a058e01f6258deabc503ec264cc58d68aa258d207da42d6040790dd80e3a587d2bc1437121b910d0c068c069781a7858c01933338f0489562e012212892243e0912852c46552346c1a8e0d4f035a035b80d800daf036f021e9181e06284ad9819450ca08634033a0261c197497ec46e32343c1a9604d04275029bd1474849e4dd526262cfd2bb755ef2c38831428298314c16d866dcaf710ac004d61612a1b010d0c0d86037103d9d19548cab511221bb00e802b75065d219a0199e8a5631590f6755fda1a181a36087b560b0b0610d38869e468781a301b0e06e4570d048956078490911221bb01bf40e0f070d039780e74af960914894b04530889157f286ec06c5237e81c540d16024c21a88147e0a7f429102958149e247e47bd22df92cbc34dc1b0c04894245288910dd80dfa0707838681c540e5e039d0af940920894b04530126115fe8a3f05bf029fd14ac91fa0914849902230126115d4852a05b3a23085a38af681f5688760f29048942b0016b0326687da55e28af050dc48dc6437221a181a1e068c03600361c0d3c2bc60248222980b802bfe088c9baa0b68063115dca4d2c2c9432a919748c7a05bf88721167486c443448d96830b016d02ba4ad9c1ece945102962ae65168e2b9b42b0016b0326687da43ca2144056e0ab604343059cd1a5e06020487a23dc1ef484c4051d8293c09a20a7f4a2389b787d5a30395934ae4c1f56ab6b06070ad81291815920912ab70434301a480d8008bf423022298088c0490434e2343c1b0e2b84437622248245232a919568dfa071501d0056ea0cba433401858199e8574452b02d9c56cc29fe19548ce7032b091f916fc87220a588d3715b02143835d63dea0a5885100f2904c4051daadc9569848990a6828fc24c432a90c52a4553d19255f221104895566a12250a588caa4349234990d2886860687834581b0c06e2036081ae028a22b4702482111815d4893f02db029bd19748cef439104894296232a9114c26f0457fa185809580574466d0a6f820021225117e8460444581118abccaccc26c48998135eab2b09b1040042e721181443e21e6121da20d8173e261e0800890f4244210a8083810320800852c42e72abd10a820542054301df81f14080a0407815990d788d7a435f21a181a1e0d16069701b881a3e06c106cf01a680dc01451157b227ac14d60a670244a32a90ca0865143ca2243d0910aaf9065d231e818f6047e448b0223c53ae2baa195486160335057486552a990999c10010b9c8fff1531a12e812ec0977074d81dd81dde0f3f03d003d180f540f5747ad81ec0174c0bab02962aa181d9e89eb1544aac982688293c14fe8e27471521ba40dd8073107051048837121b910d0c068c034901a7808c088bf42231483888e8d2f829621a00557884b1029d014f0208e92f9037e23c7d1bac051003892ab082962a9f514ec0a7a080424be41cfe8dd603890aa281e3e896a0274813e05552171e4be101e7909a2aa8219548656030b05ba42dec130249632525c15cc11821954971e4b87aaa5c0ca08c77033a0285d11dc458e09128dbe495c2343c1274475a173c84c408aa01379136c8bcb426882f6d23e4a9ec296414b10a180a7b5505052c425c8aa010a18053e03402a7a829621a0054f2052c553d2144078fc5ef078fc29d814f40d070804239f91cfe87404374837580dd80e07038481cd80e180dd7140383ce908028b9e54400a500415c8298e0b43ffc54b2078803e727ff89210daf833c22df923f417390ab019e4449104894296232a909ac29c0477b8123012360658032d0a8d513d6a92a08c088bf444594bd829623c9910ec096a1522229a9512c10014e4286bc46bda1af90d0c0689068b0342c1a4e069a0894a1181121e888b261d052c55078a8800d00a8960b9c86bc46bda1af90d0c0689068b01b440db206e005db247f0314417394e4286bc4ca60d7b8acf0e1f8296217390d000f2648bfa14401a168d17434301a301b5e06de036a018a50c508650461595e88296213d014d60536053383c9953dc917f421a010e01a168d0e468ba1a181a1e068c068f01af00d800daf036f01a441b0e06d404570a0a50b9c854802b102ed90b9c865042fb289c94ea815991af486be4687834580d2c06c106cf01b700d3406e00244210010ca2a9d714ec230ac18ce0c66057721068473c49954e9c3ffc0b2016e20a9005490200217391ffe2721435e21af90d0c0d160685836181b3e06d1034d01031176c890f447b0213c170c892a0800848942962a64908cc08ce0467811a008d2074a077701df01dfc0f0e078b03c6c100e0406048b824681dd4a31a14ca83b2d097229a0427a029ac0a5c0a670779228991a5414b141da8c2b02a4018a50db2868906df814400ca0a0c64f11052c44f5821d917049f5c4ffea81f02962a62c0d00282d1d9d052c425c8a6111dd6917f538da14d946cc14b152ce85360a28a9c6c0dc48dc646e3a45fc0d0c0d0f034481af00d800daf06c383698080085ce4e0702ed90ab0061c0563a31390a920adf1406a21292f74289850f8858e14b12a0b43ce4a57d505a3a5e17ec26ee52b8a8d90f310704136d040145cf2a3641e540790079b0a4dd14ec0a7a0683840211cfc8e7f43a021ba41bac06ec070381c240e6c070c06eb8a01c5276280d420b020ad0f2284d2022c092e513768bf613cf04014212020ad51001e460b9ca90e46d7a1b610db28686068781a240da20dab0360836781b540d7b148f82b1d0a90054905db2a0350c38221803c926bac3c8c10010b9c8caa47ff81588109c05581406a2ed9105c04180615817b115dc866a02dc21265379410010a5885ce4655289210a5c053105338a1f851fc884e02ac0a035105e082e020c28b48200212250b9c8ac742a401524501a884a042581098512a289705db21b450da48da646d3a1a181a1e0689068b01b780d640d870365036ec1a740d5e0363019410ca28b17144e2a2694de4902e424c9b0b8296217391954917f421a010e01a168d0e43442345d4e368686068781a240d1804f4068f01af00d800daf03488361c1b8e06d41414a15200ac40bb6430e0312d0c2c0ae7056f832e94e568afe42e108ae944fa30ac0c2c0bb64368a36991b4e86860344834581abe0db7036f0371c1abc06504328a32e918d68c7b0c5c89f78625a2bdc0afc99e618968adf0b0118f6461d818c899a418704df24a1e0b9c8dc646e3a343c0d120d8706d302ed90c3825ee456f8c4b82d00fb68244a87e118760c4b46d7a1a181a6e06a0361504c409bd098a022504e89436852c820c09fb82962a1e550583a5e505a0f2e43ce01e601e540790079b02a3c0a588791543582b1d4e248a674f6f0400429622ab8109c280d420c0a0d90da286d246d32369d0d0c0d0f0344834581b5e06de06a58371c1abc28454804239fd0e808dd6037601c981c8c0aaf112422c681e5e8a6703282648d18ee0b8f02e485a08296232a93f5884f40533819410ca2a6f9031a018c4133c04f6065d262b12f849f9a0a5885ce54182299c38ca8c2b501d05ce4e55230ace32c14b122fea71b4533a8098563a17390ab00bb6461589ef115ee312e0802a563173d22503437052c434007da140542fdc28541bb01c2c0e6f07b322e790c4204c4027321865500e8bdf13f787048615a226863312d28200210f12a1610321e4e917f53a5a7958310887ec30cc188409e089e644d3062084c5011284e5c14b14f7a85360533a7f6898b8deb8245232ad145c0a2f14ff27b74e43167808c50e16129b228fc112e273e0dd8385a1bac0e1f425f090f53f504888268a37a82002122508dc08df24050a4f0f2527dc121f049842951a35824521244147e88c608008489447b11e8820021225091088de0a6512028200214b113d6271b084789f2c4e2427b542b322b2d0a9204290819052c4537051450dc486e4434301a300d2406bc034f0118115968446044590bb8e3ca7218244a30ac204090ae449f088f938285ce841b05ec93d624d251a6e8d3a434301a240d780daf06d32180930688bf8565a1560f18c18c031f4312e091285ce4655215990910854a054b817a417ac0c4b461d832e924a64afe35d61daa080085664565a20dca01417391a168688468ba1a180d12068c06d781b781b8e06d4032829be45db43c2d144c052c51ab23ba916ac07844288229493aa85ce8244a17391954a7611397a1a181a5e0d6e035c836bc0c528628430e030ec176c8da6436a21a240d180d3a06e38345c23200cba48bf81221121e866c0c5a8468424849d79431c8c2a3905117f4e6505ce53a589cbd0d0c0d2f035e09d3d22fe8d0e468ba343c0d180d87036a272c8200212210acc883a2d9505ce465522e7c4e768686035e036bc0dbc06514318017a017ac0c4b42b3230ec302645fe1a16117f1399235ed0d7c8689068b01b640dc08cc6080085664e2b8acb82e7236180da225ee176d05ce4685a34391a2e8686068781a300d800d87036a27138200217390acc8acb42a401525379c72090c2c0caa4344286e938de8689061b9e3292f7257882e7232a90d788d7b4e0b21a180d1206d1037101b640c528c2b030b1ae1835e235ed0d7c86860344834580da206e2036c81b800ca0a6f442e7232a90bec063c0f460c4b91988bb682aca6f18b5c879182ac10268655236180dc40cba42e1030ec2c0c2da857541264b5cc853424c410010912852c47ff810200812040a021f021f810fe0440048f81d241d340ea6075583ae80ebc876007638995913d6053602988299c1d3c8e8f425c828984d8ca6bf480429af8c91c3abd259622244376037b82c64a182119726bb42c501d654cc69a5a3246266305cf29a580eb298f9444d01bb011968e0a0733037ad0dec9a084374837581bee0e3e03a201c8415b626a0430c030bc34288bcb44e5115485cf232ad0af48af342de08ab40bdc0ccf45e5a2958889c17391954a6794623830ac0c2c267d434301b780ca0a68305db21b491b4c8d0f03448361c1b8e22320b030caa42ac018f00b008cba48eb8d8782e7236180da21c650b0105ce532c2187018762666533621a180da2181205db21945215c92c41b7d0caa436001b78215c0651433518f68981215d92024604a0b523a5a2cf688ca422c959c8245232ad199e972c4290014a84ae412624b04312e16ec71ea0a58a5f90340014b14c868b47132503abd0b580e96475ba1441113c28981d2ca6330747a7eb1201085c9324726304513098e474b41ac50d6486860687836bc0da40dc6344726330747a98d14c6465d6459e983e0b527d9e4c3044a64baaa5e34bd9262c1d5f20a90a590689036ca248931103a3d1d2c852c44b50986045f42e7945dc860c05f3856c89658840d0dd80a260b3f2263917741bb02210849112d5a55f8349234a90d0c068c036881b881b6c688e0c2c2440197520c75089a60383492349d1a549497434301a240d1806d106bd836d8e66c17394bf81c16031422b2d0db285f826cb05ce4e6f82fb8999c12c409720e8f445f21a491a548686034601b440dc40db63449061c02ac058082c504b2d0eb290ae42a401b0142fe868603711451861583a790eb2858a044d0232d1bd68def43748376c1cfc0e5f080404ca45cdc17390b1412cb43aca97310c2c062946d7a82a12c14853c4b04880e0d248d27469521a180d12068c036881aa01b6c55e2089420ae455a2e6a1596856642442243d107408560819255f09310bcb46430ccf8200215d10aec8837111f08f644b50daf436ca1a180d1206d1035421ee8245255c0452486ec0715039681cbc10d145cd21290170e88c6084c55261db48b160fad09be022b04ec8244a34dc0d400490423c095a8296232a90a5c0ceb42bb258c053fa1229195685210252131e8655a389d0e2c86e906ef039f80e600ccf45bd8b9b912a89bb82e7236bd0db086860687836180da206c102c021560176c8c2b215d052c453584641290c18a20802889710b221189131459e208028b9e473d21cf90dd20ddb03988382c137684de426902699128c11e0487c558c3b645970655c27c827b42e791ffe253947c701f701f7687e007e382ee8177e0c8e02e723ffc18f621354327292d44268a139122f22df846f20c6702d522ed90ac0246e426401ed14a7886ec03a00402123f418841c140e6b274525301297a92d479b412291bf40e1a024c214a808b2279a496a1e72091485ce4655a188449a48a76053d0945d0a320c7b0327284e4496a245e463382ed917d4246e426403d99497286ec070d01ce89f2414b1496824d34200210050912848a429621739173c8cab47ff8188418f621354327284d14272245e5232a2df80920a3790633827cc0b548bb64537a156017d4246e49a4824d8126e221802640103136ce041602c022b690a920aee430a0935d0b62077047b7a92e50dd80e16070d039780e740b9643100279d08c204580274220ad131606ee49b08bcb880421e450e8086ec49730fff0f330fff1250892d40f32848a42e7232ad18f6064e509a284e448bc8b7e063382ed917d4246e4264092ed0b620f6f45cba435525cc1e4548fe0b9e47050399831a226da0a589190123b829bd0912852c42e7231ec426a864e42d4084e409208a36027b031ad46c6963f45cf811e84cf4122919568fff0310828b8145e051907cf2125014fe8c7b109aa389d1c548716509a21ba40dd80dde05bf037a81c2e0738070501cc017348f2742d481f21162c21ce031021dc908d0112823141bb046f0852a2e59070e0388027bc4ffc22a84cf410582064173944cc09af4d0fa1001135e933b45030bb644cd01001141e85fa442b08fb869ba90dd0d0c0c2b2cbb0c3b436704004244a8df11416842a025502cd847dc100109ec237c4505a10a847dc37dd1bf486e9037624438200212250b9c8542054301df81876062846d7a1a181a6e0d8602482170857f410010912847c025421fd8703839e81ccc86261a5495184346030dc1b6c18a20800a0fe4abe05734268417391a6e8d3a434301a241b5e0da6344d0cab438021c050dd20dd607138396c1cfe0a7f487e0b9791db03c7c0f28214942e7232ad1e3e0e9603ca087783492218e061d818a11b5e86d8436ca1b691b6c8686068781a241a2c068c069b835281ab40d860368836ac0dcc0d3f035801b700d5006b80695062e4176ca3f54376038a81cbc074011bc22e5d199e852803390a7f8200212250a588caa4705018f04272064e424821264478e8cef11ef212d014de849e0230222f92af8084a057d8229c099c17ea1d9c848a4655a8f3c1e568b16112b02e6932ac0e5b4667a1ba4147c0df708088a7f829621560169e05fa4635a1320146c216513ef052c510da296814bc0a4b11cba2d3c163e0f2b425028ee81d9c8b1641dd0400444501031156e84520912848a42e7232ad16fc05c4078f83a580f280c3b0314236bd0d0c0d37036881b98176c863c110da84e40a440490424c812611bee86fe4374837781c4e074209b30ccf820023ffc18d685aa50f701560449485fa421404ce8995a37884b5090a8200a2e791bae0e0a071d0399817968552030602b59155c0abb02fd220ad0990098f1375052c4292050685278509831a064e8245232ad1bf40e5e03a00126126a22e5e0b9c8caa51b4840e00c528cba42f40875c371436bd0db286860344860481b7e193a0a5885ce463d814900a0c86b14343036bc0dbc062942f4064e836c2857866dc14b1465484f404f5029ac0a6c052e053388d28779435280d62099e14150eea4c93234bd0d328d36434301a240d1806b1036c81b84466604c4119a81de9149e04d10c56226d9201093171c0f05064c02a09f82e722e7c0b9c8caa4328219450bd01812433a0c4b85cf28c68463690085076a39f90e8085e6037481bb01c0e0e6605e5a455109883bca463283b645b814b20bcc22cd1182a6b9c45fe0781458b016201d968f064615818a50db28689034c814b11dd4896a0c932286d0c1c14b145fa86ec117701e050d00200b500f052c86fd039780e8022a80868a2e690f088b67115683c191856054c05932363928da363e08028b9e46eb838281c740e6605e5a56950c140ad742af01804105688461375052c477528b6d45b08a6a4537052c4485a14d0487434bd0d32869a434301a241a2c06d1036c81af90c0414b10a208aaa160e0eea429622c280f028680028801005173ca2b643760375c1c740e6605e5a18282b4a8ad74547015784528082b4553078486fd039780e8010d145cd28ab41e0c8b0e10818ecb824528a14655c1578415c4a8838a04b1a09148cab46fd039780e8010d145cd22dd816ee8a0e15740abb05e5a2a9c415c14b114dc1451437124998c9342e6916f44c6a18cc22820ca30e66073da2748245232ad0e628e66437481bb01cb60dfa03a00434517348b7a02de0435024c4448099e42658206432a90cb80ebf03c504d09290c46422852537212fe04c00206213305db42c58ce3c2e7944d62101432a22b5d0ad88bff02f90bcb869784868a768b9e82e7219410ca2863e26a504004433821bc206486390c2c720a223c830a44ba0f2e45a70fdf82d2016a0797c31fc64f411c0206414b112d4116e121f0b162715040145cf21350134e212217970b9e4263026390ff4345c8b742c2c76dc446c36cc18700ab0160a0c528628430b214f8200217391954854102a103e280fbc0fab4563a70590d788d7b435f21a180d120d16037101b640dc0591a19d432ea441229fe346a2e5e0a5889eb0af3a83d0314431e895d4252c24c4212c084c283e418c838e0c2c8526418c1942173c8e0a0733059f9439c63460800a0fe4abe02658a89c18a1257285f20b4857b218fc099b0bf50cba463d864e8200217390a840a8703ed23de90b480c7f0ad9a4cb459f4185866dc8458655c14a8346a0a7f45cba8454655c853c314432a9197486e250361a3c90d10bcb845fa701845f42e7917b405f109bd04894655232e91b8c86e4468781a300d42069e3615108f2915040042e7263942b120bb644d7a13610998638e0b9ca1b8507f255f0099804d842600bb682c488cb86cd2691c6cdc68b4200c87601f968b4f1fbf0b4b2b43111f0c9d0cf7199f20c10244a4b8908a8124242a432aa0c38055815fd09a6203f0aba179705ce46552315818ae193a080085ce465521508150c0f8a03ef01f8431f42bfa173c9170056b22f6c17b4640a2a44173a148e141a0800957c0206225fc26c42298a75c2dfd09a41ba10ddc86e906ef0381c1cf486560912852c4655234dc0dc406e60248232e9148e05c1369f040146ed0382c105689aa13770e0a0733218c853fa389d1c5486e9037601cc50c6c399d0c4c1bc821841a981acc68f609128d27069d213f90c58caa8705039ed0c4c1a21385c71be173c903b10518329d137686001797200c0ef50e9e444b8e8f8e6686298314a2bad25881b620b9c8caa436881b880dcc1218176d0cab45bd90e283190319d0a4c14b10dbc8dbf434301a241a6e0d6f09a48a6f82a8882b829623ffc13d616050ee3097e136d0dee070b038a808c489cb44ef0a7f86878dcb8244a32a9429e062846d7a1a181a6e06e2037301241427232ea0c50a134096c0daf8d8a8caa8306131c8655a39780e8010d4172f1bb2418f05560ad3062106f50385c0e7008b6031004f285c38b97870d04f0824824d24114c22fa19568e2a03a017278296214980b8419e218d4638a345c14b20c5086784a270daf82e205a1822b04908262028ec4ffc1241148e403a199e8e7e4374991a851d87b88376038a80e804d52147604c413fd098f1057085f157d0cab4715039780e800a7f486c0b9786f5a68210dd2073120770cfa171706720b7d04510b0505ce43712371d0d0c068906d7836982bd018a2173c86e8437721ba41bbc0e7a0733853b4653c2c5880f41624afbc39ec41648608194f157c135f04894296228dc201c8c6a05030291c13f488e609210400443702b2d0acc857e041b845e8ce90b9a820021225119c046902470201c080c0917048d0825907146924328414b10b9c8caa47752144034920651432828318418e98b20dd9217d80bf0063c0b75219a40c508686036c235f81b0c0d9f06878347c0d7406c14181202b1955063e063d1e3a8288052c885e89bb9052852c84538ecb8296232a91ffe0b86057f214402baa0ada4328a64990a9c066a04b50223c57742e791ccc0e7b05e5a329d17b6329a0dd21cc60d0c06de1937096a117d06860368955b861d9e8c82842296c50742e793436903b05f3065482962286c505414b114b60a5e324d052c450d814900c80141a0b9c8caa5014a815941201fdc3765052c428801438143e0a1e0d24832a940d486691036832e9186e1c160314236bd0db086d943430343c0d120d4a06bf036181b3e06d106d58363c0db8068e0635a156015969c6d021e22b6900ec1b890d0c0daf348505ce46552326d0bec05f8031e070580c508ac746d7a1b610d0c0d0f037101ae81b1e0cba430b0335c164e2a7a0a5885ce465522ed90da28da6434301a241a3c0692035c81af01b1c0daf036f0371c0c509edd429a080d53de0a036064da19d019748616066b82c9c08900a9e045f215f8563c80cc655432a94064866931f50caa464da19d019748616066b82c9cd6fc78e90cac7e320b9c862946d7a1b650d0c0689036881aa0176c852c4ff4a1440775432a9402886310324832e9186e05fa42672229c2c0417391ffe0c9b4af8017d80c780b8615fd0a3b1de51aeb1de505ce4655259443fd21e3a4673819582dc21f8c4951069240ca08651433a031ec0bd00c6705eb818a10ef492c6436c21b691a1e0d1606b5035180d701fb60765a62a80a588fff04b5981482e7232a9173e18b20dd9219582dd4868603480355c1b0c0d9f0fe5218580cd20cd70328a36f91b7e86e0468781a241a2c06ba06c781b640d7c0b27031422a7817dc2b1e0b9c8fff0314a1b610db28d0f034481a900d1c0dbf0328219450bf005f6031f02fc80c64133345c307ed510ec3baa0b0488ae4fd8a261c4d7414b10878925b0c11a2978961c12290a5885ce4655a7d9d145c0a2f028c83a980fa20a7f434001c511bac070a0fb487e69173e7e2e19549e3a432b07e313f1a1c820314a7191211e06d94dfa21a2418cc5afe3748173a3754173a19549f69092886ec90cac16ea4343034dc3ee68614030b019a40f94865147b321b81139e8d16044d01af81dae9349084786b98d2ac17390c5299db036ca1a241b7e065042fc04ccd211e6fd20a5885101e4f04004244a14b10b9c9ee5443f021fc08800e9a075583afc0ec00ec704030202c0d001f3c45cf87d040c5286d8436ca343c0d1206ba0360835ec1b7e1f3202e7232a9376486504328a19a80bf0063102bb1255865527cf43764866937471f320a59052c42e727cac3e5e0bb64368a1a181b5e06284f6ea14380ea09aeb1d3d052c4e2804b193de24a8a0a589f160a4b818a51b5e86d9434301a241b0c068e06df87c6d0a680510050f822f821e432a93c748650433a033a82c0c14b10b9c9ef74f8502ed90da286860349036bc117c8628429a1edd82e7217a4185405e80296232a93492162b064da19450a68050e045f26cd10d248c3b067501a181b0c16060a5885ce4f78217a03492065142880e96829621739176c86d143430346c1b5e06284f6ea1440143e10f20802852c45cf2785d0a880a8b07df81a00f6d45ba8c7b47350399873a20800852c4655269243d68861c02ac0705838de06284565a2b1d211e0daf436c276543bda841903430343c08188d7e06c301b441b5606e206d50372c084c1c99056d270140bf49bf4456f032e90c92053019b7052c42e7278c53d0615cb084783b693d2e062946d7a1b610db28686068781a241afc06d10371036a81af61c9905db22b1d37e88548028703ebd1ef6858a28bd052c465527a2d18761e3a428703ded28bc858a07d7a68f00c2c32ea382c06284ef6a2b1d1b5e8adf0343035f856d410010b9c856202ac82abc3c9c1c160e37818a10818917f0847836bd0db0882e0417810601db486860687834dc1afc0d8b036881b880dcc0d3f03608363c1b3c0daa02c602ed93cb28c2b02f403ebd0b28110a02c501f6521784e520a589c9902f626fd1302486490318014d014b605300da706788200214b118760af70f1c81031211e082e076d278e90a1c0f7b4d9f851790c52858a036c23ebd1a1e06c115d71b5b36cb0caa4685a1a21390486860344872bc1b8e32ea3c488c3b0f150173926668acb4e281b418557871910a589b3f4e6a01438db2c10010b9c9c160e37818a10acc8acb46d7a15640d0c040c436882a5c5db414b10b9c8caa4ef523078183e05d005d3832bc0cb20c4e4340036bd0db086d943430343c0d120d0b06dd01b701af60dbf027c1dfe8efd84008ef7015993bf02b2e269215e0441b84608200214b10ab20aaf020622a5818d60c9b4328a1438321445fc3cd41001158e84193627052c42e7232a938d206800e55273e13b8886e246e3a1a180d1206d606d7836dc0dbc0da6031427738176c9b5b42f4830a80bd0050e064da19d02c566cd20b9c8caa45cf8770c17dc05f6064da19a418d69c6d185d1d953b15052c450f076fd24a2423e0800848942962173919548a1e0dd925ba924a21bf44b74819580cd206860ac4857540ca28d3706ad01ac40c508dbe437022fb817de05f60687834580d4806b0035f02b1d0832040c44c30212c2bfe98b644f722398141e8a470921040042ac01870382c06284563a36bd083206860d89a35f8846c10010b9c8caa4eb38705838de062846d7a1b610db28686068781a241b1606d106c7836fc176c85e90615017a0158e8cba464da213818f61c830206220bc0b280fe603fa03d3c0f6c9aeb1eff0caa461b0744539fe040042e7232a9176c86d14369236990da88686068781a240d1806bc06c701b781b0e0d3a06bf8345c211e1d4642b1021380818882f0c7d232a90cd20cd716550400465522b1d08320a8f020622b680848084a0c7d21225195486680334872bd193695b3063b86c9115fe85c005bf0124109321d2903b401dd01dcc16b90ed3058a0e9107491292290bd2c6513270e909d1d887d90ce83e223ddd149e0a3b33b10cab4667a2958080297db467da1ba41d148deb06eb0232d0dd44c7e0800852c42e727400176c9cfe0368a572c0d0c117f0ac48423c0d781bf44563a287808326c2619548c2a31f505ce45db21b450d0c0db7036f1cea82e72714039a81ccc0e7402ed90da28686035e036bc1b6e06de0565a18a138728aaf395f05ce46552737c382c06284565a1b610db285f8383905ce465522fb80bec0c370565a32e90d7c8669068b01b8064dc1b891b8e8686034481af01b5e0da60d75062882e7232a939800acb435e21af9382c8686068b01b440dc01c8f176d040042e7272e1156c0bee0e0b071bc2938159a080085ce45db21b450da88686034601af01a2e71c60a588caa432b05ba90a1c6cfe3904062946d7a1b610db28686068781a241afc06d10371036a81af60dbf0e32245fc1e5c85ce46552722c158e8a8f054b0152815b40bb64d89a30dc0bec0cba43188c9b8200217390ac4084e02062106038ca8c660bd9059c0b190d0b434421a180d120daf0aaa062986e381b50d114148067341af11af69c16434301a240da206e2036c9a2282b322a58a014342d38641a220c2c0a8f0563a6d1ce0b4163835e81c0f0e2b1c6482ac0bb68200214b10b9c86800314a4ccd258c8daf43430342c0da2055805db22a5ca01414b10b9c8caa4e1601a00389485ce4615017a40bd005664d981c1685db21b451b4c8686034481af01b5e0db7036f0371c159686284e1ca19582dd4850e05579b3f8296232a9197498f6433a0287818d6326e0d0c068906d78371ce0841a241b8e63ea0b9c8caa4e0f23118186e05f605f702b2d0d7886be4343034580dc406e0364f1c1602ac0acb868781a240db80dbf064da62f0d9341af11af68686034481b880db214510c511b5237e90400461581520189c8ac7457b8213815d6882e08190400465521560158e8419020622128084c0582467505fa8465a37ad0dec86e906eb038f80e4256b60800852c42e7232a90d001bb145cf84944376486560b7485ba90d0c06aa06ab835ac1b0c0d9f0de8a2fb80bec065046df236fd0dc08d0f0344834580d7406d9035f018a5158e8616020c8a9e8200217390c5086d9436d21a241a2c0d7b06df81ae00ca085f8031f02fc818fc0ac7420c8103110941bb84244a26f813ae0a4e425605828244a14b11ffe0a6f42c12253c5c3447c4cf1c173919549b5b0db2a19582dc21ba705db263d82d761b460b9c92a20dd1217a03492194608008caa4314a47941b5e86d8436ca1b692b120686068781a241a2c069006a501aa81aae0d7e06c301b441ad406c106cf035ec1b7e06b80c9502b1d0ca0884e033a033a818f6040c44cf820b836e49b75057702b680b0298680244a22b9122c28ea09128fff049f85b88244a14b11ffe0a6f44df042d036ce0581456d22bb9126e16e20912894e115d05ce4655232e92dd48686036886048176c86514897903882e721b891b8e86860344836bc0dbc0da608d886298296229a8363e6bc2187619e209128fff02e10124109408b6e457b0aeb82e7232a917dc0c370563a523465d42ed922621af20b9c8caa4d9a02ed90da48da6468781a241b760dc703211b2782e7230a80bd012d719370caa435e21af90d0c0d16037101b8019748674193711801937066918d7139511950fde03d303f6c1ed69aeb1efd117f4685a1a211a2e8686034481a301b5e0dc7036a1a23830e030ecd7ac10010c508daf43430342c1b0c040c4425058082e0049084ad049082002173919548d1b035c836bc1b6e06de021e218a50c50884e0563a17a4153c861606358326d0ce805f60d1e0cba8d7386b390a58851003ce03cd80f2007914d262293cc56417390acc94a9159706800a59040042b326b65106e14880da30bb6461b8cba82e72159915968a9e45f7044c835cc10010b9c85664565a40c8106e0bb6423022fb81a5492cd0c511a55443706b210d0c0d3709a49ac4835e036bc2dd4103233c705ce465521b443568056646bda1af90d120d16036c81b800c5086504328a19d00bec604a080085ce4951020dc176c84604693a34a90d12068c06bd836d815968bee0c5104004244a14b10b9c8caa44b5021d834ba15e00314a18a1350a1a6f43430342c1ad606d10371052f1081889160d44217a424da0bb64565a30dc1af68cba45271617820024541109e45ae0b9c9a7a02b322b2d0bd20bee0936869952a500686035c8a9e835e235ed0d7c86860344834581a1614bc469381a682ab4118209128d1e0349034bc0d78046042442159909380ae70891040042e72342c0da2040c45db211e80bd245ae254e0566435e235ed0d0c06890a5e2349c82041739195495e70af0019450c5286284334817a0c7b414b10a20050e0f2506de46dfa1a180d1206d1037101b64d11c187031442e7919568612061384f284cf0a0f82e721b891b8e86860344836bc1b4c443609148b9e431082e2812bc172c04df96ce8287065084f3213c510b422da173c8cab462d018b82cc42ed9186e18a228a2062842e7232a918765702132e2eda32b0442209a82f2e342232ea2076137a19568cbb05bd939084ad8498824521284c64432ad324610e233b106160c530cab46f7a43bd1bb60672222b0a3b0f2306e806fb900a8200a2e791bd68dee437481bb00dd007310705026ed09bc898b04c502f2d135420ae1bae0e0a04dda137909a4596a09bc9263119705a905a58f2f851d8f6b86d7a1b650d0c068906df819450ca08a3b07b383db90c7c604a226436be31ec18a20a5885ce46552315818ae0c9f4340129e829621a002baa18a62cee0a7f4a64238ad08b00ddb31930e5b4808190f8396267351bac1baa1cae872c4374837581bd606fc2c0b101e49c5065580dd80dd70705039181c940e660655a659c33260ccf452b029fd0802848a45cf232ad2702051e024c243bc1bee86fc49bd0232d0dd20dd6058d8379c0e520e5b038602e6d1734867c0cce816f92d8a897a04bd84f18200a2e790b74044e440f020f80840083f02cca18e899d41005195699810a488643c173686720c83a2dec14fe8df743748379c1bd608ca4465a277c2b3a113a091485bc05cda396d1cbe86e906ed837dc1bde08ca4465a11648d7c1005173c8621053b01a0820108e7f4c91a375812f4097b02f001c300e724f9232c094910c87859ed17368deb481399078655a333d14ac0a7f451f843bc292259ee157e15aa0dd80e0a29230e7e43a121ba41bbc0deb072d81bf880cc17390dbc8dbf434301a240da206d90314a18a11856556e1fce85ae0fd30f2b42d70f2e847b8a0f8200214b1146e06320328a3279181e0c0a063f827b82bfe89fa420e098683ec216b87d5c64a02e7464947e5c31ec08f00c9e4243213e8283417392f8e8c0a06030bb68c118eea8bee816b87efc39f90e808742437481bb01bbc0deb06eb81bf8b02c381ca48c100108e209fb45952106054dc10012570890f4b472237ca254396d1cbe86e906ed837dc1bde5816153e05ba0af1048a4655a2dec0ce41677093105212f5f0caa4c7b2319c0ca286de434301b88187632ea1bdc1632422608cb82e7232a931d60cba43712371d0d0c0689036f036982bd019420b9c8caa461b819d0176c98ba0ca11589026004d884bf840c82da0cdb8296232a91aae06e2065d21878149613b20912852c48c8029bd148c0a4a04f70124108dc27ea13162f2e18f619e21a360daf08d7087a865521b440dc45fb61bde232a094415f611970401426f226ed107e402e173c862105e5a306d0e6286e91cd5052c450f0650888f86d18244a32a90a2c27ba0c6427ee0912852c4253121682e7234d92334868c02fb01b84328428ec09885a7e0b9c8caa463d019d019d40f0b4c2ba61ad0990188b434301ae41b1c06ce06d7836dc0c50862642f402ed918d686d246878352c133e88770c4682c990ae22a6e1ffe05720b73040142e722e791a940d7606bf036180da2099f45db221dc0bcc0c6602ae01e052fba0784458b040792fb006ec06f3038e81ccc0bcb455d04cbc10568481021822278267c160a30ce86860355026f8b61417391ffe0d1b06a7836380d9c0daf06db826b80c508626443d217a0158c0586092d0c6b82e723ffc149e183f43430346c1a9e0d8e0367036bc1b6e06284313217a0176c8c6b43692343c1a9604d004d7021e9158c058624b505ce436882ed918cc0784477925ae51476089705bb97ae82e7232a91a5e8699469b21a180d12068c036881b640dc217e50ca116c5437b244651bac0b7a02261642820021225119c08cf090d05841e0d06b10c09231ec283434bd1a6c86860346060490dc25e320d501362147429be291232ea0b9c8caa436881b88be4431ecbe8410010dbc86e1434301a301a940d360bfc099e82002173917e4050405db21b450da486860687834bc1a96099e4213090f8213010a8487c17390dc48dc7434301a240dbc0da60328a5ef832845f1c65d414b113d426ba2fa610020ca286504bf1032e90ce8063c08d8062682e7232a90cd206300af4062685ab016b07e5432ad1cfc07442ccd159342e212de880e2495cb3dc20e82444236c0940882e091105ce4655234e90d3c86890346036980dc81176176d05ce4328a194118ce063c176d052c4292031ec204458fe18ce0c7e176d040042e7212e812ec097703a601dd81e8c0f5a0b9421264144c178a2f410b7b19cd0401453fa5cb10e288e2b4376037581bb60dd706ff837bc12948462447516788244a32a90a3c0f3a426205a7d149e16c843cf21a180dbc0650463d832e91b8c86e4468781a300d64069e2e7b0c7b0ca10e07136d0caa4334014782efa8cd60328a3ce90dbc86860ba001e7909880a4f2d3f052c45cf232ad2e78175003cf25d542eba8686069b846402ec00a6f4291029fd1c4e84d10374838381c2e0731073f0333d2d3e84c404c7026fc17968c3f09e30d6f4344836fcbae41b780ca28f3a462f818c40988050144758f4e8655a387925f286e9029494678ba021a180dbc16ea4328a56cc160e0f3a462f818c40f5084c407a722ddc16ac08eb26330489469b81ac42acc12420a588cab44f583ce91d9e8897026205a7d14ac0ccf473f21ba41c0e070904e5a276c4db432ad1c5407400b320a7f851316ba8667a295c53fc12291c4e87164374837781bee073026370caa465d21b891b8c86e443430343c0d180d2f036f01ac80d3c0651432824640b73414b1195496ff08c805b710d0c06e2065d25b8414de8d6f435c21a241a2c0dbf036d16c48655234dd0d3c86860346036bc0dbc06e408ee062886552317c0cd20629436ca3ce90d120a3b026201a640a0288da0911166119550caa43360335894fc122525e0090f424825598978c32a919d60cee0328244bc314412250a588caa4697835b81b5e06de0487a29bd0c50865042548281c0ce85a2613cc84f045ff0620835c0a6f869784a7424441488149e163f0f3d16be08030650433a062886552355c0dc457ee1b7e1946119488cb422c131f895c8628879d21229173c8cab451d813102d3e852a052b0293c09308df746fd21bf90dd206ec06ef0381c1c3c070e073301d0822a809ef0667a2f2d0c7027fe173c8a7f497c8389d1c5486e903760386c0e620e0a04db2455009bc84d105e5a27bc17b627fe091286de495c21a1808dc54260a588caa465d21b891b8c86860687835b80d6c0a4e14df0692117f0b9e470503998999410051194959f022c082b82950116414fe95ac11950caa469ba1a790d0c068c036f01b900ca28650431896658537a194119d6293a19f6333e18f432ea0a40333e147604c409cd0daf036f018a50cd219461b5e18a60e80135121a3098a1057048a43742375d0dd206ec071384345094829fe19548d4f435421aa50d0c0689068b01b880db206e00314218a50ca28650433a118086ff894a830a0317c673432a90d6206e20505a31ec65d41229195684a4029084dbc5cbc1bb06fd4295853fc26284db412291bdc0dfa26d30a56051d8a7f851f0ccf8b0a161d865522abc158e86bc46bda1a180d1206e2036c832e9187618a20802842e021609e78296232a90ca295d506dfa18a50d12066c06b78a6f8244a14b114b609560328a57541b7c8dbf4314a343c0d120616068f8349c089022fa0802848a44652232d08b0045926b9052c450f018c8146e13f22bf232ea16ce336e0a58861e212b089a11970def49960b9b851d8f3a8667a2dd85cbc35ec2b3417390b288c9b42a5112e836ca57550d120c7a26c905f6176d0400436f236fd0dc08686034483458ade410011b5e86d946db21a180d12068c0685834dc1af60d2a2b710caa46d7a1b650d0c06890371036fc225a32ea085022fe130c27ee0b9c8d0b468ba1a180d1806bc06d781b50158e862942f48bb6865d240e0aadc1348415c1344278c342c1a6e0d27035f01031211e13490565a10a445fc14b10a1c0c7f0ca1089602bd24964465c2b6c2bd438ad1bb637be18fe2cfa173c856c4ad282f685e5c2e790ad285fc0ad906e00ca30fca42d20fcb822508cb86eb0704841f89b6824521ba11bae86e90376037ac1bf408cb444b84988245232ad1bae92de437602e1c1bf407400868a4d4424c410010872543e0ca086de4343035680d6204f6141704894296232a91454068014df04004219010d8206452602064173929b204d84a4ba18a1135e85ea05f78bb6871ba38e91c7686e903760376c0e620e7e072f01cf8a79414b108f00a4714150b0f1f570d37469d21a180d120d4f06d30536426c418705db4100109129040024e0103108f4242a1b8e51461c0e8e0a4705a1ba40dd80ddb073f0397821a2873e2a0705ce45f5899e834921a510d0c0d16037101ae028a229be0b9c8d0b43442345d0d0c068903460353c1b5e0dc7036a0136128a20bb642f50629820021b450da88686034601a481a2e04604445840c8200217392a3004604445810311a168688468ba1a180d12068c06d78371c0da81451221b05ce43492525d0d0c0c2b2297040c426c220d823041284465c21a8206410010818887a4685a1a1868dc34dc2484173919548c5703160a0b847d049089b70b9a827b0a0a820021b491b4e86d44687834580d1806b206af0345c081884f6023d0a0a847b011e83e042e7916be0b9b45cd24db90c100c161797148412b50b0a1db70d37469d21a180d120d4f0344026bd080085ce426504224176c933b0819090f4244211e4a12c17390c085216091286d146d321a180d120d2f069d14c1834601b505db4173919548c1e060f8c4f823802a58a14429fd1c4e8e2b43748376c26c00def1197049048c8011e4487c5098487c1144206412250b9c8d0b069b81b440dc404904a288529d1a4e8d2a4a4ba1a240d180d7b06db015991596862842f482fb85db410010912912942302227c0950040c441b810680acc916512170a96081905ce46058301c5db4227c24841a491a548686034601b881b6c51a608028b9e425e025e84db447c835e41af10d0c34de114c22fe2120371e0d0c069208c112b91a6f0606176d0d0f0d4308a6092107b907bb03a781de404004244a32a91a160d3703710103122dc04904a28832e9113e0616096708bf8477890f82c202c2c3b741a181a1e06e2036c05144314c1bb03a0439f8667c2d7c795c37cc0e2209060a13040145cf212f0097c27fa08028b9e47ff82f281f1c0fbb43f003f1c08220bba05df84ff90d08511a0a588caa467f107b834306e684dda1ba4703c293c53fc23bc2064237808f21242217a38aa0914940e0a11a293c2878049849a8238ad1bb60def27230cab46fba1bf10dfc86e906eb037781c4e06fa038901d0814fe8a3e0667a321c2854090602688a1785ad137a846f048882b3245942444345834d423d808e0424a09148cab4465237ad1bde86e906ed837dc1cae0e7e07158397c0930851e053fa14a4199e8b7b05cda173116b42e2e0a501401053fa28ec08b208ca46f5a1ba41c1c0e1704df8134427841564206438ad1bb60def26d1048a49f1a29d80d041008473f239fd0e8287424374837581bb60dde06f581c300e720708037f02329119693e8022c849883108225c137e04d1031004f18245232ad0c420a4f026884efd0922051e053fa389d1c548e2b438b24e290dd206ec06ed837781c1c0e17072b838281cd60def0398026ed136c88cb460da1310128e05ac04df8173109e2867c1717048a49db029fd1c4e8e2b43748376c1bee0def26d313ac422c823291bd68dee437481bb01c1c0e1707051159824521884093093a146fba4de90dd205ac0703839a8183626ee0914849846fba1bf10dd20dd6070381be80e2409b64483013f8284c4cb06f7c232d24b22bca11bc121a26c6232e1716173208982bca203c856943760e3a89a808ca8713a38ad0e2c86e906ed837781bee0def0398101982452124408b208ca46f7a43bd1bb64d9e19568df7437f21ba41bbc0e27072d81d0814fe8b9a451f02e1c667c32ad0ca88ca74338033d8667c126108b2232a1c560a3e14ff068906df8650844b87b484c70bcb86ef0e678200a12290dd00df70415a112424c410050dd40e1f0415a20fc107c27fa14fe8529199f0c66176d0b7b199f048a422c8293c0930851e14ff06c8434486c28244a14b109680966092106e90e230400492e84ec82e7232a9183c0c1f0c4d0b0642c20ada86330594826084d888aa0bcb82002243d0910926f26510b77093104f624a911100c5304de48aa018305e5c16b8154c15a6205e1b7a1bb6397e0a50048009610b7a2233126508190401473f21d010dd206ec06f58375c1196889610570b9b48518ccf83050bcb85cd2171024c44345217e14060dd239fa0e248e2646eb01bb01cfe10d1480402ddc8844213c206432a90dbc8dbe495c21a181a1e08de037101ae819748616153d0caa4328a1b791b7c8686068781b881b960cdb19750e1e470fa1ba41bac0df7073f01c50208e495a08f24b5e1a5e0db702442237808dc31ae091286d946db21a240d18069906950122109381182080090a0081906ec06fd104783742375d0dd206ec072d81d0081e447c865d432a91974864246e32343c6ddc19450bd88dbe46878daa8966062983460db688aa8db687ff83abd162c1d7a091291ad0921056648878629868786c1861f09d6869581b78236619460a588fff0473a2dbc146e336e215032ea0d0c36be0dbc86e1434301a301a6e0d362561118c08cd0464024441b791b7e86860344834dc246806d9090a86268200220e8106e04884891846082e722f580bd2065148978629835c81b78153c85910ca304004244a45410acc887f06bd235ed0d7c8d0f0344834581a3e0d27034d011810910849c020d04488328217e90dbc86861b5704c6108f04014868a1bb01bae082b444b0232d1bd68def43748376c1cfc0e5f219f0dd60df506e906eb038f80e4244ae0dd8392a08f408f60c85040042e722ad810ac0bb64487a1b450d0c34be08e008df18d710bd1bdd0400441d020ec152c09f718d7042813ad0499092106aa137d05b9164d10d90ded0478092106ec1baf100814ff0a9e158f0a0a0c85093b19b7067819750caa4685a1a210d0c0689036f048011b8e460e0b9c8caa462b03c680ca2917f436f21a18685c1739246e85f6032821b790dc286860346034dc1a6c48d62318119a08c8090f86552342c1a6e06e2037304640242a119a02442460d0912852c4655236f91b7e86e0468781a241a2c06ba06b781af8234204904254812a814de866c065d218f033c412a4537c1001091285ce45f7017d80ca08dbe437021b851a1e0d16034601ae80d7c0d36056521221107411a10206223bc248417391b5e06de0313217d832841739195491f10313217d8186e0650465d21b790d0c1b8a19548daf436ca1a180d1206e206df832e90c78194208188479046d849086552342d0d1086860344836bc0dbc0dc70313219410ce832ea0d3c8cba434606e486878dc686b50a3a8200212250a5885ce465522ed90da28da6436a21a180d12068c0697835b80d7206bc06db81b781a740d170328a464022fe090f424424684092084a90477829bd08188cd604fb011c0635c319818ce239e0ca285e8176d044c09310c3e233705ce4655234dd1a74869e434301a240d180daf036f036980dc845f2080088db046f01031153c085615950b0a0c510caa4697a1a651a6c8686034481a300dc406d9037091848244a14b112ce04b209210caa469ba1a790d0c068c06d781b780dc806264328219450c78066919750400421a010e020641945176c85e80318018990c3c32ea0c6032ea1a7486891b4d0a6f434ca1a246b7c2e790be0456a080084310435840c8296225a8161e08760487a15990d348d160d7d052c44b502c3c10ec06284487a44a836cc2ed918cc19460be4339a136c84f0427009bf83188cdb83460d2a85cf2137917f426da16d61282161e08760894a44882b342c3c89e41b445db42e7922820bcb44d3026d91376898a05fb026fc278c2e791554098f0579a2f6826f4417420da10774349234a90d0c068c036881b881b6c4252176c86860da30a4b1975110b1b7f063e176d06310ca305ba056d8af2834486998296225a810ec0b0f117f0792463f8f2f8890869986bda1a24693c44706df41a1836f41b790d0c1ac61a1e363e0d1206a8135f0def4877a376c0b780e5f1737095b118d0b9e45fb82fd867dc2b2d0db286891af70bb646158629834486d987d7a22683da4122919568dfa0715039780e8010d1424c22e6912be0b8a053fa19c8667c1ee911343f6e112e044c1ed7048a4465a37ad1bde86e906ed837dc1cbe434e09148cab46f5a37bd0dd20ddb06fb839f81cbe04984667a2e285cd41bb06f742958667c1005173c8544054583ebd16f40b9b48548af286eb0721867d0ccf83748e2783760e2a83760e5e85c50ccf824c225785cd439780e80100817370b9e4655a1844184e07ba47c32134409880a3b0527813a109e2870943748e1784af04988376071084db21bb0705416e83cb410010912852c42062124108520966117f0c3e02ac8267c4eb414b1148c0a1b0a0d054815d704004244a21f810fe117a21101c861b4c86891b8f0a7e080422e591cfc86e91cb70dd60e4905ce46552342d213041b60b9c8caa469ba41750d0c0c1e060f900f852589d6881a9087852b84b0820024014244c1a243444100110cc40c215be2b6a185c18a61bac1c2a137c13b2099226be1bac1cba0b9c8caa4840a307c20f490381975052c42e7232a9189c8628460f033fc65d4173919548c1f209904004244a14b120c2040c422802198117e9043025a049082962173919548d0b43442345d0d0c06890346036bc1b8e06d420a30489443704100208612420a5885ce4655234dd1a74869e434301a240d180daf06d301b90206a0cba467f840e00c508c3a176d048947ff81f38248440ec4dbc122912dc04b80931103b0ca9052c44b30114845fc14b10968088a08c10c3e0c51100817350b9e460b818245e5c14b119fe0c2a0c53052c467f01878314421b8152e159a10dc10320d0c1b260800855a059da212c565c232d09308deb43748df785db210310da8868c1a2f0686036f065086158574830509bb83a0040201bdc0dfa072f0232d1194848a45cd22e6d12bc0947093106860d810528093106e90dd10daf189d052c451b82868537c269c415c1261115e20ae200832ae08c484ee139710020819068206838ccf834421a241a741242

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21276 25371 == pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21276 25371 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b68 : f 68 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 79, 90, 113, 121, 136, 152, 169, 175, 176, 181, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b39 b45 b56 b60 b68 b76 b84 b87 b88 b90 b96 b103

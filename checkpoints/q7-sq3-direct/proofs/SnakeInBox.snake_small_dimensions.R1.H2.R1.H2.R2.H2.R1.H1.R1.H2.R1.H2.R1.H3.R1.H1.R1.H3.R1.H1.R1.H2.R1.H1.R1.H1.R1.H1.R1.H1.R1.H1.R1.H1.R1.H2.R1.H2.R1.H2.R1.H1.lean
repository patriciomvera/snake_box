import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221748859011)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177397289094) (leaf 114910844559503)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 55531042086981) (leaf 125908377182341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 58829174317131)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61029271330891)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 65427317907539) (leaf 65426781003847)))) (.fork (.fork (leaf 65426781003799) (leaf 65427317907479)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179345) (leaf 123709890961617)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15504007363) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 149311194236051052899713198)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 136905775325369)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 70927023825015) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4358437) (leaf 4260135)) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4358451)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4292929) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4243795)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4325719) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))) (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4309353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4571561)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4555199)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4538847)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4588009) (leaf 4424173)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffe5928426b014d814dc17526a37a2bdcb2800e66039a839d80e780e7e03a083a191d0e071404db839bdb25639ee0ffc5928426b014d814dc17525d52351bd15ee4f5304db03fe80e5c0762078b81f381f7407f203fd01e950fcc850102ea8d4e296cc1ff8b16c4f26456313cb09e8658e944fb814d00a6a546f457b964309d56c7c522e52cf24160e1a5f560233d4c1ff4072e03b103c5c0f9c0fba03fd576187ff162d0096a0a0f2c7f81fe00e52075d078781f240fb207ed24800ee683ff0cf24b1e4ac0467a983fe80e5c0762078b81f381f7407fa29db877587ff962d01ccc0735073b01cf01d0e07142480073483ff03ff81ffe58b42c5c163401ccc0735073b01cf01cfc0740474323a1c0e284eef2a6222bdcb1a6d0206c5a162e2bb1562d88f8a4f2d8b9507fe2c5a162d8b17058bd2755b3bbc67922c0467a9953111ff4072e03b103c5c0f9c0fba03fd02bdebb0d62d0b16c58b8025a95226c5943ff8a16a1d7a1ffc575b0f110ffe29cd87f987ff01868aee0c7b027a9815980ff0072903ae83c3c0f9207ca03ec81fb40fdc0fc769f6a213c0afc548b2bda15fe4b0ec8b9f05fb0ace90bf205da05d7817e060c006fa46fb237dd0df8ac0106af01ac00d640d6706b7036580d9c06d5036f01b880d7406c0036681b601b760e1606c70369c1c3c0db604bb2b2a1a91604765a870ffe2a4596175202685fa0386a387d0e20b2fd06af0359c0d6a0f7b436701b540da806c82c0515ff811f68f676a00a1448932e2811695504016a45951bdb04cb1320e6295dccb05084761428011a1083405854206b60fc12f4a6030367236791abc06b0035c835bc10ec841144af028f814fe05384517d83685a33522c0944093e2c1b212c812bc05b4530e2ced85a33522c097886ce46af01ae40da40daf037d021d912fc05b4451f017c826ac23ed116f605e1ffc0f7b6c0583d9db02a86ce4368235781ace06c506c381bc4b01408fb4244011a1a916664e12f484bc6c08235781bbf5f3ea916540142891265c611ed2aab012847ea80357fe436721b411abc0d6703628361c0de208fb42c2a227a18341005a916097a425e21280bbbc2d19189e8ffe02a89522c0d5c8d5f4358a1ad11abc06b0035901ad40d9c06e206ef837fc1c0e06e00703038781bf410130b34951bd12f484bc6be383dedaf9e0f674250812780b6884b002e682fdd5a8c0bd7429c2319c122c291e189c85411928a30b80b0ab76a4bac815a64c842d19189e8ffe2a458cc180964095e07b3a16d10b6a0b7f049f82fdd695485f646438319c0a4026e150650ffe2a45827ec13fe0f7b47b3ac4c8398a57a4435721ad11abc06b50367037e82cd2cc1aa916578745cf82fd8567485f902ed017e00df48df646fbab0041abc06b00359035b81b2c06ce036a81b780dc406ba036001b601b4e0e1e04bb240b5509eb2a2a91632fd19832404c1b3c8d9f435801ac80d9406dc06e395dd90a2c0897029c2241d85f011a2a91608fb5427a604aa458377d62601bc60ffc0ffe07fd01cb80ec40f1703e703ee80fe40fef560235311a9228af70583d75783ff116c88b94879c4583944cc7eb41ff81ffe078c67a9873683ff03ffc096a1752279322b189e5833c902cf016740b380ab62ba421e31159c1cda189e8fff2a459573d8f600ace073301cd41cec0e77039e039fc1d0e0714073da1cf914f65708420e8d18908480466202ea1ab91abe86b1435a234191abc06b0035901ad40ca406c9036701b541c0e06ba036c0389c1b1c0da7070f037e81a5e16691bb507e2113f609ff039d21ce5ae1208fb6182a28fc9f020a2e021d225f818ec895e05f384d5828b090787ff9522cad24847e2b6e21ab90d688d5e035a81b381bf4166904bd212f1125e56f444fd827fc0e74b3060e730b4647ff9522c389cb76a4697a1a610d32869a43290329c0caa0cae033e034980ccc0cf6083db53c40e7489bf1983012c8a9f41ce61ffe548b2b5607139173e0ba61bb5234bd0d308699434d21948194e06550657033580cf80d470355033fc1a4c06660354033d820f6b9bf2a7881ce9137e31322b5a81ce50c140c3e5dafa1634144c390f049b84e48200b522c112e05162b03211a108b856984250040d8200a3ffca91609fb04ff81ce90e72b132044b8145808d0845c0206a1280ad30097a44bb259a509ec32f30df50d9e46cfa1ac00d6406dc06e3c35687ff9522cabf0567a44fd81ce962641cc5047da121063be88b71bb52187008d08d2f434ca221c0ca40655068f019980ada858e20f7567845cf9c4e87ff9522cacb408fb4362a73141abc073a43670c945185c376a4bac834bd0d308699434d33cc40ca40ca7032a832b81a3c0cff0333033d820f69cdf039ca26fab03410051ffe548b02420c77d6ed48d2f434c21a650d348652065381954195c0674068f0351c19fe0666067381aa019ec107b5cdf8737c0e7289be2b0321b391b3c8d9f4368235780d6006b206b381b641b74070d036e01c481b8e070506c395860ac4888b7051f8a13c08d085384206a2738106c27ba189c8c4f47ff81ce909c20c2e061f21814181c04ec4633228ba974c1005189ed48b049781280093c040d5a55222d8144e042e12f5211a1178e09d6027502fdd190c586208028fff2a45825e90978b3060250012940e74840d46170257c09e08a370e710b4647ff9522c0d5c86b1435a235780d6406b503670381c1b1c0dfa047da59a4090831df44bd212f16ed4892f0697a1a650ca40655033a034780ccc0ce7083da737c0e7284a1024f016d1695485cd0513810b84bd48bc717ef046c45a321ff81ffe548b07fd01cb80ec40f1703e703e781f740fe603fd03a190fcc8fd644278150414f614f62a9b9553051968b9f1bb5234bd0d308699434d21948194e06550657034781a8e0cff033301aa019ec39bf2ac5a1ab90d6286b446af01ac80d6a06ce06c7037e812f484bc447da1294090804754e6f81ed9137c3306025083df90b688c2e0258013c1146e3d5aab048d5e03629559911f68d8746b381b40aada25ea189c87fe2a4581b3812f484bc4252955b411f68d8e4359037dc308a0f7e4617030f90c140c0e04df031990a3a13c208d887fe2a4581210667c04754e6f87b6823621ff8a91606c5036c823ed090804754e6f81ed98f6e87fe2a45836790d6006dc199f1553408d088b7027083df909dc8c2e03028c3eaa45d53a83ff1522c13f609ff07bf21ed9aa723306436721b411abc0d67035701b141b0e08fb445b811a1089a9812a9160b9f65e30b4643ff1522c08fc552444fd827fc1efc87b6444b81458aa4a330645cf8cb310b780b7b26f889768d670d9e823622d190ffc548b1465a2e7c174c376a4697a1a610d32869a43290329c0caa0cae033e034781a8e0d26033301aa019ec04755cdf81658a9e20f7e44df953d50d5c86b446af01ad40d9c0dfa04bd212f1660c092f025901ed90b68860a0272224fc0a22d2aaa91654f04360b1ee46c3c30ba798c1ff8a9b28d5e038683898a9c8845202342221c112e3924430507b68627a1ff82ec697df03090ed7d1efc8c77063b214802352192a080287fe2a4581b3812f484bc449794fd008d08452020e05d8d2fbe040d461b026fc0940093e03db2d2a90a2213920ffc0fff2a45951bd0a6a0a6e0809a19409e4c870d4387238790e208ffa039701d881e2e078c03e703e781f7407f207f301fe81fec0e8646af01ac00d6406b51602215941adc06c1036701ae80d620df703641524508bc121c02bf0235d11acd37d03ce34359173e3494288288fb83ff01dd58f8a850202c1012d648043ff8a76c1f6a0ffc0fff2a3f34e6c0924049119e4839980e6a0e76039e538f87ff03ffc0ff007f9039481d741e1e07c903ec81fb40e80ceab560121240096b4fb60ffc0ffe07ff94f880fec0fee07f7a1fe00ff20729039501d740ebc0f0f03c401f240f9407d903ed01fb40fdc07405d5213aad5804cf26425a82b180acc53ea29f6a213ca88c89fb04ff83ded1eceb201189907314531a23eea832509305a32313da84a86c14361236191b0eb09806af01ac00d640d67036281be81b7c0dc7038281b4011f6966904bd212f14c08b33e0251016d1122c05cd029c22fdd0c82146a11ae88d642bf15074a1ac86ce46af01b14f38c3ff8173e502d271b87e9823b011f8a80e8b9f159d217e40bb405f8037d237e95802306006af01ad411ae86ce035a14fd04bb43ff8a7e48d5e0357150001ef6857ea7f7040158990235d11ac88964491046c5928a30b88f769759034cb3cc4e1741005112c5dde0d8208d7446b2225809034e121ffc0ee642814f4f87ff027dc141e0a07028283b991ef6c6731ecf07fe27a8942d4a73653b629d9227dc14ce4f2667960cf24a7a8cf5307f353c787ff839980e6a0e76039e01d041d0e0714073db4f200e68c7b58f8b045ea60707fe27a98b0111ff4072e03b103c5c0f1807ce07cf03ee80ff453b703baa283ca6e61e728cfd16ca0ffc0fff07ddb3d4c73d41ff81ffe53a1073301cd40e6c0e76073b81cf01cfc0e7f03a081d081d0c8e87038a14ba281041ff89ea6078c07cf03fd8a7194e5e0ffc0fff07fdb3d4c3a241ff81ffe5385073301cd41cec073c073f03a191d0e0714a04107fe022f14c0d9ea60ffb03c603eec0c3546e2080286ce0371012f10a70841a026929448200a1ff8096a537344fd013f81efc87b6422e01134206c17540ffc531203db21418a60a07fe28dc34ccc1fac8a7b29b2a10740af8d11e0802d35d200f22359531a044d02be0d250a5c41b050d848d8646af01ac00d6406c503650371c0ffc057c1a4a023ed08fc0897028b14ce49e4c853845630150433eecf3906832341d24d886520653816580d100d4e065f8347c85fc090755570f5683ff01358136c04d903d2b4c4c7ab42d19113c060d29908487011ae86c143612361d0d888d5e03580359c0d6a06ec06ef01bf80e194c62168c86ae46b3235781ace06ee06fd8385c0dda3cb86106a17280bb88b7a47570ac79e9b07fe030d14c281facd13e2780a29b814cf46e20ffc1eaa07bf21410a1628a6e281fcf2683ff03ffc1ccc0735039b039d81cee073c073d039f81cfe074103a103a191d0e0744038a01940a5d089f705338283c9e4cb3cd4563116e61ccc321c63b43ffc0c3450b1039f34b609e02975244db814041cde8fff057d039ed0baa411c1d2a4f5a8627a3ffc158c0564073da160014f651330ba9039b9a48c8476294494af568c486ae46afa35780d6006c1037101bd80de8046a4241012042ef22cfa08028c4f47ff823590d8286c246c32361d6130313206af01ac00d640d670737a1ce90d5c0dbf037d01b280e000dc706f781c140da009fb0b34825e9a5320b3e6947a22580902040d429c21924d4142d19189e8551090ca1648120c0538432402fdd16fe2f5e1ffe0b370483a14400a2c49970e73040169219499ca4e08d5e06bf8379c0df41669293d0235d1b0eb13206b381b40bfcc1204a1ac8d9f436821ac81ace0dc706f78361c9e7c14e21ffe06c103670235d531a50d6439ca2e7c13ff1456168c8c4f43572357d0d6286b446af01ac00d6406b5036081b380dc406f6070381b801c3c0dfa046ba59a409040481025e22cf90a708649027b0291d18ec84b004d3016d1179e2fdea44284522921210768f6d48d811f686c546c7235780d6406c1036701ac41bee08d74b34d0d6862723ffc0908335959008dda90e748d2f434ca27ec0a820c2e0329019542fbe8d47035401654737e0c6646070c3ea905023590d8286c246c32361d61300d5e035801ac81ace06ae036281be80e04070006e3837bc0e0a06d00b34812f19fde25ea1ffe041d1a31221380d5c86b146af01ac80d7c06c1037901bd81b1c0e1e0235223ed08a2d1f1218281ce913f6405d5928a3419385eddaa189ec5b805170421059f43ffc118c51be4563015901cf68580053d944cc2ea40e6e5a3121ab91abe86b146af01ac00d640db7037101bc80dec06f406c703878a39e08fb4244812289e7414e21ffe047628e2227ec13fe073a439ca14580a70c2f802902b6fa8e08dda887402a7a1a5e86520683405da780a5d490a020fff073da1602756c1ff89ea60ffa039701d881e2e07ce07dd01fc81fcc07fa285883f59a178845e289e214c42ea489b6026c814040f4a8f56689f14661083a07e642c0029ec0baa411c216f8a9ea8af9459908a4518c435721ac51abc06b2036081bd81b1c43960b41040168bc023ed0d8a8d5e03608235d110e216c43ff011340f6c860a1e39a33e9194e0afa03f32341c0bab4506080287fe045b022dc0914040d47bf2168115f40a370617037bd767e86b20305036180f6c844d11af08d64360a36191abc06b20362837bcfe64313d0ffc047628a0235780d5c06b906dd1451c11ac8d86626681ac81bde05a142d024865191c0afa1676813e81efc87e642eacae68200b450d899a041a10ed0401618a08d7a0eecf5a836081bd8c7e4b0110b0144ca0ffc4f2645630159458088580053d944c40f38850102eacf2e8200a2d19096a084f2878211d8a23a86ae46af01b040d9c06e2046ba235909020896029c21068528884d2a0ff040145a3343cd0d8286c246c3a35780d600d67035c81be81ade06d02886012f112f4902ea1ed040145a322e7c65988b7b04bb240ba87ec1005168cd0fb45cf8cb3116f60976420e01035112c5ffe08028b46425e225e90838040d42510bd5843b4100511aec31411ad040145a321ff8a12650d1047da1b151abc06c103670235d11acd0d645cf8cb3116f60976420e01035089a07b644ff90e80152c8a9e454331ff8200a12f112f4841c0208040d83ff0121066b28b9f1bb5234bd0d328652032a834780ccc126c4e6f81ed9a17c8d8746b381b40667c25ea11ac848a643707fe03bab16c90a040581025a8137247cc1ff81ffe0ec667a98e6783ff140ed9ea60ffa039701d881e2e07ce07dd01fc80ff4509d03bab16c90a0404b5026e124019e4c858258095042425a81370109e38ea4563015945808d05e284621ab90d628d5e035901b041b1c1e7111ad040145a3341ec9e9c88d7446b215f80d8a844e06af010350d9c041c025e225d9173e0b7b65990c4f4360a1b091b0c8d8746af01ac00d640d67036281c341b7c0dc706f781b4011f68484048b82cf90b200c764523014e1a0c28b9f02bf3337825e225e9667ccd7e168c8c4f423b01644089808d74360a1b091b0c8d5e035801ac80dd80de706ef01c201b8e0def059f2166918ce0649029c215a00a2c453d42b82170030841ff80f388501a07b0ac622dcac0483ff116e83f341ff81ffe0e66039a839d80e780e7e03a083a191d0e07142810340659ec884dd0b34b3c991bee8dfa42fc017e40d6406b51830036380d6834629e9d0fff039a31f1d0a0404b5026e9009248043ffc9eca84dd279322b180ac80e7b67f3a1b050d848d8646c3a35780d6006b206b381ab80d8a06fa038101b280e000dc706f781c140da034620c22812f112f4b098039d239bd13f64fef42c881130120e8510028b01ce50afd265e168c88fb59148c8a8167c85b46575817345fbc10059fb83462046ba23599e9c844e0362a10351abc041c78a10fff03572357d0d628d66435a235780d6006b206b381ad40d9c06d506db81b780dc406e6037701bd81c0e06f407030389c1b1c0da7070f036d80dda0dfa27db823ed9f5889fb04ff81ce90e7288b79e7f0c4f423b0164408980b3e446ba1669191e056805fbb00da29ec313d11f6cf74442713e95148c048c9e830b464627a3ffc0aa20538428813e041cdecf8b063b216400c820c7f051702fdd0e72856802bf02b79932e054042e081ce90b58097744af05f68627a319c4c34851a460f022780942046a4277222dc270c2d19189e8518063b216649eee064a45fba17a0131ceb3e168c85f0192bcf4085a32313d11ae88d644bd222780912048a029c2c96c0a348c76449f816d10be09c2a1ffe0e6e428093d5c9e0289b70737a3ffc1cf6ba3a208e4f5882bf10b7da76415fa74a43ffc158c0e7b5d1d4308826f02b3a7934ea7c6e553c9a15fd24024b9210060a82057c1d24067dd1a0cc11c4329014940ca225de68e10ffe1b95072a8f048b3e85f7a65d844f046a8627a235d09041778167d45b8167d06644333219480caa0d06032a01a647496d25a0a820596022c057aa1d044d785839a5f83ff03ff81ffe0ff647f722b383a142d19189e87fe07ff03ffc9e028b5f02d8016c40bbc0639031d0395c0e5a0ebf03b081e281f2e0fb707ef83fd91fdc8742432801248257c8e0746af01ab89e080f37616881dd1243847d671d40774651b07e587ff03ffc9dbe8a6f214f13bbc0ff2075e03c401f280fb407ee03a033aad7ac6ab3a448f0247e3f441ff81ffe0492024890e711ccc0735073b01cf01cfc0e86474381c501cf68582028147caa63193a349d56ce90274eb3a840ca04ec82769a3bf81f0e46550f290fff276713b2d0eac4ec51cf50fff03a493b1439b519548c2e8e969d8b0f0e03ec119543ccd3ab108028b466749a14e41c8e0754077f81f081f5e07dc07df810280b5c0b5e03cb23e9d9d604e9922a685a422d752fc5160e44ed0fab05d5696d4ea39d5547be9d394e90274eb3a848b948650216881e5a749c1de185a23b3e08028816040b9195438e41ffa74d43ff80f11306e0f193036160e07d542808175487403a543a694bd203c11195479742d190b640b668cad040145a321ff81ffc0fff025a937710a720b67072381c940ea80756077f81f081f0e0faf03ec01f690fb80fbb47df81f8008140b5e073d219409bbe4de0442783e9d9c648b9f27213398c1eec89fb0b97939959c9d16c22726ce4e8a934e4f423b01458112e043c46bb235dd0d788d7a46af01ac00d640d67038681b701b0c06e40234214e185f05b9e9c9810f2160e19f80fab0d7646bba35e91abc06b006b381b141bcc06e4037c451b87afa27fc9c6c043c46bb235780d8a08fb62a4a2c1c0faa8a7b8a2b048422d82782c160e1f5697be8b0702c201f5514f64e0f07afa27fc0c1411f50627a2fed17f495ab05e3817b00978897a4252824bc20788d5e03869384c0f42898e02f4810f118ec8d7a43242f2582888e74836d047ef57af4e0708fa82fe92b5604bc483b01b30134e12d223ea0bfb45fd256ac0978897a44af0127878f84df109c9a40f1116e0a3f06af021b81b74070217ec0245c09f099c351a10516044b937940a708dc646e3a1ac00d6406dc06c3013b509ea11a209ec09e70234213b56cfc1b0a98c83b7a13ee0a0f24800ede9d2601ff81ffe055126419325199c60e66073381cd40e6c0e76073b81cf01cfc0e7f03a083a191d0e0744038a039ed99ce4ce966848d1889b1c8b9f05d7859a5692806fa46fb237dd8c560d5e035801ac81aec06c1036481b881bfe0e07036001ba01bae06f406c701ba8807088fb42a802c1c37b4873e4463829ec9b304a3e0cfba2cfd28e2c3a04483027ec0a7085200e754d8f422e02a3c9b248be60597856299aea48640a32241e29a4100608028b4647ff935009ad68e074382a35780d640d7f037d036181b3e05b44c22812f112f48966039d2986109400410049f01ce511ae84684737a13f00a220b07039f21175090804761ce9335985fda2fe99a988d5e06bb01b380dc406f606ff812f176148df646fba1ac00d6406e006c703878848cc6be5d1c12bc00be82d462575814e1167e848c047da291d09ec6f6a1bce06fa1d1e0f39076148d9e46cfa1ac00d64462b03800371de1cc2d190b584d0e46af01be80e04070d269b918ae691c10050e088705470721ac00d6406b506bf036181b3e0d7b025e225e9094404a10206a107011ac84684e2b193b8627a154417f68bfa5d1e1091976148bcf11dc817d9160e0d9e46cfa323c0c9006b0035902cfd1bcc0dc7234a0b2785a321b381c0e097a45bf8bfb85a32313d0d5c8d5f4358a1ad11abc06b0035901ad40dc406f606ff8381c0de80e06070f037e82cd23aea1f4b82fed17f4a3b91e1ca16b00bec8c8f032402cfd0a70890639110fff251b073487ff827dc141e472d0e690b464627a1ff899468b6602ff01808180c06040637818e00e60076403b301e380fa00fbe03fa03fdc0b5a063407fdb32991f9eca3607772283c109e0b0703f6229ec996e8b9f083b1145513f609ff03e023dbd9954844d0250013b969241b7220788d5e0357010f11aee86bc46bda1ac00d6406b503800367c1c1c626a080286ae06dd06278206d30c81ddcca361f9f46aa65e901f880e4c078103e203ab81f9c0fa6075783f180f8a07821c751319076fc3ff81ffe07f803fc81ca40eba075e078781e200f9207ca03ec81fb40fdc07405c751319077343ff81ffe101363a681c351c3c8d5e0359035d80d624c7503af01e206e661d020ffc0fff032803fe80e5c0762076303c5c0f1807ce07cf03ee80fe40fe607432e3a80eea850291f3040143ff03ffc15ee4c1f66163315908180e3603c623c7c0e6c8650985b07fe07ff931281ff60e5e076303e781f760fe607432e3a815fe1dd61ffe0650261e21c940eac0f8703ec01f801cf48fa7661f02bf876f4283c109f2f7e74980fff2012a313d985a8c6f031c01d9898640aff1ddd0a0f0427916c0402e10b887174bd297b10ffe07ff81fe40e54075e03c401f280fb407ee03a02e3a81dcc8afe58050ffe25f5930688f7c43410f350fff2606a19409822872503ab03e1c0fb04c0a1cf50fff232a839b90e392fb60ffc0ffb07ddc5b68200a2d1997da8539072381d501dfe07c207d781f701f7e07e00205016b816bc0796616883b798a9a0fa762d721bd91abc06c5047db2ba113ee050422a70f76a32a81e7a5eec10050ffc0ffe07ff810301c6c078843c623c7c0e6c865025e90782a574115249c9d2ef48caa0e96254302bfc3b441f141f8c0eaf03c10e3a815fe3b7e08d88c4e65c2211d00a140a170286014340e40075003a903be80efc07c107c783e581f3e4bbd5c7512ef10b041db28caa3c9e168cb8ea03b6214088d5a4b961b990e9188ebc48461b8e12ca51e7e854125cb8dce917f485ec2499010f1083a23a65b6421ab908ac0d5e036701b881bfe3c39442f810d816fe0f4e44bba4b25094ae75a688010f20a0a0a0703dc2ecbd0a8208ae06171046d0ad20cfe467fac81c0ca40ca711dd034180d30376a8273040042d132c550a740a76053b814f016ac0e46075381d540f000f8603eb03eb81f6c07de020102d38962c84b51ce1a14080b0446ad056392d250a0a0a0707af21ee996a688a7028e01234185c059623e8a349d0d288695432a832b80cb0066a033701a0483d404ac13cd08ae0617015e50d248d2643290329c0cc206651e2f10409b990e9188ebc484603d02dc709652cb361b9d22fe9178e05ec259d02ab90b18f5ea0d0c865203440217c2af43139173e05da1a2002a5958020d06574f2217c0ca405e615f0a3539b2fd2c9411f6c88942c88b3f8627b2c703854859a46ffa323c1abc0bfa437d166986f3a1bd11abc06b006af88e9881e519543cac100108d8cafb4202821e8087c087f023903a3c0ea20eb6075f03b1c95f8b8ea03a2a16080a04377a420e86449140e0e9e42a0830b9d2c519543a541005168ccae0449301258125c071903c303c581e3c057e95db0c4f463382f99a4852b907f541de2189e855103200bd78242011da332d1bdc4bbcd18e95c28a0f0427964ca51b0ecf8200211b195248807021502158085808e7038b01c841c9e0e56072f92a4d096a39c142c101408953e85050503838f99570b44011d331f8c0d5c86b1435a235780d6406b50703838781bf40bfb45fd22f1c0bd823b976492bf91cb80f13c158e11f505fda2fe9178e05ec1d92210d895563d6a1c9d0a7b0305015610d0c8d0e43290329c1a5e0d4e03520dda8737e18866e64475e0563810f1083a344005fd217b03f1085411bb5247402af5195471bd28d48caa0f36077781e600f320794074b12a0d15ee4a86057f45ca90f09199913fe1e4a946e845e251d129dd13ee05300299014100a0c34466333211f8e26d29757d9aca64490e221180d5c8d5f4358a35780d6006b2036481bd81c0e06e806eb836380dd40e1e20c931bb2527a41dc160e1076036290d350bcd2938637611f52527a2c1c49404a500b9e02fe92726903c46af01c34b10d116625ad15250d8c48710d5c8d5f4358a35780d6006b2037101bd81bfe0e07037a0363826b6c35d423b0313d3854859a451791bb99bb8d0c4243910268b9485028e5b040042d1212d493b28927024a012540e900efb03c291ab46ebc0b464627b1f8c0ef2c9f025010dcc8748c373a45fd210f1178e05ec249908e990d5c8d5f4358a1ad11abc06b0035901ad40dc40dff0703038781bf43c3951dc816b00ef485f644d7019200a708510042f8b06826141414140e0ef6477ba14440878a3a6435721ac50d688d5e035901ad41c0e0e1e06fd02fed93c22fea1aec8d7b63af235780d6a0505050381be80e1a0e0e077b23bdd17f68bfa428882f1c0bd823b903bd226b8146e04c24a6a84cd82bf1274893928ea603e4084dc92f01db6161c075c03f80b021748c89f705078281c8e141dca08d88c4e64d3a16200b140eb707ef03f9c737c8502235682b1c6ebc47e324d9926c90bd80bfa4703a35780d5c23a678e3041d8d8f36c61b6422a180ab886884344a1948194e0d06034c0dda9616d244871d4375e23f19260913ee0505050391ef40eec0ee703b4a3b5d1dac85110563831390a820c2e1928a5d646ed4b9d20697a1a650d348652032a832b81a8e06a803468e6fc159e0c3e45772303db2fcdcc8748c475e1d2b8dce96e380bfa45e3817b092ee85028f590776077381da5158e05412499010f108d88b4646272313d083a23a6442381ab91abe86b1435a235780d6006b2035a81b380dc40dff035d01b341c0c0e1e06fd0f0e5477205ac02da82dfc0ed485f644bba26b810ec8c8703240129409688484023b014e190fc851002710217c9256ada402928d11d6ed48d2f434ca19480caa0cbe0667833580ce806aa033301aa008eaa5fc18cd0de7437a235780d6006e2235f2357d1d3423ed147e043c420e88e99084c0d5f4358036ec1c0c085f0e2c812205fb0076a427d21294133e8676467721948194e0d06034c0dda82a7410050880044103b0124040e8c8a0f0427847d408d086c146c3a35781ace06fa0368059a5e18c140a3add23f98f881f961ffc3a4c247ca1d798f9a3abe1ffc48f563e681fda327cb0090ffc0fff2474229bc202686500386a1fe81d0c8d5e23458b01081e41ff81ffe48e407ddc7e687ff83e9c0f8a0fc6246f2b01073dc2d19189e8fff03c101f901cf68492235692110748c373223af121180f44c8852444a15a4914c88ae022b011501eeeb94b021e2d100474cb73a45fd31f3c0d5c8d5f435a22f1c1abc06b0035a81b881bfe06f40703037e87872a3b902d6016d41e9e85f644d7019200a70851014a32194819ac0674024e04c5821e21689083a344011d32eb487238373a43572357d159e0d5e035801b881bfe06f41e1ca16d416ae861502a28c81c0af28692469321948194e06610332bf2d821e2d1006e74c7e017f504e2242403ddd77ec487e45cf8f0f242a42d19189eb73a45fd31f3c90c2a3a6442381ab91abe86b446af01ac00d6a06de0371037fc0d7406f40703037e87872a3b902d6017d910ec8648023b067d429c4732c8d7cb91e06af01ae40db20dba0381013805fb041f24244028fc27c4ff1c8efe391c12088118508c08acf1de02ec3d0a8c3be60b9b85798457030ba41ad1f8d6880b6ba0a0a0a0703d823ddd115c0c2e241a81e898fc68b9f19b60ec64900447f959ba38d0820031f840a22481e1d558e470159e4824422202039768e85460329015e50cc20d264fc538d09e0821181181e06090330a1949dbc416890ffc4802640b0e68c7820b96a4304b960820021ff80888396e5da3a10500ca40661069f0f1390c1209c602eb213c919fe86814653819601a2e069572ab336c0b9b91fe51a8e8652068b02b3c0af2854672dd046c5ab4218810d52bc574297019600b2c08bf466738478697a1a650ca4065506a381aa04b2854fe11f6a5b01bef0e8642490b0123554e5c17d2e8e9a0a22f1ba474c884703572357d0d6286b446af01ac00d6406b5037901ae81c3c0dfa1ee9bc7f82cb01150577c38796e34cbf60ffc47ca03fd464f87ff91ef40e83193e1ffe42d11cdd42d1679b07fe07ff03ffc1fec8fee63de874287ff4740824902b3a3d643ff80fecddaa1abc0d6764bb097a634684bc87ff81414140e07396339873a87ff03ffc0fec8ace0e8305a2462721ff81ffc0fff23ada2d3c0bbc0bbf039601d801e2c07cc03ee01fc00ff48ff703fb21d0509bc065023ae216088d5a478342828281c0f6887be4457030b80a82478623572e47014f60acf1fdc057991dd2e5ed088cc81e748c373223af11df9083a10f27e68413945cf8dce917f4843c45a328e990d5c8d5f4358a1ad17d2e0d5e035801ac80d6a37ee436701b881bfe06f4070f037e808ac3c3951dc82dfc0f548977421881295d04435d9753665fa85a23cda0ffc0ffe239c229b82026870d470f235780d640d76035891d250fb486501f7707fe07ff03fed0ca01fe61ffc0fff239fa19400e54075e03c401d016e6642d10f3507fe07ff839781d8c078c07432dcce2d941ff81ffc0fff239683fec1f760ff607f7a3a198b6484dc8d554711216883a581e6e07960ba901e780ef0079d057f118b574d0a3ba4328a1951195ec6f70329019540cb03a9946a381aa01a6c39bf1bb50188183dc188609ba058223782281c8e148fbf237c8f7682d1231398d9685fe05ff02ffc0c020765078f01ff01efeb861237d220f86e7c8b9f737538e1758f46f711dd3a688328a32bd0ca4065806a3834d86ed4c59e1ffe46e7073381cd81cf40742074381d108d94ea168dca8fbf8d9746d745cf91b608dc08f1e8d9346de43b2c6c9a36e217fa364cdd79257cb8195d4d8e078398c6c99d2611b308da687658d9746d1478f464f85a32313d6e7485e21c533a8582ff0e9a172e43a685d2a23ba91dd21945195e8652032c034181a3c0d47069b383285a32313d0d9c0dff04bd2ec2916fe0df646fba1ac00d6406f4070f0f0e50bd2098e2c313f3480bb375e1d6e0eba9b99c1ff81ffe0ffa0397039780ec40ec6078b81e300f9c0f9e07dd01fc81fcc07fa0743316d9096a38ea03bab1a2915ef1a4e120c14e20a04418c5d3428ee9195eb97483bb04a10250261883ff45cc83ff01f990a040582233e816810dec86f846af0359c0d5c0d7a6e6707fe8cf905948cf10505050381ed98ce63dfa74d0841d11dd262410a9107760b0433935bb5234bd0d328d364329019540cb006610333032bc4774e34208bc8af6168c8fff2326a16c816cc05fe039801d900f1c07d007df01fd01fee0744632981e7985a2453c876f45b0077722bfc1f9e850223163a6883ff03ffc8c280e66039a81cd81cec073c073d039f80e820e86474381c508c2ec62b02d0a16814360048a073da15f88c64b462046b2cd65173e89e21ffe0734428103ffc1cf6ba735cb9338287ff81bd91bde86f846af01ac81ace06ae037d0367c0e0c166905fdaec29083a3462039a239ed0a04058274e70fff073730b462d9c245c0b4086f646f7a1be11abc06b206b381ab81b3e0d7a22f5917cc8beac5b26168814080ef00e3703ce83cd80e940f27077781e541e5c85821d42a10744774b97566b345c9100bc5ca829c8391c0ea80eff03e103ebc0fb80fbf8b7b45b022eea14e41c8e0754077f81f081f5e07dc07df83b790a04043c420ec25b8200a2d196e668926024b024b80e320e8f03bf01e000f0c0f16078f03b3d12ec8502020ec244820e8e9a03f350edc3b4424980efc078003c303c580ef0c2d1028083b3d8b5e841d1e56878283cb214041f4e8ac702bf42f48627a1544cf6c1ff80f38c5b2228743b783ff10b443ce4213c091063020b4285a042c6016508aa805d522ad82b1c0a020917047da1b150d8c86c846af01ac00d6a06c1037101bc81bf60dff07038385c0d7406d8037a01c40848c8bba420023139189e854102cd270a92d6c8c8712d78323c191c131b420e814e10bf8862542b481440178e04c60302815b808d4885f043b21148132e04d54252915950ca40cde0355012e10a5a0c7b06332353d0d508ca7032a819680ca8e43a0b4487fe0344034580d2406a2055fa2b3c17be85c615ed0598047da1b1589b00d5e1edb8381d128c27dc0a08050607bb23d7d0baa82de3d643e9e08ec454022a4a1410b63c52798a828d86626681ac81b8e0def201605a18a0c18fc820e83e9d0a02f2b608982b7e189e87fe07ff914390bfc0c6f031c01cc80ecc078e03e803ef80fe80ff707fda1d1187328650228a114698a4ca0172449209702d0214047920451d490e21ac50d640d8e20ff10b80f5898c08e5e88fb83f6229ec0a0205d502c010e80cfbc2bdc160e07ec453d814040baa71f6749807fe07ff9140d202686500386a3b181d0c8d5e1a2b103c83ff03ffc89d444e6428501c840ea20ea6077d83e180f9007cc07cf239dd89e221e1115ea13f83d742bdc160e07c547c7229ec0a0205d5392f0fff03ae039fd402eb0220ffc0fff2263039981cce0735073b01cf01cfc0741074323a1c0e2843a2873340e6189f34964328a1951195e8652032a819601a8e06a8069b353f8360a36191abc06b2036281c341bdef966878643996203910248814c0d545cf910a888b843b9457b82c1c896085060cfd047d44940434d0a94a85e50d8ac4600d8d44a002808f84c792024a5447da47d41abc06c646c7237fc0d6006b2037a037dc385454a608ec1418125010d3513ee0532028201190119c44200e2b235d91aee8d7a46bda35780d600d67035a8379c0e0006e40707070a82dce858c02c9042f175d8348f45f702f9c10be44666236911c837e24468438c01e101e0c9e0b456381504275205962aa9040042d1214e80fa8860a38f3046c46272285c0a1a12de0f8d427f1f5c3d0883da03bd80f6407ad07af038f9e84435780d600dff037a1c2aa21a91165160f0ee2168c8c4f621b211d8145e043c46bb235dd1af48d7b46af01ac01ace06b5037d01c341c4c06ca036b01b901c1c252f02fe22ddc0bd205b4463b21728887616b52a4d09f70298096c529ae17fa0c953c914363050610f0a145433f411f5058390d65112e24a00b73a2cd8a94c47d420ee05011f09896c5160e1393620b91078883f0d363c8a3dba0a645c520b24043c485e235dd17cc06b00380348f8200a2d19189e843c4517835d91abc0dcf1d5aa319c165e3b0145cb3ab783ff43ea82c2014261c8c1ff8084a0846090e21ab91abe86b146b321ad11abc06b003590359c0d6a06c9037101bd81bfe0e0703740375c0de80d8e0375038780dda0dfa02b410f7c0e5c0762078b81f381f7407f203fd014040baa057e20ee9ec0a06aa41902ab80b9f09ada140487ac84761e48435d8627a23ed3854859a45178319c0c920538428201418119e04651fc288af541660efa03e3215f814f675b60ffc087a038b01d200ea40755075b81d801d8c87657f5f21e10280a21b83ff03ffc1d9c077543b901db41dbc0eee03b701dd80ed80745077381dc41c5e0746039a238b80ca04399456710355173f0e7a0b44c2de189d050102bf338387ff8124409241cd21dbe8fff21ca0e7b8c7e07ac446b41ff85808438e0fcd2017085c086dd0bcc19400f024388871521b711f707c407e7bf9d8e16016100e4c07c403f203f381f4c0fcf02808fb7d173e435b490e22118119e046603572357d0d628d5e035801ac80d9206e2037901bd81bfe0e07035d01ba01bae06f40703036380dd40e1e083204cad166c435d423b070a9145e241e11f6848c68973e1321aa023ed0d8aa57f1b1d0538427a09d7823f09280869a8504028303ddd40861ec2168c8c4f48fa840f11abc0de71aa3854a50b348c8f02fe22ddcb5b41ff81ffc0fff03fb03fbd0ff007f9039481ca80eba075e078781f240f9407d903ed01fb40fdc0740477321240861c85350809a1c351c3c871046af01ac80d6a0501036081ac40d90121c07e3a175486328af70563b2508200a235d11ac857e2189a22590b643ff849ac88fb4563022de183c3ff885e28ac607e3a17540a02057e649f32511ef7048808d106ae4358a35780d6406e206c70e75c29c4313908642bf3055fa977517bd0bce189e8520027a0860063b41755927c31990b1a97927ac68b9f028090b89083a3e132172a11f885ce3d0e85a50ffe057bc2e49e4821b187e3ae9512ef43ff81f8e857e688f04d86a4f0d06434221948195c0d2f06a701a94737e35684310a72000c10c1b21ffcf43e1ffc045e028010a6914de0536215c01fd80ff007f9039481d741e1e078803e481f280fb207da03f681fb885723d6345cf90a7c7e3c3ffa139c1ff81ffe0492073301cd40e6c0e76073b81cf01cf40e7e073f81d040e840e86474381d100e2842a3473da108210ec3ffc81aa8b9f073da1082077c3ff81ffe07154249072a8200211b10ffc0ffe07ff909f1100e040404730239c0e28871903908391c1c9e0729472b0395c0e5c8730026f01940159c407645cf909f908401c9a80b81c9a0e4c8582688f0ffe213781fd80ff0075d078781f240fb207ed84e10ac607e3a1082105cf5c5e7950991161c0eb603c283e3c1f5c07f003fa9099508403f1a79e23f1a84b2853903aa03bfc0f840faf03ee03efc7ae3096a79e23e9e81bc3e9e849e850a03a883bec1f0c07c803e601f447ae23cf10f8b4241449303a3c0efc078003c303c581e3c3d7184890bfb5fd48bfa857f8eb4875ae1e0a0ffc0fff2115221e80e90075203aa83adc0ec00761076321d940ecc0e67432802b3809bc40d545cf82bfc74a83d361d338eaf87ff908681ccc0735073b01cf01cfc074107438f5c480220fff20778e7b87ff82b18841639ee0ffc420a45630b01167920ace021003fe80ec40f1703e703ee80ff5082e141c060d0c4b0afe7f6d07fe20fea19401ff40762078b81f381f7407f203fd01ff80fcc842081e1418b03c082bfc83b2c1eb42ff01d900fa00fbe03fa03fde018c100559da0876420d04f982d1231394b28feea1d5d079e0a3c04540219090f83f103e987a6c87c403ff01f990fc80fce20ed22e7dd2a41ff81ff407fa74a904de838b07fe20e022e7c83a484de07fd01d8a0e741ff8838839ba20e501f381f7407f203fd3db8a0e2a1f401f7c07f407fbbdb883f2c0d583ff03afc0ec4876481ab0eae07d303f38837207c403f101f91d2b41f880f8807e40200306990954082e1fed811850cc28cc74329019601a9c06a61cdf8d5a10c428c2777f941a31fed9068a0d0c1361eb24ff1cc12ceb4808ac3dab4230a14b40cc2866246632331d0ca40ca70657019601a9c0cd7033881a982a7e896f4310a181824ec1ff83f341ff80840417744db0136409bc0ffa03b103c5c0f9c0fba03f901fe80f4a8f56457f0f3bc68f233681a3e3f2d8200216890ffc41674493812500f140f1743c710355173e096f4339219600d0a0afe827340ee60b223efa055c1689189cc15642ff02ff817fe062e062f0317c1d8e07fc206aa2e7c15fceb1e189cc14c42ef018c00c620ebe07fb90355173e0afe808304004236304cd10f6043e0238811c81d7e0764206aa2e7c15fc04604330a331d0ca4065806a701a9a09c42b1daccc54e47530b9bf05438eff0310d0485173e3a4b4697a1a651a6c8652032a819600cc20666065782bf8482241234247342d89610412600ec11b181f28474057f1045e08cc1361a9c422b8185c13c60800c0e7101d045602a21042514f6053e05638bc40479290674683218540ca40d16034925d382d126f8938d21c62068321a110ca40cae0663060990a5c052c0310a12e1097285ba7f97046c4627303bd0b10058902c5011c00c580afe7d41058274e90afe74cf07fe07fd01d880f9c0fba03f901fea06f42b1d2c941b150d908d5e035a81bd80e2005a15d6805a0857f103650ca406611208bc958328834bc74963f343a69040042d123ffc815640764493812500e30071a074701d200e6a849203c0a140481868af7057f40b4a05ab030081663b3a7d740b0703bca3c1909b00ac702a08175414f604b64e120a96a0598fe6876741080158e05d504b7a19c90cb005410342854e8200216891ffe053a053b029dc1c8c0724075381f040fac0fb6039e212481f4c850102ea9025c80ee858281170af7204581db9160e07d44cfba34190d0886520657035380d4a723e08d8842002a6a34191a0e8684456381948194e0cae033201a201a1c0cc61c650d7ec08c48475447f023fc557c8af43b74100108d88fff202c22018085208e6047381c510e2c0e56072f812480e4cc06202809018d15fc405e115e8e2e857b8140480b60e2e42103cac8563b6ed9d52871d9f5d01c7509b0f82a189c8fff201fa18b818bc0c5f039883b1c0eca06290743a12481f9cc046457b8e6e80a021be03d81404042800108015fc39ba0563bf369fcd077687ff900741ccc0e76073f01d040a03009e692818fc11f7040145a32154416fc081f0a813d364657ae9510cb00d3675ab0c4f423b01648120c11bb6913402347ff815f873dc160873dc3ffc8040ba3a1cf70fff19c18e7b828308d782490e9307f4c887a03a903adc0ec03faf42800fec87ae2400f5d6aa2bfdd694168915fe3fdb1ffc2ff847ff6866143312331d0ca40ca7032c034bc1a9c0cd703530e6fc6ad0862142dd3a668230a100174a8c79e7cd804005ff0812e512de84d803a62fad40b4085941ff4a19480cc2046144173a558200219441a2c0692040722b3c105c082f15df0cde4338a1948195c065106633d8982d1214b80a5838ca5d87a19910ccc8652032a833781a8e0699025ca12e10c4085ba6957040042d1219441a5ed25e0b448c4e4330a331d0ca406580697835380d4c39bf12ca0d5a10c428c66461316cc83492ec146934eb487e6805411d25854e857b8eb5908403abe0e8cbfac1fc121a1857b83abd0a02f422189e85a1490085a09fc0a2bdc7f428500057f3edf82362fe7108e207454280a2bd9fcd01405fb1411b17d743ecd10f081404452422bd510da11b811be0f3f43d6a10742438a4884357233791abc0652037b019909a7431390c6207b4427f22bd82d1231397ea23f5f02808fb7d7ec4beba1fb1a2efc0bc0063103d228af5158e04d8058381fa90baa0a7b02a0867dd1a0c86854329019600ca2067212ef0d75025c4fb6df65c1db01dce07717d21046c4238811c81d5c8ebe03a2a2b1c0a0222bd458381d610baa0a7b02a098dc8200211b10b44845e02800fb7d08400ab61f9e221ec087c0ebe023022b1c0cc28cc64329032b81a5e06841d25a58b86272fcb10c6006310563817540a82054e468321a110ca40cae032881990198c38ca7b13046c46272fb2d08e8046e062b82b1c7dc084c01e618e5c17d2e3eb502ea89648692c8d064683a1a150ca40ca7032c034581a5e065d0687034b80d42067218f503d39080085a243ff03ff81ffe05411f7d02c7c159e3eef429f02d5d179c080e442f0d59909540559455bac16853d8fbbd0b180b3f448b823ed7b5e8a2f038221ac00d94d23608028fff020c810d879c488fb5ed7a2078145e0704442f0b47d0d600bc7036b09969d768f3f83e203ab80fc407e47d21076c5f5d03cfd09b007c45f6888a4843c234a4420ea21b8583817540f8cb53833f13aea090e3c4f8236231397d208b0f02c40162811bc0470062b018b07d6e0771515ea2bdc0fc485d51f5c2e5c17d2e48727c283d1a7d608afe0fc506f6437c235781ace070679c907fe07ff8fa55098007e245638cea5749685d40697a19480cb80686035002f3810bc1566158e33a95d25a1a611a6c8ca7032c03498195efa460d5cbaa77bf90f46426c01f890baad9566ac610027c708e07438221c150e0c8e0e46af01ac00d640d67035a81ab80d7206c50386838980d940de6037801b900df00d7b1f2ea1178156c3e6802d0a168123ea841d048b823ed0b223e6b1e7801f8575a4f9a615fc0afb0fc33ad575f30af7021e210747ad2be485edc8eb4875aa3dab44d7810d87a7c47d5083a121c1f2a0edf8627a16850b4085980597905485638f9240b4285a0448b823ed0b22077042a0815f014f6592e15eef2b208028c4f447da28bc691a841902c902cd80b220876463b22f9c0a44131b43252311c2c342fed17f4be12422f08af515ee0b071f11a48710d5c8d5f5d750f7f01abc06b0037901bd81bfe06f41ee9870a89adc11b1789e3e1309c9a11f87a1007e15f0b011d50ccc9c95432a81a65d6ac16582e785a8609b0d3a208ecf2da7baa3df65f048e5c00ed28edf426c015f80baad6a6083a3dfd1eff0f6b10dec8d5e037d01c3447720edf42bf36c09ed73ce4857bbdd68358a1ad10d6406b5070f037e9e5d4f7b50be83a381ee121da90ed28af7076fa26bdef24f78c7b9e397003b4a3b7d7ad404d803b8216000baad3a215ee3dd6420e8e5c00ed28edf426c02b1c69d085d202ea015200a94977679583b7e7ae6841d7ba10c4f42a8811d9e3f42bfdedd410057b8e86f646af01ae40df4070d11dcbdbb8627a16850b4086400647b4898627aeb8c17cc05a142d0219000b30f176083221da79e0f6aa79deea9a75a4eb56189e855102d0a16810c800b274844235783794f30debcc35780dec09170b413a547b390b464627af59c0f4485e902f40eb4875aa3a541ece226bc1e9e8be702f93a3082d12f62071943d894330a3319198e86520657019601a9c067103530e6fc0970b5684a9c81885171ceff275e810020b4486644667219480cb00cde06a381aa40970b5684a9fae6fc171c163b0c430917167f0401447da28bc08323cee440f3ce29cb80f5ad7a6c8caf432c034d815fe3ad574a90aff7ad337fe08793cf003d12136075a43ad51b2f36a983ff03ff81ffe07f607f703fbd0ff00729039501d740ebc0f0f03e481f640fda07405e99214d00920091e048f83b9911f686c546c721b2179860d5e035901ad41e8e86ce070381ac41bee0710028102fed17f4a3b903d4a26b87a66079a5e9a8fc79c77840082ea81609e4948e99d8543ff879b48476023f0f4a17a5605021dcd0ffe1c75014043cd43ff879e60ee65c7501e697a02397007a3a3f1d1ffc3d0c52ef219450ca88caf4329019540cb00d3706a381aa01a6c3a4b1e868f43847463d9e0a0c682615eed54e7a0e85060d04a2bdc0baace0e1ffc0f675e8122bdc0baa8e8e0baa9712108c121c525001ab91abe86b15d75035780d6006b2070381ae81c3c3c7f17f53ce1160122bf9d344d11d75a4e92e17f4bce446af01b54131e84d1043b225fd0d7486b01b4d06fa0386bcba9ced0401960128ee9195e8658069b016086ed4e9521ffc3cc603cd2e3a81dcc850216012160874d0841d11dd21945195e8652032c0351c1a6c376a18b38e4a07bdc1005796a841978e906c546c721b211abc06b2035a8381c1bee071005fdaec305fd428380c1a189a7920c6ee0a020ffe1e5483b9979203caa420e83f1d0afc0ac702ea9f8898ddbca69e500f2990908f25e78e288fb4362a35781c0e3c4f7913041d1e470f25d090808fb4362a35781c0e3c8917f50ffe07e3a2bf873c83a4b66eb04206c7309f70298014c9a2343ff81f8e886e047da1609cfac23ed0d8c8d8e436421ac00d6406b5035d037dc0e2023b910ed09171e1d0b3f85a32313d68e6863e02df01c05183e86b20e13086727270498028884e685fd2381d1abc92a60800844603050f1a17628b9bc72a905111d8a2e6d9114e045514a32f0150ca409df033e396f9c6533788627ad22518ecbade4386aea9dd1c4353d0d508ca7032a834980d180acf0af106ce09793adc0879046c5da3a19481a8e0c3e42970e6fd08c28d4f4354ae5b9194e065802a303498199c057a42cb0475830501119e1841900593c313d0aa20bd756a3019000a708b3f42461c2a9d850bfb82d12313973463c10430a8309c783c86520332034bc1a9c38ca05aba3199117e8a7e02c68c52c33141689189c87fe033083478117eb8ca5d87a33390bac865805b701aa42e0e15b6781608bf42970e32966e830fa0cc28cc74329019601a9c06a677fb046c423aaa519199c8652032c0351c0d5239bf187d05a24627234bc1a9c0b5743030c6682362313908a804561de00ef2d0c2a0c271df30ef910a240a26023aa3199199c86580d5306090607bb5f823621689189cbbd14329019900cf00d2f06a7011d5137e0b575cdf8319909ca85e4058f033ed457c31ee1ffe0cb7033e01395137e842272873bbc1ddea18287746067c06a381395187c89bf5cdfaaa5033d4100108d8844420373b89774b046c462721ff814ac052402890289808ea86644332a33390ca40ca7032c034f81a8e06ad0354830f96ad08c6643048cb502eb4ee4877388652033c03538137e39bf0272a6b5461f416890cf80d47027321395187c8c3f45b7826fd192eedca0c120c0f1db90ede1137e0652066b019f0126e271e0a220400422b0ed4c76ba860906078ed7c76f0865203308203972dc06544231219540ccce32a0b448c4e468b01a481a5e0d4e76c905a24627219e50cf48cf6467ba329c0caa0cae032c034980d50069a03470319916ae8acf02ca8151457741689301c313a0800955e0200219f0769a84e642bb015d4126c1859101d29464329019f072de89bf5cb739438200219f009cc893609e80e4e84074100108d88651033201a48101c847542a3391082002eccd0ca40d47061f2e6fd1a9e86a846538195419fe0654766104004328833f83992203a08d88c4e450b0285c0a1807c643d6a1ee1723a0446045739228200211b108540856042b81c751c7c8e3f438f21444146ee49e088c060a1d87830fd748822fe66e43b0f0231222fd08aae5ba0a5c38ca59ba062185a32776c627c2d190978897a5b5602dfc2da41948194e06610332b8d08627a15440dd20dd603868154018ec8be60ac53a5402002725471943af318f384618330a331d0ca4065806a701a98e47cdf70793c3ab93ca81d360d5c86b1435a235780d6406b50703b8e2837b21be11abc0d6703833a3c8627a2cbdd66c35d91af68d5e035a83839d1e4dda9d33ce9a0757c16890ba20ba716af3917422b240f82c83ab682da22e784bbc31d90e1a8d5e06ff8381c0ac2d242750ab864061fa351d0d4c8652032c019440cc80cc71c3403db90a0a0a0603cea97707bfc20dc547c2cbc63b4313d0d8a070d021e223ed18ec8d7742c907e450d601c4a0ca2b381432901985208c3578703c1211a1f41361ad4c1ff81ffc0fff07f7a13783a041ff81ffe0715426f0e5e86af01ab91d34d0b1d43c1985198c8cc74329032b80cb00d2f06a701a100d4c39bf02a6a18850c40853e0336019c9d3343c99140c1e4a0b448c4e5d39a2ff817fe0c5e1c320e9f1173ee43608008c3f46a3a1a990ca4065803288331cc13c1755d33c11b1189c8fff1d260e9a1161e058802c5011c00c583a2e1cfd3a511d31ba5682d12313974842d5e0b448544022b0607d722e391c029f029ec16ae8acf030a85d642bccdd79d27c1001101c86515a212ce38df041001749cddf271cee74e6ed48456722f042d080305a242e9017505abc17480ba897760decb7301bdf0cc7432c06a6861302e3818cc84b844b7a303d8b4c1be80e1a6fde1ffe05d51cdd0b464627a2fed17f485e902f402f980be20c7659ad05b4820022b1c6d8c080e420021689150c3a121a150b0b567520d06434221e610ca40cae1b9901a201a5e0cc608ffa15710aba853e020a82d5d08c285c6398d0b9f02ea8dda90f3086985b990329c17f4868902f6055c82d12313973fe85e00563815040abc84185cea068a9cfb211b1189c858802c48d5890ba00d264653b6b59c8bb76a8362a1b191b1c86c846af01ac00d6406b5070381ae81bee071005fd26fdc477236c8420908768697a1a651a6c8652032a819600cc2066606578e329a16c10350850b4430d5d0a3f11f704184677a195465b441ddc2ac31396ed4860a0697a1a650ca4065506a381aa80d5039bf061f2309c18cc858d721f07955c75076e871bae3a87174736062741e6171d41dc6736c882772dd05a24627216a40c5ce4360b4487fe1cd181828733886520332019e0719408bf43312329c19f4396f4273226fd16de399042e285d6869f234fd0ca40cae033203318719422fe0b4487fe0330819f01a7c0d47045fa13990a5c0b6f061f22e1c2eb416890ffc0661433123319198e86520653832b80cb00cfe067d034fc0d4c060a027322dbc0bac8b8704f32293c61f48ee90ca2b3814329012340cc222fe195e8658069b376a9bb524f291dd4e54421e41828272c10012abc0fff065b842282d1222fd0cc2866243290329c72b48cfa05b7816d827341759149c38ca42e2819953aee279a0b448d160349034bc16ae8acf7235042e024701115ca442d19189e8d7646bda35780d6ae4f60800846c4217101b82c7011890900866246538668833c219e90ca40655033081999c94c1be80e1a0e0e3bbb046c462721945194c865443290329c0caa0d47069301aa0187c8c96064b831990b10058915dd38ca08c50a07322509ae0964a53544c3c30f90ae815b2185c04e54278a4b0c33e441dd1dcc1414880c3459722a1a320b448b8702e205798697a1a650ca40655033081998719411860b2c15ea0bcc31ee0830203a0b448c4e43ff03ff81ffe05aa02ff02ff817fe060003008317818be0e5f039881d941e3c07d107df81fd40ff805a507fd21fe11d0e8650024901378159c38ee1f9d041e101d38e903bb2e3a80baa1e76109e716a08bc0502719323a64358a1ad10d6406b5070f34419c6b219990caa065402002175470c8079d4230a281c4ba83dfe0baa079d4503814141efe8f6e42362e32808c4846142220229c23acd4a8236417540f3ab8641c5283db90a0a37321b9d22fe9178e38a61c5d219850ca40651708304004c13a11b10ca88655033306449474c86b1435903878715407a65bf72e1194750748e189ea60742f48192063b41074c894e25c70da854811dd21945194c86520653819f0709e8d26028881395117c15e608d8866143312331d70c206520653819601efe8664033b033e80d4c0a07061f2dcc8149e0a56029682fe909ca84e442f601110125e04755c3d08e98309810f20d5c86b1435a235780d6406b50367038781bf4097751dc8129447943d5e0800846c423121110304cd94a0800865103320e128407411b1091a048e70a504004330a331d0ca406580328833f80d4c080e461f21154149e13c66e640bfa45f31b388297011d566e8dbfa19ac067c06a3824dc6eae30fa08d8a3a802312111023ac194570748652052b0351db7f41001101c8a860c13211580cc2952d0af30651432a219480caa0cd6033a0339c093897aa705eb82c03cc382d87ff01fb46ed4b4961ffe376a1c132b4950e5038241cfd07fe03f92d25832802b38704087f45a4b381e475bad259c098e0645a4a878607d7b1ba85a32313d0b6005b102f10b6b9b9d4281c0a0a380f07bd33829c050e02d70128faf62cf07b262cf0fdf62cf046c46272c59d161c058903c301f206928043c59d781fa11aec8d7746bd235ed1abc06b006b381ad40d8a0de7038001be01c1c08fb42c8870a859fc1689189c87fe07ff8dde86f928bbf02f0018c00c6207fa43a0a1e9109bc0ac71bed8ddec1e6c85d56d6d04004236210b8101c86514653219510ca40ca7032a819840d120666023aa123408c2890e02430abe8200211b10b448c4e43ff03ff81ffe36c842ff0317818be073103b283c780fa20fbf03fa81ff00b4a05a607fd21fe11d0e87a6432802b3809bc0ac71b9f22e7c0baa36cb5bb2a10b8101c8651465321951195e86520653819540cb00661033a0351c0ccc0ce7069b0dbf908ea8a4f052b014b40a5c04840230a1148114e048607bfa281c6eacb73205e382fe90bd82bf6025f03d5d0984895e02f9028f8125e09774d9636a691fdb76a825ab7698200211b10b44887b021f03af81d8e0460456381985198c86520657034bc0d08258b4a7705a282002dd940f4c07a46da905a246272dc99177c0bc702f282b1dbaecd1015fcc1001101c8caf432c034d86eacdd2614ac13920b44b75205aba1741b9fc1ff81ffc073103b283c781f7e0ffa43fc21941ba3c3ffc1d0edb1a0b4487fe1b9fa2e7c0ba00b5747fd22b39b9d4db190b448c4e45ff02ffdb6642fed1c0e8e0e46af01ad40d5c0d7b11d3043c8703a1c151abc06b2035701be81b3e23a6312707fe07ff81c55159c397a6df42be9020021689189cb71842f08b1a409888529130d0d8e485c21ac80d628e9a080085a24407219450ca88caf4329019540cb00cbe0330819d01a6e0d47067381aa01a6c25ea452b0d87914f636fe1b5782d5d0ba036ad6a7f05a2462722ff817fe30fa0800846c42d12db6108dc08de02470dbc50b48db76080085a25b7621695b6ec150454bc100108d8880e4328a19510ca4065503308351c0d5436dc435401189174c08ff6a9b155e03308335808c48444093904005b6923e581f3e0ac71b63080e9b56810012abc0400423621985b294a52061fc1d281e6c079d05638a1650b448caf52c9219600ba00ba63321076c077381dd80e8a076a43b421da50baa09ae0280b4e8826c365182d121a6016ae8ac70543014f8f2f42e980c102dda158eafc2168c8b9702e68bfa82362da246d24d4b2168c8c4f436281b481b5e06d906dd01be80e1a08fb44bf0135513dc85b445f38138118ec8516030702f3da42c10010b4486644333219480caa0cde032a01a65a4cc1001085c0a2702470118508c484451b3ea33790ca4065163cf06b00db9040042d1231390970a5ba0417020390ca28ca6432a2195966d00652065381954195c067403368349819ce06a80346812b9097c0acf02a282e38130e8aee42f301654633410010b448661466321948195c06510697819c5a4cc31390c640fde69d12411203705a246272d8e50b5205aa062f0317c1d8e0ac70200211b10a82054e468321a110d0a86520657019600ca206640663019c86a5c203a080085a25adf0d8546c368cde466fa19c50ce486520653832b80cb00651065f819d4198c068505638d259153c8927024a829ec6c3c04c242ab04c1829501444144ed602080085a2425c292204bcc04946bed04004236216890a740a76053b81f040fac054d4563834191a0e868443290329c195c0664034403438198c35fb023aa10b8091c0aaf447f846282362123408c284860487055d820021689189c8ac71a522bc40177c0bbf02f0017840c60062a1aea220bc101c8651432a219480caa0cbe0330819d01a0c0696033302a7914f635d842170d4a483ac3ff86b98898745138b1f8200215391a0c8652032881a20101c84160abd040042d123139171e082f04072903c0ca28b57432902ef80bc00686056385598200211b10b4484050203021ec087c0ebe023022b1c0cc28cc64329032b81a5e06710342012e14bcc054e45c78b578200211b10ffc0fff1a74210a810ae08e7038a21c641c8e072e42368d5b10840357a6b3105410a9d05a24b978d5d816ae8a87030a815350a9c8a7b02aa0d5fd0d4886a543532329c195c0658065f819d40ce20cc704c3a92200a54044a08c53568431023539192e06526ac105e5024c8979937c6261a1a5e86994329019540ce80d470354054fd0a2805e6130f0e2e515ea2c1c3844393a189c9cd80c410400432881a48101c845602a20aef82d1233781a8c0d4712440979809708b5745c782e380a9a8c3f453d860c9a21254fd0a7c05e5024c818185bb4d1092a7e85e5028a01818192e31ee080286ae0386810f10d7886b206c3062d8bf5c1689189c9e064e40031990c880c266971040042d1234190d0a8652032c019441a5e067212ef3499825c220b9a95c904423ac1185091ad4a208948eda091c11d60800b5104697a1a651a6c8652032a8196019bc067406a38339c0d500caf0a9fa97780a2805e6040726f8949420555025f09878200216896a088d474352a71a50ca40cae029f015240ca206716931040042d12d3d04bbc080e4df1214f816ae84aa030a812e10c408cde464b819481a9c54fe0b44b4b55a2126f810a920b47024c818194a7410014bbc080e42a2054e85638d291083a042012ef21945194c86564657a1948194e0cae032c034181a8e0d260346834d869a0b4d303b8b24f85838c93d33f01fa21ffe34bf1a5f21e180e6c8ecf5a608630108a405410cfba29ec293c8acf02ca0aef82820c59c3be43ebd927c1ff81ffe324f43f9239f944ee1dc616ae86080c430a7b392f05a24328a32bd3c0c8652032c033781a6c25e6025c22e385abc1ff81ffc0fff07a3a39bd159c1e96080085a2456389648692c8d064342a19480cb00d2f033909798097092c816af040051e4880e8242011d9a13c1ac01aee10f2257c0b4642a894178200a1064081a840e120f0c4f42cd231d9528a1bd20a7086e246e3235780d6006c50389023ed0b24321a0cc88652066f31ea8330a33190ca40cae0328819c58f542d19189e855129d304004563896483a688d064342a19480cb00ce6033b034bc0ce431fb101d34614b41344d08030c4e466f219c50ca40cae0697835380d4a25b6063321850ef7c1ff81ffe10134328038791d0c8775435901ac490e41090109c1036243886ae46af0245ce4442b1cfc4414100a0c0a0f40210d5e0d7132490b450dfa37ef23a648139669823622b1c4b242c2d468321a110ca40cae03320331808ea848e0281342d8357235781c0e12be4745182708010a07028287ac8352a32b80d08b0b6189e87fe07ff81544681a8fdf07fb218d40e848650056701378257c87044383242080d600d6706f301be00b408b3f4593a2c1c0ee8850267050fff19aca27dc14ce053519e2a2b18679233fc59ba8cf35140e33fe45670ce4c39d41ff867263dfa0ffc0fff19fa8cf35141e077545670734862721ff867c28ace03baa14100a0c0f7e43db27de14bbc883f1892a40850c500c9706078c39c144c0b1e5b5b0c4e47ff81cd10a080506039d21ce53ef0a5de4328ac4953d44865203140325c181e30e70513014f83d0eb6b60ffc0fff073722b383ce41ff81ffe07f245670e7e8236231396716858802c4816280c580ac719d62283c140e077147bd21504115c0aef4349234990ca40ca7068303299616c29ec088c060a0ad9079859d48cdcc3b8c1ff81ffe042012c90c5911a0c86844342a1948195c0658032f01a200d440cc603390c7a86384086602aea2af90a842f7e158e338c4328a7a89624a865203032da199640c4e99c10ce0c67088a0f050383b5d158ec94666e61da2158ec93e158eb49608d88651432a219480caa06610333011d5091c0444117f0508028487688563b2428db18664828322938663a9bd90cb00c96030a01a983104331d4dec86580353153982d121945195e8652032c033781a6c23fd12f30b57828d2c9158474313d18ec9b384eef0e1e83ff03ffc156c0ac7192181fc81d0cb33745370404d0e1a8e1e46af01ac80d8206ce0358837dc6682b34259788140864ac1dd60ffcccfe0ffc333c199eb258825026049465b25683ff0140413f6079c4c228f7e823623139189e87fe19692cbd865ea8a570294014042ea4079c44fd827fc0a040f7e43db21dd5147e32fd05838981c1fac87a55981029ec0a8205384cfba28b81a0c8d07463b21948194e0c87033203538197e0668066b819d41a3e0d560633211d50b1a05e612f225fc84bd212f1094204a0205b06e25301a3578094006ae4c09070d470f235780d6406ce0358837dcc22ccbc40ffc28cb6593053846af06e282d1231390ffc0a570292814042ea4079c5966216d40a040775458383f5914f619f7468321a110ca40cae0697835380d5806a505aba18540c3a8c0e0633217b40b2a191664ec891703ff0ca5865968a3f64a72c015d8d07fe19628b4983bacc9690c502854585b04880200a2d190aa208d64360a1b091b0c8d8746af01ac00d640d67035701bb00df407020386838981ade0dbe06ef037981b8e0def192d81b400dfc0538459f22c9d10ce04360206a11386530329a16f821728177685dc4311029fd1d5c2d190b9217d6648a17ff12ed07fe026b05d4909b2324207ab21dd5651689fa07bf222dd93d416890ffc0541193d21148116e0f7e4cc78bd1933ee8caf429f029ec0cb03207469b030bc5abc23591b0c8877035931e8993a2c940ba941ff864d6850104fd814080f388f7e43baac98992b41ff85a4a172f192781dd56354079c592b23df90d828d8746af0359c0d5c06fa0368184599170c4f948222a1942ccb4943bac24fc2da41ff811ac88b707bf227ec2e5ec6aa0a0205a242a085cbc2c969d34429f032bd3c0c8658030a99908250024f828d419418efc100108d8842002800964862c88d064683a1a110d0a86520653832b80cb00664066b83438198c067218f9047586e3837bc0a708642167d27e30803040145a32313d0b32048c0844214e10c820bf742e6816d10bec84a204af840d8200a313d0aa208d6446ba1224116c040d42270104012f48d9e46cfa1ac00d640de606e3837bc0a7099ed167d0ca6432b2329c195c0d260346a5d39899022dc46b410011ffe080e4f1a842182d1225380862096e42662267d12f685ee024c8b5782470118508c48444047f823f8101c882e63cd04005250880e86f785a0822b080e82d1212e112de84d8024ea14f80b72156a0800846c462723ffc636c858802c5039f9159c04de18dd81dc50a0431ba468321a110d0a86520657019600ca206880663019c84774043c4cbf01e61101c8400454301575082c0415025c214b0230c6614cfd4b0b54b2484200c89079887ff8c49c62c63177181425cbc1ffe31970ba9039b96332073a42002150433ee8c2e02a7229ec3938175904072c165104e0c9702bca1881159e8d4743290d16845b8c4c984e4100108d885a247ff877e4101c8651432a232bd3c0c8652032a819600c24067406a38199819ce0d3618b3811d50e748a3f045b8c271620289b70737a289c085c25ea424ca5e7820021689159c04de18b3067e862d0972f0efc8bc40101c9e064cfba1854fafc136024ecb4943b4496d9892c12d45a4ac5223bf2a16614ae052507ff8140413f605020ba90c5256290073a473721cd1626408b7046b211a1160e312b444381cf91a0e8a7b02c683038194e0d1f0adb314445670c51432241da232f867ea189c8fff039d239b90e6888b718990c4ad1a0c8652180b035380d58073846332309c0b2a0bde0c8b06c146c3a35781ace06ae037d01b40e5f43ffc11ac8b070cfc073e85e382459891431390ca8a8fc3c0d0fff17a40c45909ac174e426d0140461ce0738588ba6f812ef496497a341689189c8fff186c039b90a02308d1873878110c2430f6039d2c404613830c7439a2179461528d0643290bc41836c1b051b0c8d5e035901ae40db20dba0386838981b8e30f10a710c4e430a07db118cca5aa4bbd04014627a13e909f084e04517020d818ecadf045f3843a82d1231390bc8063c064b818851a8e86a54329032b80ca20d2f03420977847fc2d5e1ffe307a42600c260618e89ff04fd814080e72873a439a222dc11aca84f058381cf914f672ee189c8fff18468c2700e68b0b8431e0325c0c4286a554a4232b8150c083e0342054e82d1231390ffc30a946832341d0d0886520653832b81a9c06a1035283199613a2f3a614c8a86041f054e82d12313952902859432a219540d50306b4633216e102243ffc11ac8b070e11073e8360a361d1abc0d67037d01b402cd2097a425e224f8127e98621ffe04521814231391ffe08b7039d215042e5e0c2e054b278182eb20579453d8c165159e863c0c4e0d1687ff839bd0bcc05e517d02c035602c3048183003ffc60c2073a57f9b00e86a7092685abc10010b448c4e44072903c50b4865445aba1954184ca3ea3d44c1660d828d8646af01ac80df407050b348bf78200231390a82172f061702a592eb20a7b04072627d08b2059502bca3199159e86a8432a868c820023ffc0bd805f805f38c0b46078073a4f5102039150c045960470c4f44af012f10d9c8d9f46af01ac80db20dba03868371c13dc8c76429c228b827043ffc08a43027039d222dc5a4a1cd208009ea2040722a180800972f061702a590a9c975902bca29ec154c08260567a1579239e345e1ffe09ff04fd814080e72873a439a2a13c10de72d21ffe2fec42ed059a50df48dfa46af01ad40d8206ce037101ad00a70aff444ff827ec0a040739439d21cd1116e284f0234240b409d425da5fe0840042a08bea0e3f41005081a84120df028598200a3ffc5fa48d5e035c836e80e040488021d21048106c04bc46cfa1ac80e0a0bf757ec013e80e7489fb5fa90b464627a19180b9817da08009ea2101d0b4647ff81b380dbc06e20703825e90978853845fba17345f602fc3039d227ed7ddc1005189e902d425881284081a851a57d48d5f82d123ffc0e74afb442090903c4b3ca16a0802840d425a299306afc2d19189e84a20250016d10a348df64633952887ff85cbc33ee985c053d81cd10e7c8b0730d504004200a3ffc5ece2f7c46af01ab80df4166905fda1c110e0a8706435801ac81ace0dbe06cf81b900df0097a4c22814e10e7489fb0f510735d08008c4f4250020390a348a86032102cfd0b28627e189c8fff0703817f117f6966945d7837d90d600e0602fb2321c0b320c664e44035390e6886520281034185a5ebb2e08028b46448b821bc5eaa166905fda381d0e0a8d5e035901ab81b3e040d44bd212f1094404b00b690c4f437d237dd1abc06b2037101bd81c0e0e1e029c22cfd0bf88642476f0ace026f2f4482002663cfb6cbcbd086c11f505fdabc1410ce043c4200a2d191aec8d7746af01ac00d5c06d2037d01b58081a897f02da22518264c10d85de819fa177aabc1420ec0b46437d016d10b6abc9233a014e20b44af1005aba15080c2a2f1a03b4a1da10bcc05013c0905021789278180bcc23ba03c823cf9495c153a3c0c1df7583104004697a34d90ca406580683032bc101c9df905430b0603b442d19189e85c902e5017f11c0e87064841035781ace070d071301b900df02df04c84053888fa8bfb825a865f010be2eed05fda40f1321e1c160bb4166945d78b0040df48df646af01ac00d9c0e070703025d90bf884a502f6017d9190e0c4e5765a1508582e8652068302a590a9c8aa602af21a25194e0ca606a788ee818cc85e60ed305a246272b0510bcc05e5301907fe07ff03fe80e5c0762078b81f381f3c0fba03f903f981fec0fef574f8ba855d408ac7172902d190c342e2446af01be80e1a0e2602da217240b940b9704bb2367d0da286b2035b0371c1bde0dfe58872e8816022c0e82b2ac208200216890ffc0ffe168d2249c5b640ffa039701d880f9c0f9e07dd01fc81fcc07fa07fb03fbd5840856516022b87c5ca42e4e452f8186808028b464627a15445c488d5e035701ae40d8a06d206d781b641b740dbf037d01c3411f685b442e481728172e097646cf2367d0d6006b2036501b580e00070803890371c58b8097f043b210480834098f05eb0b95509f2852002702486418ec890742748c8683ff03df913f6a38a20268c9f0386a357971241868168c87fe1712235780d5c06b906bf81b140da40daf037d01c3411f685b4423f017080b920b9704bb236791b3e86d0435801ac81ace06ca036b01c000e10071206e38361c58b8053844bf81458090227ea03db21dd513feab56168c86ce06fd825d9172e2ede168c87fe023b0b7680b68861a02e1017240b940b9704bb21b391b3c8d9f46af01ac00d6406ae036281b481b5e06d906dd01c341c4c06ca036b01c000e10071206e38404c58ba0f56448b014e15be08a2e028c013800f6c87a544f7827fc135c0f7e451baded8627a31d92110192a080085a2462721ff818ee0a2e03db224d816ae9ea2034c21a65101c8ca7032a810c412ac0cee03542bf885a321be91bec8df7437e235780d6006b206b381b380dc406f606fd81b341b760e060713838781b6c0976480982e5c176e843602fa8313d09100867048b0245c0968853856d9831d90c840a2e059f21380188c13e20c30192a176c0baf16cb0b6805b26afe6189c862146a3a1a910ca40ca706a70355818f6319a189c8a4f064babda864b9c8987ff02b18159c056607f701ca40eba07d907e3ab5b16c843ff80fdc8ace584d0ffe07f722b3961443ff82cd286fa46fb237dd1bf48d5e035801ac80d6a0d6e0360836580d9c06d5036f01b880d7406c0036c036381b4e0e1e035a025d92026217c047da41dd159c05f802fc81fd80ff007c903f6aca787ff011e811ec0476169901fd81fdc07f803ae81f240fb207ed159d21be91bec8df7437e237e91abc06b003590359c0d6a0d76036701b540dbc06e20366836ec1c2c0da7070f036d80d68097648098b50c21e4313d0aa2064117af0c4f42fc8219c122c0488021b0a0440a70ad35025a213800a3484f8463386198627a28b8509c31da159c06500e2d2d2e8543ad228c89217781d7e0f9707db83f7c0ff807744281015042e5e29ea42a7218543c0c8eea080096cb42ad22a182abc1a1a0ffc0ffe1689a1ca51cae072e4567191385a321ff81ffc2c11561722b18592e86fa46fb237dd1bf48d5e035801ac80d6a0d6e0360836580d9c06d5036f01b881bf606ba036001b601b1c0da7070f01ad012ec9013025282e5c42f82cec43f722b387f34b014200c3ff80c340bb74567015980bf005f903fb03fb80ff0075d078781f240fb207ed1654212105982854207ff0217c122c2811021b014e11e8e87a94288026b80bdc2ccc160584c58236210b808ea86644332a1948194e0d06034482a59154e157a0800846c42d123ff8122c2811021b014e11e8e87a94288026b8595404c54217011d50cc886664329019541a0c0654034cac6182002b1a02d1423ed08028c4f47ff08ef4106c087644af013481ef6853844fd814580a320f67463b2321d405c2d190ffc2af5159d21594159c061a07fd01d881e2e07ce07cf03ee80fe407fa07fb016d10b8405c902e502e5c12ec86ce46cf2367d0da28d5e035801ac80d6c06ae035c81b140da40daf0386838980d9406d6038001c200e240dc706f7837f82026b16a2abc19d20ce8867543290329c0ca20d2f06838203916ae8a86029f0a96821b023ed58ac10060802ac43047dab0e10868040d5628228bc0a7084d0131f0c4f42a8825f817ac04d5452f8148818ec921906432241d113e04500c230c4f43ff02458122e05384325031d9145c064203db2a7c059f421d90824040047ff820390ca2a5924329032dc561e1086585664ea47741df850b307fe161023fd90ca011f5257d07fe07f32abd50ca006fa4ebc2c0885a3240f11abc06fa02da22e5cb26419d12294133a4774153a0a84069d030a85c8874b81da50a04aa4e5804ac0403f2841dc0ffc16690fcd0615033a29b882e44313d162c0b17167f083610ed07fe056707e687ff0fc785a32313d125e04ba15a52178857a685f9083b9669863322f784cfc19b419dc04ad133f054202f7078a454b411b1189c8b0f02c501d680ab2a9470d0d046c4627228580a1a0750079fa1311528e19d2080085a2429d029d814ee0a96485f055d84cfa3199403033ba0b448b57557ba18211f4c1ff81ffc0ffa039701d881e2e07ce07cf03ee80fe40fe603fd03fbd56a007e655a90ad7c158e040145a32313d0ffc0551030d0ae491abc06c1037101bd81bf60dff05dba17a917ac85c202e50319c0c820640049f012780a7087b6448b027fc573208fb4e2c81b191b1ca944435801ac808340dbb037001b68527c291e0ffc047e156a81dd5519628cf4f768b3e85a32313d0ffc0551035701b140db20dba06f381be80e1a0e2602da217080b9205ca15b701ed909c009ff1554aad9008ec0775546e2a32c0d848d86435801ac80e000def02f52319c0c80059a167d07fe02a88127817ac8700435801b0851b80775428129ea83ff01ed909c02aa9423f2ad58200a15440aca0435081e235780d5c040d421e224f81aee8bd64358070083ff015f83f34154420268c9e0386a17a91abc37fe55168d5e035701ae40d8a06d206d781b641b740dbf037d01c341c4c1013157a8acd80ffc0ffe07f7059a47f7c1005168c87fe157921280081a841204338abf01ff4072e03b103c5c0f9c0f9e07dd01fc80ff40ff6047da16d10a2c05c202ec017280fccab12457b816080b00299243baa3f590d84889702c89ace83ff0ac380eea8502528728dc444b81b091b0c86b0035901b280db8070806e38241d0a70921942c8816480a400c1f027084ed85a32313d2cd28ace05e32a8c82d12a5305abc1ff80fe216691fcd0b4643ff0aa482cd205b447fd01cb80ec40f1703e703e781f7407f207f301fe80f6c85c202e48172809c007e644ff815f855528476023f01ff8558c077542d123139158e293d14a40903c16ae86090310a3258192e0c664354219540ca8a1660802998542b28a3710d848d86435801ac80d940d9706e38aab514be2ab30206a1291313c043412d40a478200a203c082008764483a148890cc10050a708a2f04bf280082d123139189e87fe047da1220122c091704f7019281efc8c7642a085cbc185c0c770cfba5cdc3db8853e02ca980c832a86a88563a9ea85a32313d0ffc0bc607fb22b3823ea17f20ffc0ffe06bb01b040d920d96036a836dc0dbc06e206ef81bd81bf60e07070781c4454ec8ff647f721940159c4afa0ffc0ffe14d2a11e811ec0484023b0a8d0543c07f607f7a1fe00e52075d078781f240fb207ed07b3a59a51f8e8df646fba1bf11bf489ff035801ac81ace06b506dd8369c1c3c0db6035a0404c09c009160200a3ff80a70843c442f8122010ce0436140882b1813dc040d43d4a14691ef68410063b811a01dcc85821480a20f8150c045504ab09c0908309e6f0cc30b464627a12804c088d5f4358a1ad1122c0917035801ac80d6a0e27070f037e8202605b4429c217240b940a2e03250c7685a321ff853cc8af714f4a297c08788488056302b381ff4072e03b103c5c0f9c0fba03f901fe80f6c87e654f8217600b080b060623016d10eea8fd646fb227f80a820a7b035802a591b760d064342213e80ca40cae07bf219440cc80cc611dd0975c93641ff8176e89ff1465817080eeaa70b52870916029c2167821e4a6f808028b4643ff010f109100916043382b3811ac053847fd01cb80ec40f1703e703ee80fe407fa03db21f990eea9013464f827f80e1c8e1e45dba1ac00d64058202e5036ec0d6204fa0206a3df9082005410c30a8538200a2d19189e8a66052f8219c122e0b3e432101469127c040d46afa1ac50d6886b0035901ad41c4e0e1e06fd031d90b6885c902e5064a83ff03ff851900ffa039701d881e2e07ce07cf03ee80fe40fe603fd03fbd5266847e03f32a63115ee07fe02c1016000eeaa8911fad089711af0c4e43ff01868176e85c214b2a295c13fe09fb028101ed91efc8775424f0225c0a2c193c43d2a11a111ae8ac602cf02c1c0a708fd642a0813d014f60a964276a1a110c0a0c1f46570602018ee06a506332309c30ec10050ffc295103baa64f10aca28cb046ba235908200481044b81291519e841a026521ac5528886b20268176594a7a2b1821e4a4f54a1c1885192ea52a39000608062726021022c351d0ca4065150b306b00e1d26cf080305a24b97867dd50b2853e279704e009f30a86041f015391a0c86844329032b80cc80cc611d4126c8200a2d19189e87fe047da1b191b1c8d8f436421ac00d640d67035a81ae80db00dbb037001ac40db40df7036a01c400b68901302e4817280fcc857e146e01dd50a0428f90206a24f812fc043c45630159410ec84d54291028f818ec8f7e463b8a405150c2858542a21850efbc1001189c880e542d219510c28065503540c668200a313d0ffc0412040787164083428e654742297c51c48520027ca31d909d00c8642c828c983ff013e9471c1ff809c004f914298f7e862721ff8148e8f7e46438974942cc10050ffc28cf5465a27fc13f607b647bf21280081a841a0c4f2273c2344100511ae88d64208216c83ff02c1c38443f5a189e8ffe05db059a51bec8df746fd21ac00d6406b5035d01b000db00dbb0370036381b4e0e1e035a0404c42f828ad047da2c58162e07ee45670b3f823c0a29d145e04ca429c213404bfc3ff812fc043c456301598159c05f803fb01fe00e52075d078781f240fb207ed07e3aa24115ee058202c003b990fd2844c11af04014627a3ff850f40ee6544101291101e0410043b29fa914be0522143f8c768200a1280112e539e080284a442080241d4a28235e1ffc05021438821d909aa8a3e07bda150430b8a14e08028ffe02090203c083404340252214580a70a86542900a14c7bdc313d1ffc0c764523aa1690c2404f944e78241d164c1c220fd31e060407040082a722a594774853e3d4525c2189d0400461707818407411302c2c22dce53410011ffc05f80b34a1be91bec8df746fd235780d6006b2035a81b881c4e0d8e035a014e1474c0516047da9811122e04880325272980c240ee64281270d827109f910bf205f80b34a17680df48df646fba37e91abc06b0035901ad413fe0d6e0360836580d9c06d5036f01b880d7406c0036c036381b4e06b4029c28e9850168a2f047da100510ce04360206a25fc127c132608028ffe07a3a146912fc0476024089fa81dcca7fd425d0129109aa080f10ed040147ff025d9106c08764206a257808228f7b453d09bd84e86a702430481794126c23ba45bb27990328c100508d0841a043b2135512bc117613fe9f8a09445dde08028ffe030d09e381dcc884f13d38990d4f9e053843712371d4c068d5e0359012880d5c0d9f1355840d8200a2d194f84097a425e22dfc094427c446af01b781c0e9b52080286ae2eef040145a321b391b3c8d9f4368235780d6006b206b381ab80d720d6f06df01c141b0e051a423b0120408d0841a0206a21d909440be70208a2df85fbc9cac0802a706029c228bc4f2a86ce4368235781ace06ae03628361c0de208fb4244011a13324235a08028b4644bd212f14e14893e0816a65285a323ff84ece841d11d3210984b2406ae435a235780d6a06ce036f01b881c0e0dfa029c29dc54ee605b442f802fdd131c0977481683ded4dec9c0a127e05e84cb7040042d12990d0a3485b5023f099ac16ae880e42a1185c87ff09ca50b6a272b13a183ded4eb82754029c21b893094371e17ce095e025e21b391abc06d206d7825f826ac10051ffc07a953a0025e9097884a20258810350d5c8d5f46af01ac00dbc06ba028d211d843b49bd83d4423ba4e05040147ff01b391b3c8d5e035801ae40db20dba06df013800a348476023f021d9106c041a04f703ded3d4423ba4ddd093f02f426678200a2d194c86a706029c228bc4e3085f002da21be91bf48d5e035a81b380d68097a4c4a04bc820029c2812f486ce46af01b141c4c08fb448b819290c241e06040721504c2e4991d131c0d5e07038bf783712371d4c068d5e4c9704004236296484bae080e4543011540a9c84614683212340ca475ba189c86614663a19480cb00d2f06a701a992ddc10010b44a41e05aba20390a8405ee04ab818580a9c85c846832194834ec1005168ca6cb46af01b380dbc06e20703825e909788538425102dfc0a348bf7423b02f9c106c040d443b2357d0d601aea08028b46435701ae40db20dba027009aa909440b7f0206a9abc17eea6bb029c29ab46e3c9ac11b3c86d043580359c1b7c0d87028d211d808fc04814cf526ab080304014382a1ac81b3e08360979040142d122d191ffc260304bd214e11b3c8d9f436821ac00d640d6706b7836f80e0a0d87028d211d808fc0481042f899e817ee8b7e020881035106c0434020d027b80f52846807bda26b81dcc84fc051b899ac16ae8b8702e282e18133e8cef432a81a00115c279a080285a24627a3ff817ce0646043b220d8083404fa023403ded1dcc84fc0b84234d9483c86580657a3ba84bd21b391b3c8d9f46af01ac00d6406d2036b01c15329c2f9c12fe1326474c86ae4358a35780d6406d507038369c4b48132617ce05f0041b016d109688df6435806cd8359024f81b3e26180979098e049f02fdd4c30732208028b46530909868474c097a425e298bd1abc06b9037d038984c3085b44407817c0173c04b003252245c43b41005168c855106cb01b780dc40dff0703812910a708bd704078146917ee847605f3817c010ec85b4435d21ac06fb42d190aa297d208028b46435701be8081a89660b690b4642a881b391b3c8d9f46af01ac00d6406fa038001c152f6c1454093c26030a7118a1080306e246e3a35780d6406ae06cf88e984bd42c78085c0c7b46070112409380480429604c5835721ad11abc06b506ff8381c1bf40bd702da217c05fbc1315098889ae097d061516af04d8024c84b9823621790182c16cb42b6a23f8447c514c200470c82d1411b1084025d7023aa229d1d3c1001091c0461422a880e856785798328a1951195e8652032a819601a8e06a8069b25bb846ba23590898044e12d088fb87ff096747b3c34190d0886520657034bc1a9c06a512db0c66826c012e5097084993c7305a2464b818810c4286162c7721e1443706b21b1d0c4f45230192411f69fe30b4106a8432a865486d70371c0994a5a20a710bf745f3897f8291097f845b040d84d78129825c418585abc3ff849320ee642480961d158c0fc752c905cbd2474325c181e18860b4486514657a19480cb00d06069b02a790a9c853e02a10b5792568944d08ec047e12bda404d0e1a8e1e46af01ac80d62121c207923a35250094f8273e0b464627a3ff817f485fc45e382ddc1f8e85b442e1093441e8e8a2f02f48956924388425046781ab90d628d5e0359036580daa06e206ff8369c1c3c24ab0a710401421e235d91aee8d5e035801ab80da40d97036b095384a84103608008896040725b9d0ca2858c032901aa837c08a26064b8303c63dc1005101e043404a396b79295047d4168c8c4f47ff010f11aec8d7746af01ac00e1a06d611de03d1d3bb88b4642e482fb80b688b7b477b0c4f47ff04871119e0466035721ac51f8e8d5e035901b240dc40ddf07038385c1c3c1a0c1173814e10c900c764483a2c982c2c10011ffc24d7525324871108c042503572357d0d628d66435a23f1d1abc06b003590359c0d6a06d5036f0381c0d9a0dbb0703036381b4e0e1e06db037e811f690130270093c01e8ea3b349110b464e2c821b812fe24e95271a17244b3c2d19189e99f505fda7b9c0bd27766168c8c4f47ff017240b6885f64ffe87b9d0c8c064807bda14c84f7c933d253414d42026a179438821ad43644136009308f22168c8ffe090e21ab91abe86b146b321ad11f8e8d5e035801ac81ace06b50703836ec1b1c0e1e06db037e811f69013027002fe90bf88b7702da22e5c0b940488048b027d83ffa3dee135e663e1ffc24aa1f8f22f018ed172f4793070d0809847d45fd441d80d8a070d10bca404d10ac26bccc341be91bf48d5e035a835d80d684e66184c319a4824248242220123808c48661466321948195c06510342248a820023ff8158c1f6d1f8f04005243080e826c0126025cc3ff81f8e8a860563854e82d123ff847a823fa11ea83d1d483c24291225291d016aea3fd122ca90603d4c1001189c849a025ca25bd0a5805260294812a0082c082e0230a19850cc486520653819900cd2067806a7033e8202e890f44df81391182e0b2e18cd0b4647ff0170847fa04aa02da21ea512de85e80497890b80daa0e0702fe229984cb410010b448b46521882d5d0b84080e432a219540ccc10174242023ed0d8a8d8e4364235780d6406b50703837dc0e2005b44809817a02fe412680972852d48590d5e0362a4158200218242abe18860b448ffe120d82d5d0934240a425ca37dd135e06b2120b07a9823621a65481c903e1ffc241452058fc786fba1ac81b1c043611f70ffe12010fc7823f23f6824681150230c8fec20048f990caa048d385b0ac747d90b4647ff016d4093405b4425ca17c8135e1ea60800955e068302b1c0a84153a135e094f0971108a1a6d040047ff02b1847e43f1e08008ffe07e3a2b1c47d823de4407215080ca290bd0a9d1df9468328f3834242dd90d488ca70d390d2f434ca19480caa0661033301185114c405e080085a2440721945195e8652032c034181a6c7d824764100209b0049811de212e519bc86714329032b80cc80cc647530432133f0ac73bf304b942d12337919be86520653834bc0d380b574304814f85bb428bc4cb4136009308ed630401002189e9e2805f38c76824684628200212e52abc337a19bc86714329032b80ca20664066323aa82b4057184072405d114c048d08c30401442381098206c11791ccc1ab90d6286b446af01ac80d6a0e17070f037e8d0641005168c8ffe030d08d410b180482048304e7c46e81c5a021e21e691aec8d77435e235780d6006b206bf81bb01b9c0dde0384036181f8e88d74234a14101ef6a01103f4a2c9808ba880f1056015a1056c313d1ffc041d0427810942438879a47e3a1ab90d628d6646af01ac81ace06c906cb01b540dc40dff06d3838780dda22cb029c28bc018ec8b2603f4a29ec0b00060a0b97873783dae854d4573856a87ff08cfd1abc06ae090e071680f348ffe07e3a68251ffc0532028203ded2dce844c100887e986bb01b241b2c06d5037101b980ddc0dff070381c440878846c46272313d1ffc041d0427810942438879a47e3a82b00d628d66435a21ac81ace06b506d3838780dda0dfa117388b2c0a70a2f0051b031d918ee1f9107a3a144409b00498025ca337919be86704338a1948194e06550657019900cf00cfe06978353819f4068203528405d18cc8c96052f2121445ea09bf04e3a1391110e06050305015c83f4c16890c2809e6430f212a4b6642d19189e85510633819200a440bfa42fe225fcfac43139189e8ffe028801464145e0c7647a3a321c09b00498025ca337919be867143290329c195c0d4e065f833e80d4a0c66464b8303c0c4284e642c0044887ff014c80a080509023283ded0baa090747ff080440fd28b2602b420b3832a8d5782d1231394546227745df81d800f9807f010f08886d109e121c43f221ab90d628d5e035901bd81b1c05a042d0a16504446858c02c88217cf2ec313d173e2292447d01438143c0ea603e6823bc43c22296442787bb83ca47351096a20e842821f008627a85d0189ea27c10f08886d109e121c435721ac51abc06b2037b0381c1b1c05a042d0a4af817f4a2234647811d890cc868509c4212042ea8eaf907e0c4f8200a885044a0844002208110811ee047c03b08102408f20e9f4282011a90d828d8646af01ac80d720dba03868371c1bde070502d02168544ae0c4f427c214e1191c064218ed0c4f4324828f818ec88764320015842fe4313d43c2221e1123a1438143c07b9428220e1822e040d910da213c108c121c43572357d0d628d5e035801ac80d9206e2037901bd81c0e06ba03740375c1b1c06ea070f016810b4292be08320888d08ec0591090ca4c6d0a0807ba077b83ddd1ef4205e0f7908fb50db212300a64050440210c4f458b0805c2d0c7168442ca01710ae214110dbc86d90a087afe080085a244ef087ed0a740a76053b81d541f0c0fae10f088581083a121c47d321ab91abc06f60703816810b42859402c602b1c23fe40f642fa21a110f083bd81ecc07b203da81eb842c0884f090e21ec10d5c86b146af01ac80dec0d8e070f016810b42a13e42c881ec50b000a7b3a810c4f42a881418402e05a042d0a2c5c439488ef031b085f10dc48dc646e3a35780d6006b20357037981b0c121c0593a227846bc313d436ca017028b016810b42859210dba48710d5c86b146af01ac80dc40e07070f014e1257c064918ed175c31f9209702d0216854360121c085c21798627a1ab90d628d5e035901b881c0e0d8e070f04af811f685990246031d90c8414e208028c4f422001104088408f7023e01d8408f2074e4283011a90d8286c246c3235780d6006b206f381c340db8070006e3837bc0e0a05a042d0a860018ec86490597814e10a2a70aa189e8642063f04ed827121778627a1438143c14e238b419fa11f70c4f430d085ad162c0b1703ae016850dec8d5e035704870a4f41068206c10010b44a13c4493812500e900efb03c201e280f1a215b0e2d08570412e20920b4104762d8f0c4e420e8213c24388eef43c0a1ab90d62896f46af01ac819bc8671437b036381c3c06520657016810b428d4e0352884f908ec0591090ca3c19190e05803ccb0c4f49232090908008480426c87cd03ca2213ce6a484b108ec201702d0a16442d8e884f03cc03cbd40bc3cba189ea09702d0216854242884f090e282411e6e06b142c820e98e2d20928200a110011ee07610204823b808f20e9645078213c23ea08d74360a1b091b0c8d8746af01ac00d640d67035c81be80e1a0dbe06e381b402cd219f50dfb814e1097884d210ed04b510408839c1d5e83d20d828d8646af01ac80e1a0def0382848102d04313d0f8a209702d0216850fca209b42c808249243886b143591092881205388627a83790a1c0a1e0753080400a7086e2500a86e48627a827d419a209702d0216850b202092490e21ab90d628d5e03590381c1b1c0e1e095f10858200a2d1910f40440044301c581d6e07650204082a50b2020b802d0237b90df086b006b3837381bbc0708038320ae82ca07e4d107e057e06171d7685a321b980ddc0e070707882b0408c15c6168c85510a6a054085a3215440b428dee4358037381bbc0570456fa17002a04826d10f4071610088759904c8825c2d04824c0b4286f646af01ab824387b3e4120139342451e338627a1544083a0846090e21ab90d628d5e035901bc81b1c0b27447da190809187f8a0b448c4e423b023b811de047e100b816810b42859402c6024180b222031502e248710d5c8d5e0703815f83f0e20671030a2ffc1cbe1ed71faf046c423801fa114f60ac702a091a7902e281751c9c85803845041d3f270fff0b63839980e780e7e074381c50409e859402bf030b82e6e05413db90fff02d0237b90d6006ca100881cf90b22044c120f1ee90c210c66464b06218200211b140628af7058381c981d5c07e203f0a30b8391c1c950305030fd08ea8d47428e01161017c3ffc405639ee0ca40cfe04f3212a04074805c0e4c0eae07e701f880b4085a142ca0164440320400423621f853cdc1c95023aa54dd0a8c203a15f41f86194e353e0dec86f846af0359c0d5c0d7a273305803da107fe0f8021074119e04650ffe03fe80e5c0762078b81f381f7407f203fd01e711efc87b643f321754fc9c2b1cfbc42d19189e8ffe07ff815443fca86020603816b40c6807f943a221094243886ae46af01b980ddc06f2037b015000b428571164f0401420c9fe2890e86f687ff07d55084a121c43572357d0d628d5e035801ac81b2c06d5037b037fc1c0e06f406c703878257c1fcb03cd21e5020fe1682189e8ffe0fda038f80e9a0ef607af01eb40f6407b407b701ec11ece87ae03d6217540b4088fb42cc82b1c18ec857e063b9f6c87ff07e240fec072903ae83c3c0f9207ca03f683ded1f8e88fb42ea8121008d88ffe042f871640f5289af0253028dc09708cde43290199019cc0676023aa133112f684c002171c098563815f8fbc42d190bd20c8642fe22fed0b7805c90b690ca70ccb1f7e0b41054130b504004236221ec10fe047203ac215f039bc060a15af0c4f483fa287c08f4063606371f5e820027db1192e0c0f0310a351d0d4a86520657019440d081df9101d05a24627278110c2806160633235390d508652032a834180d320a9e429f0b5785a3215440b34856105fd217f116ee0bd744a3898f8200a2d19189e8ffe07ff839980e6a0e76073b81cf01cfc074043a081d081d0e0714073721ce90e728e7b42ea87c211abc06ae036281b480df4070d07130103511f6881e024207c340b408dee437c2217c0d600d67036b01c183e449f0c063b22f9c0c948bfa42fe2172816ee16d21ffe097f039c2263c135e04a6051b839bd09708511024c0337919be86520653819900cec0675083da267d085c6fe221108c770617015f8158e78120dec05a042ca030b80afc17590f6e21510ebb43ff81ffe1ebf428501c840ea20efb07c301f200f9487cc03e8839dd0f2887ae43dca7b543dd485d50f8b0d5f435801bd02cd47b8c3e2c16f80b782fee168c85e805fda2dec264430b80afc17590f0307b643db88594293d057a4f65a1160f05c10010a88203a0c140a7b3adf0af7058381f151f1c85d5053d9d45837b235780d8a1e0711f71737057722b3d1a2c868c4329019541a8e06a8061fa303ca9fc5cbce9a43ffc3d580e66039a839d80e780e7e03a083a1c0e280e6e439d239ed0baa7ac2091423ee185c057e0b9787818e9a410053cc678ce158e057e020027a750a7c1ea2040725cbcefcc1689195e9e06432c01858cc8410010b448c4e4f38020390ca286544657a78190ca40655032c018500c2c0d370354034d818cc8b574607812680bc82dda080085a24627234181a6e1df9054b220390a8406544657a78190caa0658030a01aa01a6c0c6645aba303c18f4049a16ed048811f70a862de106520cb30c4e4328a19513c0c8652032a818501a8e06a80e400c6683290d378244023ed0d8c86b0036014d28a7b0abf82d123139177c05e003f5229ec158e0aae48f90abe8200211b110f6087e043f81d611d2e8a7b02c0018280a220ad64272a1a450cb019fa0b448c4e45ff02ffc0c0207a647eba144409300580027226b5461fc10010b4484a8025493cc865ba1948328c787d15ee1e0807ff04e4d20788d5e035702be83c481fa6217c2afe168c8bfa45fda17c8b114100510ce040d422705d70234c3ff83bdc8718077d01e101e1e87890777a3bd93c2885d50f03103c46af01b1411f684840f03a2c1c0f028f064305029ece78c164063b44e4d122e527a0ca29c9a3c0104004efb877e4101c8c4e4328a19510ca4065506a381aa0ef8420fc150c153a189c8d06434221948195c0d4e035283199192c18821ffc1db103fb01fe00e52075d03e481f640fda079a47bda30b83b8417370e4e0775c9c9c1ac86fbc2fe917f685e902f4031d90be016d208008ffe021b01ea5094c0a370407211640a8c09e642bca33f919fe865206538351c1a2e0d4f061fa2b3d181c54fe080085a247ff02e9c0ba20b57434c234d9194e0658067f832bc2726843603d4a1298146e75e63ad8903c46af01ab80d8a08fb4e98012103b4c8f3642ea87e48236216893b1e85d505d3017400f24879d071b81d281e4e079803ca83cbd16ae8a7b0697a1a650ca40655068f0199839be11d6080085a247bba1c981d5c0fa607e703cb9086c0c2e05d3817441e9e8b574253028dc0d308d3646538196019fe0caf0bce89e686af06f686538cff8200211b12e6e1c9c0407210f810fe15e238d230fe0cc811d63aba313a189c903c46af01ab80d8a08fb4242074c03a629d3f453d8217c086c1d4c0eab21c800ea007c1062b83c9d0f5a860a38e31d53430501ec8ea04313939d21d4243ad01f5818ac1c710f3105a242d4039581d7c0f3643df21ed138d20c2e03050c3f8ea021828e78c3d78e2743cbd1c9c075803e301fa00fa807ea03de25cbc185c1c9c020022b1c0a8251523a4c1f8608028b07048b8168110ce0def4206a1ac8089c0d8608d306c5047da1210e91410b823ac10d80f60872603f101f100fc8060a020021689391c1c950e6f073c50a740a7e075703cb90800846c42d12313908ea880e42c7022380a240ad74300073e90ca4067c06a38139539000c3f4a9fa30b80d5089bf432a867a82d1234bc0d3a0b57430a812a8151c05c842f70f4f8200211b1392a1cde0e6f811d510f6087f0ad9040042362215c1c6e8e3f438f230b8146e09af02531be582c71cd6868f2347d0ca40ca706a701a90e47c3258c60c72d4206c1828111c15b6189e8fff0287028780fa40e7743ca2283c0a7086e24c878dc784ab09e68382a456425e414b831041b151b1c8d5e035901b380d620df70b349845851f8245ce42c100133ee8d0643290194439688412101d04014206a1ab91abe86b446af01ac00d6a06ce035d037e80874966904af04bc82268128008d086c146c3a35781ace06fa0368059a44bd4194537c08652064b8351c31045cbc37c472120cc88cce4329019601a8e06a90e40153f8328a6f810ca40c9706070351c310c1b880de406f60cf885388200271a4101c9be0464b83038310c6f8040741f401f7c07f407fb9c4e8200216890a7807ba42b5230b81a3e96df187f04004e34830fd185c07b807bd06f802e5e716e08008d474352a1948195c065103421c5b8200233790ce48652032c019440d0a1be2101d0a0f330b0401421b010d0a5bc11d811de1bda44fb814100a0c0a0f021e1c218b9799f78236216891ffc079d071b81d281e4e0798077781e541e6c079a458383cbd1e5c8ac702a0829ec386604754332219990ca40655068301a64a77c1658b89c5c1916ae8d0643290d2f832a8199823ac3ff8160e3f1e168c8c4f42a88166918ce0c8f282f0672432c06858b9799f8820023ff81ffe0e66039a839d80e780e7e03a021d040e28073a439ca39b9160e073e473da29ec0c1405d5061705cbc187e9be22abf0ffe07a3a1ea51ef68511026c01260146e04a6025b2337919be86520653819d80cea099f48fb84c585a32313d17f68bfa42f882f98b11c1689189c85e103f521ef90f4887aa4305030b8094c04d8051b830fd22961332361a337e107e05440a9b0651432a219480caa0d470354153f87ff8683d160e0584032806f4d08781d1208028b4647ff8154434fe843c073301cd41cec073c073da39f80e820e87039f229ec37241a1346af01ab80d7206d906dd036fc1b9e06e906eb01c280e1a0e2602a806eb117cc0562441b810e5151e852202e7064a8200a313d18ec851902c902cfd1bde86f9435901ad41b0c06e50234214e1112c08970206a1380373008370ac5040142fa017c4148e8619041b04f98200a313d1ffe0b36059786d590df48df646fba1bf11bf48d5e035801ac81ace06b50360836580d9c06d503710381c1b7606e0070b0369c1c3c0db6035a011a118ec8887044b01204112e14d74206a1ce509c0060a04ff81584db142a1c0c2a05c8461fa1a750ca4351e168c8fff05fd217f1173e0b7702f48129036ae0e6e4bf50976825a9a9a85a32313d1ffe1ac00d9c039b90baa05010d9ea35780e1a0c76428c86cac0a708dc743590361808d0856105fd217f116ee1b0c42e105b4836081b8808d084810d9594d785a32313d2cd20bfb45fd217c40b688bcf05bf831d912f4870d46af06ce8200a2d19189e8fff0737217540a021afe0d83831d9362885f102da22f3c17f685bc064321c450e248d5e035801ab80d846c02168c8bfa42fe22ddc0b6885c20d861ad08653867587ff8221c112e073943051ade8200a1c351c3c8d5e035901b040d620468444b040d8200a2d19189e8fff02a88203c35a88d5e0360836580daa0dff02342221c112e073943050158417f485fc45bb816d1128e05c2021c06b7818ec8bd7470fa263d1ace06d412ff0fff063b817a41cde8511024c0602009cc953f4b6f8cfa836c836e81b7e1acc023421b090d6006ca120f0b46444b813800ac20bfa42fe22ddc0b688b9702e5013e40870291e08028c4f47ff8381d0e0887054383235780d6006b206b381ab80da406d906dd036fc0e14070d06cb81b581b0c0d9f0372031d908d08519044382258112e14d74206a1ce509c0060a04ff86a081cdc85d5021c01005168c8fff04bf8291d13bc0836027ca18480c328c3f42d60351d0d48894703290329c131e0678067d039bd137e051109cb1669025e26114bf4c313d34dc1a624703a1c150e0c8d5e03590359c1bce0d86037201be008d084820a6ba5de059fc313d0df48df646af01ac00d8206e20d09a1bd008d0859a432494d78d202695408780fff039a839d80e780e7b473f01d041d0e073e4cee0e6e8627a59a417f48c8f02cd2379d0de886f546af01ac00d6a06c1036701b881abe06e10234212f1308a14d744d30a478627a3ffc08780735073b01cf01cf68e7e03a083a1c0e7c8ac702a0829ec2c960e6e4b3482fe934268d5e0357036fc3442046846c321ac81b8e0def059fa4865120c585e189e8482059fa37bd0df286b2035a8367c0dca04bc4c228535d134c0648148f06c1037b011a109042cfe1ffc0fff021e07408aae02fed2cbc2fea217008fb4c60210f133f6040146bb21af11abc06b2035703618081a889611af041a08030476024419ec853d82b1c0a822a5a168c8c4f45fda66645fd4313d0aa205a04cbd8b3f83210b2783ff03ff833b20ffa078b81f381f7407f203fd03fbd0f3898c0457b82c1c1fac87e642a0829ec158e592e189e85510cdda1940207898c045838357832dc673e1ace1b92122e086e021e235dd1af48d7b43580359c0d6a0de6037c03838cde41b091b0c86b00359037981bde070509690b3f87ff03fb820ec040145a32313d0d5c06fa03868404c08788d77435e235e91af686b003590359c0d6a0dbe06c301bc00dc80e0e02342235933280bfb45fd2219c122c040d429c211340c820c76428d217c00bd016d22ab8040142c2a1138c50c34d85abc10011a0c86854329019600ca206720407220fc129c12e20ffc0ffe025a864f1090804760cbe193886bb2634cc88c1220cbd41908a394313d0aa2103c46af01be80e1a10130c6022bdc160e19634cb2218d4257c87044383242080d600d6706f301be0164e2cfe2cd25f06189c87fe07fd01cb80ec40f1703e703ee80fe407fa07fb03f590fcc97c1453d82e7c0a820ac70c4822a590b2a0d064683a1a112e5e86520653832b814ae066406a70347c0d4a126c463321638181c056a4573061d88fa99328583845183ff03ff81fdc0fef481e235780e1a1013322507fe07ff042e82026192b07f7064487f7c1ff8322e0f1707dd01fc81fec10b8047da10f10d788d7a43590359c1b0c06f80c7e21ff815ee07e642a09915832804af8c89463c532168650021e235d90d788d5e035901be81b3e624e0ffc07fa085c190783210b3f847da42e82026103c46af035fc08788d7a46b381b900df063ea11ae84820b4304014c4821650167e890602c9042f10a70852029a507fe08fa85fdc2efc10770c5f83fe80e5c076203e701fe80f6c8ac70c6da2e7c318087fe058383f5913fe0a7b0b978a9683ff042e02eec08fb47bf211f809f818d23181139220270c4e43ff02c1c1fac98904617018280b2a0596093621991199c8652032c0351c0d520c3e464b8c668bae08d68328059a42eec172405fda2fe920788d5e038696168627a225811ae8b070c5582fe92c428c8f059b031d90a325b9e168c8c4f4a9322cd82dce8519063b22cbc191e18a02d6b0867081b0b770bf904592fbf045c025884f983290351c61fc10050aa204bc44bd22fed17ae893e2eef1669025e240ec4bd41001080287fe07ff03fe81ff6072e072f01d881d8c078c03e703e781f7607f207f303fd81fde879c4c1ea14f814f60fd64c2c820390824186903baa283c160e043c46bb21af11abc06b2035703618081a844e11af05a24281011582ec6861505aba1a61291e1a6a0ffc0488023401dd5158e0502041f05cbc2a741689194c86564657a329c195c0658069301a341a6c0acf05aba1854577435d90d788d5e035901ab80df40d9f0200a2d190978897a4259012c40b6884a2081b040042d121ff83020077542810607d174c05d005aba34bd0d328d364329019540cb006610333032bc3048126c424702039107c045608c30400422a0123408c2883e101d040042d125cbc0a9a883e0407219450ca88caf4329019540cb00d470354034d8b204283c158e5fa2184e0615063322d5d0d5086550d3305a246a721aa10ca40655069b81a6416ae85e516ed0b46425d02e5c08228b7a0b690b36120f04bc420e045d821e210051aec86bc46af01ac80d5c06c506c3023ed08d08896021a840d82588257c523c1ff829ec17aa4242011d82fba8452045b83df913f60c2e2ec717c145cf82a591a0c8d074b97a1948194e0a570294019901a5e0d4e06ab049b10b448c4e43ff0217c086c0f56455fa17b817bc0b57463322c780c0c5dfe20ec040145a321ab80df4043c46bba1af10d6006b206bf036181b3e08d64234225e909788b0702080103508a28966025085b4820021ff82f388b9f05d3017402eec0f7e44fd830b82eb2057a4ba30116440741689189c87fe054b234191a0e972f43290329c14ae052804ff834580d240d2f06a7035580f6c977e4229015e915de8c27030a830dc159e8c6645aba16340bc831ee20788d5e0362823ed112e5d760a7086490b350836081b17624200a2d1908b8103c46af01ab80df4040d421e21af10d640d9f04bd212f1094404b20b690e1e080985388bac857a883b01b142e9488fb444b011a108788d86435906bc82d1234992e6e8ca705d3017400d302d5e0ffc174e426e013783ce41ff81ffe0e86426e8e6e8200a1ab8081a84b12bfd05a2462723299195e8ca7032c034981a6c0aee43000b578627a2fe9191e059a483b0de78349234990ca40ca706a38353c2a7e8c970c4105a24627234190d0886520657034bc1a9c06a50a9fa18a4b1fc313d17f68bfa46478166922000de7437aa31d91abc06b5032081b880dc20538426a0a47846716e782d125c000f3a0f264797a30b808b00a7b02bd21a4929e6349a0ba02d5e0b1a319a080085a2454b22a5d0ba8083f2799040042ea85bc114f60fd703de21ec508b0051c0617015e91a4c96de4653810c0194c203a0b448c4e4b25a2a5917fc0bff0342230fd195c1a9608788d7646bba35780d6006c503650241c47dc329c352416890d248d264693a1a550ca40ca7032a819601a8e0698033501a04121e89e64297012a4187c860916af055a454b23439194e341e0878840146bb21af11af48d5e03590359c1afe06c506c301be011f685a1424105348234c25fc4c7c10f1189e855106bb235dd1af48d5e03580359c0d8a0de7038001b9011f6859a46338323c0c9205fc429c228bc5ebc10051ffc152c0b3ba14e41dfe07da43ee03efc08140fa74563815042d1c8a0f03cb215f8b25c1bd9243a23ee189e903c46af035fc0d8a070d047da10f10d788d7a43590359c1b0c06e4037c02cfd090405920483011a118ec85384290045d87ff059700fec07f8078781e200fb20fc74563815040afc164b0a7b059983cd42d19175e05da0b690b46442f82afd0bd805fc45fd22ddc175e46f2168c94e6189f040145a3258c9124c0496049701e001e2c0f1e03c122b1c0a82163a02bf0592c0ef095ab12ed05a242ea81404152c8d06434221948195c0d2f06a701a942a7e8c970310218850c2a060616af0504050781df10ef0845802bf01754185c53b22aea0bfb45fd22f1c207885ec06af01b140dd806fa0386823ed0ad015840ad49608863b22f3c2da4313d08788d7a46b381b900df00b3f42c90241818ec86480a710b464627a283c2b5a8b7f081d816d1097885f006cfa31d90d64064006f78b3f8ae522b1c0afc15eb42ea857f51e6c8a0f0ad6a40ec2b5612f220460c4f437201be0167e85920483031d917ce0648029c2283c1dde079503ce81e4529ec0432157f0400423621689189c8a9646832341d0d0886520653832b80d100d160349035381aac06a5055fa1571090c0a77054f815e915de8bff061382b3d18cc858d06070325c0c42852818f70b464627a3e980f0207e407e701f852b5405b445e782dfc0bd01599463b21e890c2a0be707a7a10c80a3c09ae0ad683cb90ba2094f02e42267d0d3c865519df0a0f04bd253006cfc5670627c10010b448b464627a29d80a82054503c081f901f9c07e14acc816d10be00c764320141982d123139189e85b505e7817a016ae8c7643d1234bd0d328c870329019540d5406a8063321634181c0c97028a0c7b85a32313d29668b0702c88113016fc05a042da237b90be006b0063b237780c7c15c2173e149f083b810010b44955c0a94a556d13ee05040283029d80a82054603c081f851eee87b0457d030b80c140c3f46a3a19480ca2203a29b22d1a2a5289f70282014182a6e8ac702bf02a591a0c86844329032b81a9c06a5021e235e91ace06f8059fa163023fe8a9f0a9fa325c0c4086214617030383de41689189c9539063322ff817fe30fe192c0c270c4107e147bba1ec115f4060a061701160187e857a46a3a1948349410010b44853a29a31526087906b0070305f68200a2d19189e855106bb235dd0d788d7a46af01ac00d640d6706bf81b140da406d903868365c0dac06dc038001c201b0c06e4037c023ed167e89060241016480a708468463b219200a44052002fe225fc08ba84e105bb8203c0b688bd7460f82ebc131e84ed128f05a2434421a250ca40ca7068301a60152c85d005d30b5782bd22a59217a1a4a0c7c05be17af14da081b14e002da217300be00624431f0c7685a32313d0b7c0bcf03122191863b4106823441764175c16d2119c04810a71114a0ce90b7e05bd0bfb820d045d87ff029e8299214c443c4252cc1e0e8a7b0f050ffe03ed23e9d14f6149f0fab0ffe0a5321504297c3f1e0d6406bc087914b303c081f901f9c07e1453f13d0820d023ed081a8d8e435906b18583816810dec8dee46af01ac00d8a06ec06ef023ed0ad0044c02c88adf8a29052090bd80ffe0a3d03f1d14f65276160e14180b410400423623ff80ff00f0f07e3a15f82914106f4243010c0101c8ca6432b2329c195c0d26034682b3c577c1a250d148ca7032a832981a2e0d270567941e85a323ff80bf88bfa45cf82ddc28f4141f28d70c4f481e235780d8a070d047da31d90b245066160e2c9e0df48df746af01ac80dec1219167f0ffe03fb01fe01e1e1077020021689168c8ffe02da23f1d0b840baf0563814f816ae879a4697a34d90ca406580683032bc0a9c883f101d0b4647ff05050283207f603fc03c3c2836142e02fe22fe916ee0fc7429f015f820ec05a245a323ff80df40e2602da217080b940b57432521a610d3485200653832b81ef68d260346830b8159e2bba1ffc05ec05f381ea50864106f4344a1a29194e065506530345c1a4e0acf0a0f215f87e3c100115de88af101d0ffe053d8fc7859fa408c37c417f117f48b7717af10760627a3ff80d8a06fa0713023ed120c0482021e21af11af486b206b3836180dc806f809ed01fd80ff00f0f07e3a2b1c0a7c057e09f8a17b00c900be7029c21ea50a08043207bda4d8055fc1689168c8ffe02fe22fe916ee05b442e102ebc0b940b5743cd219290d308501051b014c00a4005220653811a11ef6936e0f5305a042c882bdc275213b203f0a1e040fc80fce053f13c88200216890a8c0545040722d5d195e86581a6d05a245a3217f117f48b7702da21708175e05ca05aba3cb90c9486984280828d80a60052002910329c08d08f7749b70f4f8627a17b00c900be7029c23d3d0a08043209b08f77853d814f81e0e07d5078303f5c0fd4059602a084e611c0e8e0e46af01ad40d5c0d7b090e043c89ad84090272210bc42c9042e047dc3578386c1689168c903c46af01b140df40e26047da24180904043c435e21ac81b0c136a02fe22fe916ee05b442e102ebc0b940b574797a19290d308501051b014c00a4005220653811a10f7887a8467f81148185c04a613cd0c4f42f60192017ce053843d421410086407bc4837a30b808b0068a42bd21954693c2118243886ae46afa1ac51abc06b0035901b880de406ba070303878995c11b12080104608248417c20f6907e08880444c24d884de095d04b08267c91f008f705a08821a2b1c26268846090e21ab91abe86b146af01ac00d6406e203790381c0d740e06070f04cad0b2849a2168c8c4f459fa1681160e08cf098d831d924328640032102fed0bf8853842e4814842fb4313d0aa20c670593a11d8120c053842910876823622d19189c8c4f47ff81544257e858802ca011d5167e85a0450b814340b180af7058381f190a8211f5021e235d91aee8d7a46af01ac01ace06fa0386837980e0006e4096921648120c0c76493d02a591a0e8ca7032e8343825bc8bc70839a2ab9156e12df05fd22ddc17ae84c010bd1284189f0b464627a2fed0bf885c902f60192017ce05b4429c23d390bb449fe168c8c4f42a882c9d18ce064005fda17f10b924b1e135c267a0954203a0d8a0702047da10d82fb4194867f411b11f2e0fdf08eb0541256f0b464627a1788178c17f208d8872203940475823623139189e8551093402cfd0b40858c057b82c1c23ea11a7023aa285c0a1a0efa07cb018b40f8c92734320040f11abc06fa0938210f11aee8d7a43580359c1bcc06e40593a241824f40a96468321a110d0a86520657019600ca20688069781a880d4a0672093e82fe90bd8064805f3814e11e9c8a0f08ac226bc793c2d1916ee11ba0b690c4f45cf8175417f48f2743240283c29c42fed23548b9f217f0c4f437d01c34232031da08d887fe03e701fc823ac11b1189c8c4f4911811d50e440efa07cb018b40a8211f6420e848710d5c8d5f4358a1ad11abc06b0035901ad40dc40dff070381bd01b1c0e1e06fd0491515ee057c02d0a1f190b220590210b0a97468321a110d0a86520657019600ca20688069781a880d4a0672087ea2d19189e855106478192418ce059905fd217f111f68b9f05bb816d117ae8a2f029c246e8119e07c642c885a1823623139161e058a03940150490b43578362c1005108c0425081b0c4f46c70387882a41005189e91f6420e82118084a040d435721ac51abc06b207038387823fe0a97481ea2bdc173e05a145fda2fe90c800c8f18ed0d064683a1948194e0688068701571155c85ec210711e8470721ad41af610f20d1086520d0d046c48f4a2c1c20868a7b03e301fa023ac42dc2d0c11b1189c9115457b82c1c20868ac702a08469c08ea8efa07cb018b40f8c91ce432903418152c8b9f02e802e9817f4906748d4a1a61194e1a26168c86510344034bc0d4411aa48d482fe9173e0b77054b21a110d0a8cae032c01a940ce411ba083b85b483248538820021ff80b840baf0836a3c9d0c1005010310a20390a5a083f025c22538082c0bdf157f05fc42f60217c55fc11b1189c8b0f02c481628233e0aae45e39127820021a191a1c86520653819800d10069206838157515de8aee454ba2098185c116a08d88b464627244b808ea8a16050b814341df407c648a4a2f1c179e05e902da23cfd0b84117005fd22e7c175e0a964793a34191a0e84d803290329c1a5e06750836a1264261410010bd80bee02f903d39135c115808b1a19480ca2067604cf210c4407419d01a0c04c2454b224bc0baa043c4793a1af112f486b21b3f09f7028201418141e07b843d6a3c9d185c060a02ea81298187e84cd46a3a194833b41001168c8fff05fda17f1173e05ec02e482a590b688d0642da817680ca40f27432f01a200d240d2f034e82afd20da861502bd21721082a094f10cd046c4627216240b14078403f42448c17f685fc45cf817b086042d19178e0bcf0557216d10d0c8d0f42e1019480caa0d2f0348041b50c1015aa0b42858c221b046c43bf01e1823ac11b10f840faf08eb104342362313d158e10b80872011d50a8210fc0880031d90b2441fe0c141eb60e1c86b0037a0245c2cd4313d191e059905fd223ed173e048202c8810f10f8c86bc42be01ac8152c8d8606832235d08d286520282011480d2407b84617057a823623139189e858902c5015042192043c485e21af1191e05990359017f111f68d8605e3812080b220aae4234a1fa10d0c845202be019480d242bbe189e864002c802fed0bf887e845cf817b00af8055c454b21a210ca4341a189e8c76421e24094386c41d8362c11b121460475439101df80f840f9708560410d14f6108d0f8d04014627a2118084a10434206a29ec0d6290950f8d04014627a1ca00f0c0faf07ef84241108c04250821a103514f606b143f421ac80b20059106c703878842c410d14f607e842c80164420ec4222101c8658195f0c4f436281c3411f6859918ed0bc70bf90e0746af01b14122e23ee08d88752075b8475823623ffc1cec0e7e08eb06fa46af103c829f01508836c2cfd0b18055a45639043855fa15482b0411b10b449067023aa3f781fce2d5e0b448f9607cf8b5785a324171151e85f105cb0bfa823622c381f1e11d60aa2055008290313d167e856245f3021b818ec859211f70c4f45978166018ec88fb428c816480b428466120f046c43e801fd023ac11b10a1407c808eb046c43f101f1023ac11b10f8207d608eb0ac70a990d760879040145a321ab80df4102e0206a1288087885b446bda17340d6a0e0e17f508360803040145a3212c40964040d42da21ad10d6a37ea1abc35da0dc88d6706bd043c8200211b10ffc07ce07dd01fc8101c8475432a21954333411b11ffc07c903f684758627a1ff81ffc100807f703fbd0ff207ca03f7019300c9c31da189e87fe0326832780ca00ffb07cf03f981fec31da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18775 22870 == pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18775 22870 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩, ⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 1 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩, ⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 4 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 50 0 2 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩, ⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.conC 11 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 5 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 4 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 51 1 5 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 79, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : assign p 39 = true := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b39 b43 b60 b70 b71 b77 b96 b100 b107

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 31337759301653) (leaf 31337759301641)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 1384489) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884133)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 46734814781461)) (.fork (leaf 64327403610133) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 134705007239381) (leaf 134704738771141)) (.fork (leaf 119311307415701) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 1761367) (leaf 48934106488855)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 135804653068439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905775554777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599019) (leaf 17114816747)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4227421) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4473253)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12080144436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8008fff2b61a1024131c07a007a381ea81eae87aea2d9092742a523ffcad708464024d01d641ddc0788478b01e3a9c84249d0a94866447ff9596914bc0a5f0298814c81d7e0761077d81e881f1e07c807cf81f410fa40fa603ea81f58acba0f96468b0283cacbc861a030e030d80c3c15dd429681b550dac86d8434601a380d24069806a30355c1ace06a506af01a44098c45c2428602e1c0b9005d003e723c992312566d2b3f959e87bf4100108e01d96450fa23dce69d3d687cfcbdb803770381c0e240e2f03a481d481d5e09df27e80cdba720415290a520f7e5f3f2f6e07b3206ee070381c481c5e35ad44ef831dc66dc356f0f693d918b850b0605cf014b5d6ed5075170e5656475bd3d88200a12510a948fff2b14a20780888094603b201db51dbe0770077312961173c0ece69d401870186c15dd436aa1b591b5c86d842e8017200d18068e068f81a480eb4876a434c034fc0d7c06cc06df0349c0d4406a5036801a740d22406f48c754228200a12511ffe560c4209011a008d2046a0250012840eb0078003c4a3c5c0f180f1e078f82e781e0c85d002e401dd50f0cb35942a521868a40495dd42a8c06f82a5358210ff20a0fa411054a47ff958091f7e8fc603f3539082a523ffca89455fc432314e407fd43ffca9100ff707fd81db00fa20fbe07ff82738a9d807e94296814301ffe05ca0312017441fce879942a52221897c6551d427e028389c2ecb970493a12510a94866547ff831d8aa8055b1454b82a780a5207c467ad0f550958847d825d10f9f99fa006ee02b121bd00df2074907578f21814ec0a7704a3a19c918de47490258033e80cb83d1f449ba19850d183c1a028b0289c1aae38d819662e9b909720c16376d054a47ff955fd0a9a0a9f08c7225f842ce0d37434e21a751a7c868c03470347c0d240d67036d01b981ade06e806b301b94660286ee037c8381c1c8e07521e5a01589ab1c17e927e813b7c3e24125117bc866447ff811f08ddc46802ab88e9b919ac8bff06730974437603b271fbd35402aa7955ed78d52bee0a9486646ab2a150008f84be0257a92be994c811d14493a31b8195c0cff42f0824dd0d38869d43470347c1ade0d663ca1066447ff8f9f97b323af643770158919cc06f903a9029fc9fa03b2a066b21f111fbc8c6e02380317c6fbcc67105a38c8787ff81b899682068c034c0f9f97b321d39437701be40ea44afb02b133f409ecc1f120800854a47ff815380aa00aa602aa90a492aba863e0371237191b8ecb41034601a381a3e0d6706af034781acc3e7e5ecc93d802fd206ee02052de740df20752020a92bec143e056267e807c482a523ffc1eecbeac437701be41c0e071207178391c0ea43b9113bd03f79168e54f004ef8283c18be3373270bb54190aab53c60a948bde6a7c0e9b90c0254f1454f846391a6e869e434601a401aae0d56319d0bde460b8321d1b6e868c069b8463895f65d5a71ce335f42a40eec82b1415291ffe0b0602968143083ce0f7645071385d0c3415dd436aa1b591b5c86d8434601a381a3e0692034c034fc1b6e06e606c781a741b0c0dc7034885574924c0927424a219910cca8fff2a53210c4088217c343cca1ba90dda918e2018837580ddc07c4439101d301c0e075213bd13f400ac48534053b829d80ce48947467d0197009600cd64330a24dd18bc0c970865833bd129ee12209288fff2a4603f9d172c079948c70462480620cbe1f3f2f6640f8886ee1eaa0381c0ea4277a0330b3f400ac48a76028b0289c128e89076599464f1c60016908c9419920a94d39502a53520d0ee54e420a94d48047d7d39082a521740a89a8b06068b01720a8e4079c03cd146e1a75005060507014b62c54152917bc866444e7014b4a8c886260627018a00ffc05f002f91435d141d443e0a94d4582a2d140ed9584850605070577583ce406f0f730fee6037c65082a522f7d0cca855128dc3385d0c92064a064b03fb92c14e426280451b845cf07ec87ff818941dbc07e107ff01ff10ba0054a479b2283c0a94ce176a0f34ea00c380c360aeeb4b840daa86d646d721b610b90068c03470347c0d2407f5434c034fc0d7c06cc06df0349c0d4406a5036801a740d22406f632704624152e0529a01b0b9e1fad0bdf4332a3ffca70853e645fb02fdc0c4a0670033881dc00f1807e107ff01ff1a6ca0f364262950181fac844202a52283e5e654ea00a5a050c264522d18169e07f04a011385d8c824084030e057750daa8dae43460347c1a8c0d5706db81b980d5438b702a52199113bc0c5f0643a18d819ac85381bd535ad87ff94f651e1e0f5603ee83fbd0ff4520869b2814180f3084c602964894a9eb21e900f654cd20802849447ff94f050824093f025001e000f128f1e078f94d940eea84c529e283c199719217e0a5a0d1628dda141a2c343ffca74e0ffa07fd81db40fa20fbe07df94d940f3284c40297011040a18445929d5215680ab844601dbe22499092486ee36c31c840dfa3e2aa9b2054a8200a1251098c539942080112008920ee6077394e690a18052d068b4a2fa9b8875a828614e510f9407e5944f07e4a72104944332b21ec14ad4e3e141f46e217be866569c2a19180c92064a068b1319871f253710f391402a371040042a523ffc101c044403ac03adc0ec00ec7076b01db11dbc077228dc21418141c075e69b3105443b3415291ffe536543b201e000f4807dd07df21f840fc80a0fa23b0b06926f0a56a6c50508030f4e1782a52283c17bc866447ff94cd0a6a45354431281898189c0628076f83c5e98c5385d0c354d460ff348220802849447ff94d11082404680234811a8127e04a003c4a1e301e3f494e1ffe534043fe2345a999c19951ffe533342b0034580d120d0f07fd81db40fa20fbf2380067287af45c18200a12511ffe52f045a314c89082404680234811a8127e04a0025081e251e2e078c078fd25585ef219911ffe52f6290414c490c4c0c4e031403b7c1f4e07e203ff017c00be4510f1fef049447ff9385d0c34530a425101db51dcf213a1ffe52f807fd81f441f7e522d4aeea2c380daa8dae436c21a301a3e0692034c01a740d22118ea47951b842d2520385efa199517ec067003b801692644c2f7d0cca8fff294b22fd80c4a062a0338019c40ee0078c03fe3385d0c3452dc48c721a751a3e0dae0aeecc89a57583f592bba861c061b018780daa86d646d721b610d18068e068f81a480d300d3f035f01b301b7c0d27035101a941abc06d0034e81a44231252a442a5213180a180b4f03f830cd40feac3c0454b814a40f8a8cbe066321d310e9c8e9e46eb01bb81bbe06ea038101c581c8e0e1e0be18cdb809dab8b90f7904c6028609190198cd29d21e0832f83fac1529152e05290294032f8171c50010feb0bdf4332a3ffca410526142fe01928192c0cdf077383c7c0ffc0ffb4ca93385d0e988e9e46eb0377c0dd40702038e8387820ca5266293d22c184c43217e0fd895dd436aa1b590db0868c034701a480a1817c3034c01af81abc06911c55046240fe4c33507f7322221e0446390d3a8d1f06d705776901c100509288fff2928a104808d004690235024fc09400789478b9385d0c345202249b8f0687ff948ac1fee076d03e883efc9c2e861a2916a57750daa8dae436c21a301a3e0692034c01a740d22118e08c483ffc0a18523421e083f9d6cac0cbe0be1be3882a523ffc0a5207c45b2b05f0c7aa8dfd61ffe49370fd30401424a346e1082004480224812881dbe4a58651da1001160c15dd436aa36bd0db0c84e434601a400d24457f45a781af80d980d9703488325c0ed09189219a816a8171c0ad602c42eb582d943ffc1dae0f0f07f7a3fda8dc52e4c3f641529160c061c061b018782bba86d5436b236b91b5e86d8468b014b40d18068e068f81a400d240698069f81af80d980dbe069381a880d4a06d0034e8365c0d2251bb48c484638a3b68b8702e4119388062500f0f0d51d745a3013180a194742098c050c28e82fdf8169e0786619a878482a5347190a520ef768c00ca8d0ddc0e4703a9114562c5c1001124ec3c102d501e19756605ee42ea02e385aea3afc52850775426281742287c12510ccad17042e902e981dac0f0e03d501f740fbc07f803fd1385d9a08861c061b018782bba86d5436b236b90db08d16029681a300d1c0d1f034901a601a7e06be0366036f81a4e06a2035281b400d3a069102d21462c0f3084c502e81461c5ebc4624231c517828c0a1cf91cfe8dd6037701ba80e85107a098c2f5e17be873e473fa37580ddc074203a70ec3dbf141529170e05c82327100c41fccc177454bd0018200345ad08120f4725ca4d7b85ef21991a2868be706470323c0c90077103c683eb80fca514407eba3458a2b20f37426281742382c27380a5a054a42630143083ce442745c3817206d7687f6430d1451c5b5085291ecc8f9f99fac1f1a2312858402c2c3fb85cf46d782002249da23a880e022302238111e0760076381db8100e4e17689a935443b341529160c0c360aeea18780dac8d160347014b40d4a0d5e06c7813188b2e850c02e410f110ed2d11f463f0607523a427fa18de05780b410bde43323435917cc06260627018a00f140fa703f1017c00be4510f2842079aa88601fa9173d1bae160c0d1602d2027388b84d0d745c3817200fe8d0f008c4943e8190e8db7551221a300d4806ae6adf054a42a702a980aaa2b9b0e9ca1a610d18166442b738ba82a52345d0d1a8d1e434601a381a3e069806a30355c1b6e06a506af01a742bfab56f08c7015380aa0281f427f32fe508f8048c423835ada366c3c2824a21995a1928a66053381f240f944e17430d014b41a2c04c602864ecba7c6a2c189f62508228429385d2bba861a030f01b550dac8dae436c214b40d18068e068f81a481aae06be06db835781b1e0d8606e381a442aba50ac68420795868b01690989e509822e1214300b9005d020f383cbd0f24857802002162115ac056e1c600102918de08af0b4104310263117090a1805cc02e81079c0f24d08702788e2dc293e8f2e46eb0ad1956e82ed65b2d0b4f1c5b8f2e83ca234580ba1170a0800854a45ef340ed158c0ac702b2015940acc4e38430d034580a5a50502825210c4161c04c622e1214300b98506503ed338650aaa118e5363a34dd2060986a169e224616a10c6410f6cab74022a831bc5dac05a056cb236391b1e86c946eb01a300d1c069206ab837180d60527e170e058602e3121091f6ec43f7efd45c242e403edd124e85a402c421af91afc868c0347034dc1b3e266b43668b4a5337415299c2e861a0aeea18780c380c36036aa1b591b5c86d8434601a381a3e0692069301a601a7e0d4606ab81af80d980db706df0349c0d4406a506af01b400d3a06aa06e381a44231c155d08c4940311a2c45c245c3817208c98403103ee305dd152e05a4a0030d1628039313c0800919a124f054a452702a5c153c052902944ff382002249d9fd41d9667f90237c08dc04de0205224dd15ee0588442b216b4af65313e7efc1001124e9d96446f811b808148937422b152f82002122011ee15da4205215b8089805885c24016e8193c16ca098c45c242860172083ce4fcf07c32f6647cfc86ee070381d240ea40eaf27203396c332c10019f6c8488047b8e09c2bb4840a4252015b89f7c9201422601071709004f21d7501690643c3d9d7b323e7e43770381c0e9207520757ca7982002249d3b2c88df02373ccd82002249d0810046502330233c1dfe4e174aeea34580daa86d646d721a300d1c0d1f034c01b300da00dc727c7317090cc88b8702e4076590f0a858402c2816c10b788b7742d9233ec0ce8415e5d8d126e9f128782468b02e7a2e153e1d971a1f669c7a861a271f01f608e128b870ac7a121814ac09ce0263015299ebc854e0553015542aba863e063f837191b8e85c803470347c0a180fcf46af034788524b793021893d940f8284708cc7040065fc03dbd9ec0425a081504004212a4db868b017201f9ece6d9ea107224723a1c911bac06ee06ef81ba80e84070e0be1bd4e85efa1995146e4ea1276f13c049e6a850c1980af5500ddc0e4703a90158914ee0672432e01985194c0a27028a813b90e188dd6038e81d08329b0bde0f828470278f21430660286ee037c8381c0e140712071781c841c8e074903a9015890a684f0d42a52fe2c1ede8c6f0543cf1ca3678a2da765412510cc8c66323388335919cc4f110463a12b414fccbd690c90b4605a78321d0c5c3f3a0a948556435ca1ae96a7e868c03471198c0d6206d506e781ad2740c15290a9a0a9f08c7234dd0d38869d469f214307b323e7e434601a381a3e069202b121bb81ace06e806b3036b80dca06f9070381c280e240e2f03a481d481d5e17e91fc5939000f8284709d01043123678a2d89d9407c142860f6647cfccecb437701be41c0e070a0389038bc0e92075207578fe2e7204f6642b141001124e854a45ef2199108e04ea4454b015343a72b7e0034c21a650d18068e069b81ac41b3e06a0035a05fa471aa3dc842882e9b90c9a060c0306833590a880cfe049ba16f516ec88f702d601029083012aa6fbc854a454fce8e824a229fc0ab0054502a302a381edece7603e0a11c07cfc86ee07038251d0948054a429a8859c9cfe918e469ba1a710d3a8d3e434601a381a3e069206b381ba01acc06e50bf4890e0288415290aac86b946bb21a301a3e0d37034d0dc40e8f419959ce44e4d6737b3018332af9f99cae86ee0328958982a5219950a5207c142860f6647cfcbdb803770381c0e240e2f03a481d481d5e09df19b713901151c0672432893935087417c34375237580e18074c0330a14840cbc354c13ad0bdf5eaa019850a42065e02900148809da870c46eb01c740e84129960e30562453b4a79a5a34709a70ba1f61173c05a80263386b83ec234588b848b8702e4017401f6e87944263138b00fb485a5326f054a45a78b8a5149c0aa6029483dfd0a183e7e4377016902e1a0e070389038bc1c8e07b659b7298544efc1f690b4a9d7a9c228401424a22078128c075c959b0401424a215291ffe4d5e434281540154c05550aaea1b891b8c8dc7437221b950d18068e068f81a400d24069806ab836dc0d440d8f036801b841a3c0dae06ab034f89bbc84120232012840eb00eef03c4a1e301e3e04c626f222e1c173c36bb95b74de224de0f069b5da14300a5a0b8e8b0d4d9c45830fdf46d768b8726dca13189ba286654338019c41dbc0f168c834dcf56eeb8ac8332b37249b8c8cde066f81e3a320c3bfc0f9407de8c554dc3477d03c3a24dc12510ccacdbd231521748174d343a0928866545330299dc5c43ffc0ff80ffb03b601e200fa20fbf07f7936810ab20ab702af02afc66c484c419cf81c091c0e879946eb01bb80b8c074c074388a4c7f3c3ffc171c07994297494087ff936000ff80ffb03b601e201eae07d107df83fbc0fd2cae04243027380a5a050c04430189097d2496d5ecc8cc050ddc06f9070392bec0ac4bb2a504d04c626bd23d1c0f5407ae25d587a5a6b921d801d8e0ed6076f01dc80ecc8b9e70d90bdf66b6a2fd81e2c49971fad4d6826b522e7a56dd26490fcd2b721df40eff078701e380f048b9e02d41283097f648436fa5040047ff93535101e0464077d03bfc1e1c0788478b01e389a9e078242d402e7a42742c1897fadaee0802849447ff934e5082404a0025083bbc0f12878c078f81318934e8b0619aca2e1c1a2c0b8e03baa14ba287c2f7d0cca8fff268f22fd80ce00671076f01eb80ff884c62644a2c1866b28b87029682e381e6ccd2502864c8a85a302d3c0fe0c0981184814300883233e0928866547ff9340d0ba40ba603d501f781fde8ff6026313411160c335945c38345817ae873e473fa37580ddc06ea03a101c380e9c052d72834ae20fd1054a47ff932fc99368a4e02a902a7899ea87a107aba1ec4972807a542634ceea670a131899d8876003b90a0d40ecc8d1605cf4588a67112b6d97048b872515812510ccac87b068b1319e24bc2c1a5c9c3ffc1ff6076c03e883efc88828b0602a523ffc926e8b8702e8817280f328fe74295014a40f88850c04430189075e8cb9725f491f6097e606ee037c933041fbcbb2a1e42856285a388c2649443ffc168c38ac264422938993e4cb207fd81f441f7e444145a712e907ef413180b500b4f265132e09170e4a2b2654a3ebe51743458994a88be263343e2a65181fca2cbc143244ac3f3981302309944d0fff07abb2e500b501e96993087a103d74c74a64aa1f281f8d31d20cca8fff264432e2d0ce207fc4263132250a18052d05c70bd1879b52bac7eb5313898b04c8344c703ade5d3c12510cca8fff263a2299814ce07a103e481f280fa28faf25c5a13181a2c0b875e2d0fff261b2131898da8ac607a381f9a628d31910f6207e425c5a3458170e38a5429692dbcbe1c2f7998b685f5068b11709170e05d005cf0b7c43ca52eac82824ab38ddf040047ff8203c08100efa03c421e3897168d1605c3c5c2820023ffc168c38ac26222203c1ddc0efa03c4216a260153109131d2e9e1ffe4c3943d081f240f9407d147d792e2d170f28ba986e84c6985f0fff07fd83d5c1f7c0fbf2220b2e2d160d2e5608008bde42d402d3c82824c1825c5a2b18158e056402b2815980fc807d84587a34580d7c850c02968d58c0d18275e48fd079485c3930550fc91bbe1a2c4a2b26061300d17be86654324819288b921e72980687ec43f9217180a18052d2449aa37589285f0e892f1c1208008408077f81e38955a8d1605c3c49b85c78e4ba42fceb942004cfd909c2407c0bc50151646fc1c891c8e872446eb01bb81bbe06ea038701be82ff0231e1ffe4be642630ffb87ff92f8d098c3fbe1ffe4bd7426307d182a523ffc0b944baa47f3b1f0508f8054025a0cb3d9ea3b36285efa1ba90de08dd6037881c300e8a04ee4276a1350ca6c19951ffe4bc44332a3ffc0cdc07d625de0ffba5dfa19c01f4c07fc45cfc9c6a5dea3e7e5cd4174642fd2edd173e4baf25d992eb242fc1e700f2a075a03bac9f7824a225180eb48b9f90bf076503c081f9a5d343fda5cd42c1a4d352b8896f08b8790ad07a48b8346f845cf8795a04c08c264c8428580a7417a71d7a21bb80e2407150723bd9087ff83c3c93943fbe0ac03af84ef50b87926f0b067efb0bdf468b02e78971a85fc25aa1952a51049f78443877587ff92de1160c4b7a25c2acd643c4c3ffc9704b3590f110fff22e08cd640ff80ffb03e883efc1fdf11061ffe33590ed90fff25b823adc1d8e0ed603b623b78934c1d9a139d2dba8928654a1ffe4b66423203bb81df40eff0787128683c442f7d0cca8fff22e092b6d96a485fc0324819280cdc0cde078f83fed0c48052d068b02e780cc2c85f5d82074c8200a3ffc95984b4b420901e250f19269a1ffe4b4747dfa3f1a51052bae597413180b500b8f04430143234941b896f26068c034c1d398493a15290cc884701e3f2123114dc0536034c233590d180cae0637034dc1b9eecae1ffe06240296924dd92724ae045cf017280fa20fe7444301430961084bd08c7234dd0d180db7256a03dd921468b461d7a2f6640ddc06f903a912b494ef406ea43782f1e81bac06f102b121c300e9807455709354019b10d3781ffe3af45ecc81bb80df24afb02b12eca81fbc8b4792113c868e99054a42ab2f1f90d7288df71050dcf437421ba50d18068e068f81a600d1a06b2035c46988332a3ffc0ce207fc468b02e780a5a04c6028645e087ff927dc7f7c3ffc926ec93905cf0799a37c471187ff81fa50fb20fd603f403c180fd92aea8daa86ee95a10fff1d9fcace87ff8ee44544a3f7a0ee129621ffe0f0f03ef03fbd0ff20ff625612daee4fbc1d498fac3a9a0a94b35903ec83f580fd007a603b30283c8e12cab345a302d3c1f9cc0981184ca0f85c392abd0fa433591f2d054a4507caac9b5d87829b5d81e080fb20f9703d301fa80ecc158f426302d5c954005c81f9f054a42dc12a481ede850a068b0b3c5149c052903e0af9f90a8a04e1130ac8df827e012510a948665468b0b3c5149c052903e0a14307cfc86ee07038391c0e7a0e7f03a481d481d5e4a79424e029d80ac48a8e0c940672824a22f7d0cca8c7604a3a15180ac48a770339217940cb80684431d22fb8184e0c2e086181985144e05151c860a4782a52199108dc0539024621a610d1806b106b701b880a1a384121910401424a23ffc103e0410022201120089204a203ac81d840eda8edf077303b9c94888b872522a2c199acc2e7876741529141e4a3d45a3016901d9c888690914a39251d0768a4de8ece85a7c84e82c91026046124a0f52e623458098c0b8e03ad214b9c57c110521d412510ccac6e58ddf076503c081f280fbc07e68ddf4a1f43b281e041f8c07e603eca2e7a37c5283d08c80759077d03c381e2c078e03c122e7890bebb02468b016a0098c39211c3537db824a326e49353282a173e044290bf0665468b127fd0ce0067103b803f59173c04c6052b014324624125193f48946076722e7a4ded27d91fec07e845cf4711a4f8921a08e0ec871444307ec85c382e780b90158f43f603e5c76c00fcf48c7126ec0a5a050c24e425f0d0dd48dd74376a1bc11bac06ec037701bc40e440e2e070381c480e8a105a248421529153c052903e0af6dc13be336e062f83dbd921819160f308b9f8e2304c602864905a434127011e6c84c502210295a43051c1d90be84420f390ee70443485682a5214aa469415290aa00aa602aa855750dc48dc6434601a380d3006a206c781b400dc2049464d2a12840f180f0645cf493782002249d932e0ece24c922e1c0b90158f59c483f3d503eb79316410b2a820541251173c499244a301dc249bd21a090d519060a948fff03fe03fec0eda078803c481eb00fa20fbf07f7924d90d0a0aa602aa855750dc48dc646e3a1a300d1c0d1f034c035380d7c06a206c781b400dc20dae24a421218929e8b06044301001124e849447ff921bd170e05ca19c483f9d503eb7930296814300c483d991f3f21bb80df20e0719b111d300ac4854604a3a1290126e847a0246210545904102a1ffe07e962c7014b40a1841e720c60f7687ff81e650a5c04c4249c81fa56bd68b8702208143037e81c5c222c8d518770c158a160c05d10443485f87ff91105160c493003cca1746483446380a18088607ff921e1170e05ca07f3b248d0abc33624703a1bb9f3f415291ffe4909452702a780a5207c45f3f218908fb006ee1ecc81c480e2a0e2f03a909de87b2009df062f8cdcc0c8a8f76436e21a380d4123c691a42a255bf82a2482214878a476123b5231c36bb05cf017201ede8fcf5c2d21b710dba868e068f81a800d3448f324690dfc140fc1529153c0c6f062f857310bac59a64b98563e0a94b6bb246f2563d0a520b9e068b01fb00f82978a02a2813847d5886ee7b7b158f42430463891a885a8204d0a8c00b9028215bf80fcf868b02e796c9c74bc6b361d2a85770bdf4332b21e1912a85fa0338019c40cd8066d246183f591a2d17824b988d1605c70249d0928854a479b2a89516ae0db74346017100d5c07f5644e231bc197c0482024926e310dfc8dfe43802127009480dd603760377c37420937437503a581c3c066245430e0943980c116428a04ea83de232f80a8a04e1024106de936eae92291268d1648a30bdf4332b21c54b98c87d068b10ccd0c92064a1c7c82e383ce410050a948a97029483e3985f207be46378e09409d4b8880a4b04944332a299814ce0faf71710fff03fe03fec0fa20fef2220a2c1a437d1c4590be1fb21ffe07fc07fd83fbc90ac1fa60ff20ff68e230fff03e8a1f501f5f1c4608028494437c8381cc8441431301c19951ffe4856466f83b9c1e3e0ffb42d401319c52c3ffc8fb8484d452f01d841df607d0636d37cf8296c6ec87ff921211dcc0f1e236b8ffa87ff921051dbe0f1723748ff79c35077483c04589828605008080284946416a112008920817052b120d1902286ee037c84618230a37bd0df28dd6037701d088fe31fe21ffe47e7240a01e200f120f5703e883ef88fd086ee070381d4814ac277a2389a189037e81c84240c01e65168f1ede71c0092642492e339c69412518e2284a0901d070e072b83a1dda2c13181a2c052d05efa76092d9606ee073f81d4821ee85ed431204b95163c8b1f4b4e81d3109da84ee46eb018640c14a8d26f280bdf47278395c2f048b1f43050aef85efa1c381cae0e871bca02c79163e84ed457337958376c7de87ff81d600ec0076c60a111b68504638ac430d4643872b83a1e387c3ffc168c47d142d407898703a1c110ddc0ddf074385e096f2874561ffe47ce42d4076d87ff91f2d0b501f460b500fff07fb83fe80ed8078807ab81f401f7c052d8f7f047c02e2c6c287ff82d381fbc940223dc01e650989116a090c054a4332a3ffc8e86062402861116466c4479c1db989de838c086ee037c91e990a5241f10f89066547ff91d305304c77603e22f550198e8cc643289cba82a523ffc0aaa054d054f8463958e48d37469f21a300d240db7037291e190ab4055c13bd2ce400ea4c74903770fab07bb419951ffe1c840e3021bb80df2075223a483dd9700c0cc663bc21a087968bc5a0cc8ba730ccb054a63afa1a140aa0155d4e42071810dc48dc7437701a301a3e06f906b3835988e980a371d7b25fa440c60cc7464b8ce6028843ffc8eb0a77a43a921bb87d5844951eed1c840e3021bb80df2075223a60a60940c60cc74663274910a42727a0a680aae1ea33c4c869ba1a710d18068e06db83579e49415298b02052a0e9791c7489249614436aa36b90d180d1f034c0355c0d720db7037301a740d540dc708c711254124e854a43322277818be414f60a80321d152c0937431b0259c219e8cd64247217540b5c33be2aba86e246e3a1a301a3e0d4e06db836b82c28260209d10fff1d9b8fdea384b1b883f44de508c8a8b1f42ae8dfbd15ce76f28e0ec6eb1f2f470142d447048297449382630345814ad1442098d1be60ea0875246eb01bb80e1806ed0743ba5a868b2a4d8200a2f7d1ffe0ace056781f280fbc0fbf426337c7868b45c2a34991a0061f4345a2c4d1b880a5b1ba21f4f1b42725884944332a299814ce04c6717104944332a1748174c04c602d411b2d8da42f5a0abc0abf1c0046cc87d701fea36841bb41d0e379467eb073e4d443794826337cf94a1211b8b09414247bbc158540f422180b50050c1d8321cf91cfe8dd6037701baa322c1001124e854a4332211c009188698434ca1a690d18068e068f834dc0d4206a406b701b540dc406a0035a01af00d9a0dce06bb058507086469b454b015080a824693066b224dd6f540bae03268e12116cc84190ae1092742a5319f4332414340800848c4d11a237cb35411c1c6ac125114ac3af4437701be41c0e0e47073b01cf41cfe075204632231d200c4676424e012b43250ebda17bc860e06578a3f82ab240b430448536066b2e438708c24de0928894742a3025d87afc158a1b6e95b002002249d0a948db7436e21b750d18068e068f81ac40d68069a8cad04004493a15290dc48dc74372a1a301a3e0692034c0359c1acc0d3e024625fa40848047a1bce85ca849bc57759acc1695c5bc46382312054a4294409482bc031bc190e8b3e462f18f68200b18b45efc10058c622f7e0a94868502a802a982aba86e246e3a1b910d180d1f03480355c1b6e0d1e06d70355a31542218208286ee037681c381cae0e876f4d0bdf4332b175d0bf40bf60314818a817de052d0263014308bc00fd64aee8cd658b940f36422086491168c0b4f05ab81fc10b8807f54e8301ef18c0686ea4376a37580ddc06fe039101ce40e7c0e070f4ea6c9205b410010802849444ef01ef18bd486ee070387a755e52849c06ff25b31089a40c303760225c081487c5437903938108c3ad502ba847e0413437fc1cce073813f52249916ac3a5702408eb5481861f160802862402d402218207486ee037681c381caee28e17be866562e1217f00c92064a0263117240f38852d02860a8cc0fd891898b87052e0ca921d311bac06ea10d9bdbe85c728928296c5978200a2f7d1ffe099604cb813300eba077807a303d580f588f5f07b3010348b2c861a22d3034580a5a459745c382e780ba005c803d321e4589381ea6149c054a468b1165d0ba005c803c8a14a41e7e850c04eb21c311bac071d03a83081826344dea2c8834580a5a04c6028643c585c382e7866b21e9a2db409cf5bd3c1828b3c10f7a0f3879282630143062d90f8a080284944234011a448541dd60d2296d84613140222baa1d841df607a007c781f54098c052d028641748200305048ada880e022201d600ee244980ecd040042a522f7989fc8a4e02a902a988ab48ac702b2015940acc0764077f01e000fc00fc7026302d3d3af5142089360401424a314fd08940edf076721318169e07684286090e90882075a5fcda18682bba8cc7436aa1d310d180dd606db81c586fb838b71d7d0bde4332314b90c4c0628078b817c00be415fd4263036dd0db8c43e434601a382ccc86ac6ac1054a42630fdf88a20c50f42948100509288b4f224ba143008d00469023501e190f088ef742e30ca8d588c86ee030d0391c0ea40cc7595801d35657e86ec071bab91878344938200a1251892e850c0234011a4659a1dd617bc866446470323c0c900ee603c683c78098c050c884f44f9477303c78098c052d8927040045ef313a1158e056402b2815980ec80efe03c001f80080a04c605a781f690a5a43cb0a9544e4476f83c5c89301faa893604c6226e83c181d9c052d028643e2a25d22d3c0a18052d03b4290e90882075a626982e39af5c19910cca861a0aeea331d0daa8dae436c21d310d180d1f0349037580d7c0db706e381a440ea007560aae90cd40ed4b8b7075f2317e161c10050928854a624ba11a008d20b4f0286014b40f08b2cd1fbf090e90eea87864218817185b2895dd436aa36b90db09eca43460347c0d24097e034c01a740d2305de80de577608c8075903c1213180a5a050c84a10c6f85e51e200dd5050c887d4464563902d1c544aa6fd0e960e1a01b6e86de434601a400d5c06e006e7835dc0a18052d223f215843ccccd8a88c20624222c812511ffe0a371f3f2f6640ddc06f903a909de88868384007bb231bc88ce106a42520251d0a8c0562429a3c4182a521160150ce21a1ffe0fde45a73b5885a3b877837f237fd1bac06ee03a80391d9c54143222ac1c153ccc86f10753a77a9f3f311240ddc0926424921be41c0e07520d9f023f84ef41b59393706fe4380237581bbe06ea03a1038786f28e17e1ffe3b760fd3055e72570bde433230f8917ce05f406470323c0c90077103c6c42785efa19950dd486f04d8c237580de2065e032e01d300e8a05fe4df2867292ff83f5d883807f145a78da953ab82774037701c380e9ce5060b4a09ce02003079c0f7abf30079ba2e3870ac861a10b52fdf80fec8578063790ff9231c8d37434e21a750d18068e068f81af80da00d1e02de2462411ee155e0b110ad621f9a46251a2e868d434601a380d9806d002de2243c2d9415290b1086be46bfa1b010d180d1f03480345c1a6e0d9f036e834d80b78a41b048f22a98f56c10010a948bde61e490f15158c0ac702b2015940acc0ec6077f01e901f1e07e002028283c0a94a5ff1ee481f610fb485a5138c21555ca0426380f400f4712ffc1418a0143b9875b9040c3af43d7a0bc4171a0bbc1001171c0ad61ca6212390b1088df4357040145efb05d086668ace0567815a417f60ec7077f81f88081805f821d2a2d186ffc86ee072b816904f561f668732385661cf22e380fb2a0810443201e83cab03d9088240f802e207dc830d10d9c6ffc969d03770385c1cae074e02c603319198e87d9432a857750daa86d646d721b610d18068e068f81a480d3006be036801a740d2204004332b0239171c118908c7100c40f808cbe032e019440fb8867242bc01d410b108dd602b701cf8081485ed447b82ef82dec1001169e208147db218702bba86d546d7236bd0db0868c068f81a400d240698035f01b301b6e0dbe034e8371c1b2e06910aae82b58867a05aa03ee30cf80f2a918908c702e388062058842bd0102911be2d7342d92175464f4110607c417100af00588421884624716e079560800f6e82bc01718c684100517bec2f544cb0265c09980eb7077703d7885fc8b46218501ea58646385642e2430485a7816a01e9e87a6456b057750b880578036aa36b90db0868c068f81a480d7c0db706e381a440b10955d021884624716e0791609f079ea1818e159860a07914220c11685c7016a03d34186813ac8e1e46ef83a79ca2c43b985f007a65befa186a0a1c32f960941891befc1970151c291e84a042c245a32a4d8493a15290cc88c5f0643a36dd0db886de434601a380d200d37035081af41b1c06e206e781a800d8a0dce06bb90b41152c0538053783359126e85e20f1e8116012dc85a2423c011e82bf4249d0a94866442ab22a18150e3867449ba3359089c0baf025522d782cb4907c643c97fc0ecc078203f50fcc00f2c89ce856f06444322a18b00c5c869e549abdc91fbf03f3d856205c570ad061a2151a90744a081c604e2e01bb80e7a075220c4013b509dc84014daa425793bb9072838c09e660e2e072100ddc06f9073b01cf41cfe074903a903abc852042892141a1529154ca24a0928b8805c0301270198c9cca2065856285ef3096074dc860e0306109c40928854a5f191095d0ac4b81e03e0a14a46e28849c0e6f02f5d4eb88976064f822fd198e9a032ff1040042a521538154c05550aaea31fc0dc48dc64372a1a300d1c0692034c01a881ade0d8f036801b841a7c18221641059f56f3a04144b9f0bfe0332af8c82186056246632331d0cf456ba0800892742a521991160c05a405ab907008460888f1c56218780c3815dd60f381b550dac8dae43af21a300d1c0d1f0362035781b8e3dc90767a2b584c340cd6490002a1cc0ed08857e60077445c70e1593c24061e0aeea1b5583ce3dc9034601de51e0e8db7716f420842189086870acb57621012fdf9074c18782bba86d546d721b610d180d1f0349036dc1b8e06910aae846247e603dc920f383cb9716e1e4a840238565abb108097efc17d142d30b8e7103061a0aeea1b551b5c86d843460347c0d240698035f036dc0d3a0dc70348855747e6107c27aa8f5567b92216a60e50fdf883cc417647972171015ace2ea09f901da0cca9c604f33071700ddc0dee037c81c280e240e2f0390839d81cfe0e8e03a481d480eaa41815eaa03319198e8651033921a080d02056245eba29d8e6f45f0d0dd486ed4378237580ddc06f103a601d480e8ace860a948bde433221898189c0c4f03b701e28834a3f3003cd3063574b8061a1ee4885a91fbebf7e056b01fd10af0058846bfaae6d1a3e0aa6036e95fd8218906887e601e6a124e918960c6a345d0d1a8d1e42c28f72441d2868c03470347c1fbebf7e03620363c0d3a0b2743fa2733c0bac24de80e8e15a2aba86e24346036dce8341c311c3c8dd606ef81d081d3c8b7682ea13a2231c417c03f6ae2dc7f8e1ee60b8c403103e1215e0c68505447bbca0d94a14eb38797ce1d5d2ac3afc0ef807a203e401f484bfe0f9660b2210c482cc0f2645c7046252c12e15a39081bf482a705a420afa2e383930bb781e4d3856430d057757b92216a436aa1f3182a8868c056b01af9c5d4eb383e749fa97c46249a139d02166e40152a0a948664436aa36b90d180d1f035c836dc1b8e05564643a14e0c0342e39c2b41649d934100108123f7d0f4b040145efb0451132e04cc0adcaa0950e1c8e1e42d402d3c0ddc0ddf03d323d3d1cfe0700074f02499092488d7047782b58822c07a942e2015e06d76861a0aeea331d198c86d5436b2325c0caa068c034701b300da101b609040cbe36bf41022082a3ed9169e183d0c1784c64713a129c54b604480811088c7445384ba8c2949bfc6ebc89ce80d505921212a100517be8ace0567815a4081805f805abc0f482410693606241f654102df0e6f8ec0d76076b031c710086ee039c40c4824a219910fb885c41b5da18682bbac0c0436aa36b90938053e053b025780d180d1f03e026e950dcc0dc7067d0557603ec12513c84849c206381f710b8836bb430d103250ddc073d1dbe2152039c6789e0e1c04e109db40b646eb039b80904643217bc8c5f1fd8be039c4021bb80df80dff038701d38124c84ee4663a28b8477412510cca8def037f038580e180e27039101cf80e94074c049329fa90958095704730255817ae8562445fa2dfc0a02050203312730109d4867804fb89af834c28791d7dc34f970d086920372955d82002249d7298848e423c823d920c41e550882129c4277213c4145c26be0cca982f098c91218296c07683712371d0d180d1f06db836b82bbae0e26f54335a0ab4100643440ebc80ea497c367ef406a5da93eac85c3901c5090ce9720f34bb78727f394c42371eca82dea2d99177c9bda1ffe3eac4377037b80df20e07038501c481c5e0721072381cc81cfe0e8e03a481d480eaa277a1fe383fdc1ff4076c03c4100100f32c030421882e386d76861c0aeea1b551b5c86d843460347c0d24069806a30355c0d3a06aa06e381a44231c09de201881f112eac854a4332219950a680a7703392283c6e78d6b6802e152a0a948fff0bab22ab880188b871b5da57750daa8dae436c21a301a3e0692034c036dc0d3a0dc70348846382aba1189200b229d80f8885294883049442a52251d2eb888b7045fb003413be0a0f7fab0c7676fb1c842004a1869dbb41995700c0cc74663219e8ac6c11042eac8401424a215290a680aae1fe48277c141e3ff00dfa024990924895704a3a22dc08fc08bf420f1c9b8332219951ffe0b871b5da57750daa8dae43460347c0d2c0d5706db81b980d540dc704ef055747faa853e053b019c90f888cfa066b219346f5460660928866444a3a5d713d3a88b705a303198190e8c5e066b233e9235c12517702984e2eac8aae1fd78ff090ba0fe7e0ccabdc91bff2fac0168c06725fcd2186820b4b5761b5da1d090ee80dd603a60e2050b70e91e190c84d12d0104944332a121809c23f9f1f580d9580ce497c3115c0f6f413be0a7e4503a25781a0c2f5e170e05c81b5da1869fc5c2e39b5dc12510ccabeb6429e02578399409df05eba33191a0c074c42822375808bc06ea700f04e11f74013b50e188dd6037501c6045703dbd15d2a2878116c08b72b4b05b8759d040045ef23ffc131c098f02640132409940eb603ae01dd81dde07a107a381ea81eae87ad03d701ec00f620d161f0e218680a5a1402024a215290cca850c0263016907e288aa6054b82a787e5e079d5f9801e410a520f3e5ecc8f9f90ddc0e0703a901d541d5e3f4202b122a380a8c067244a3a33980bb815bf4bd52315970bc12510cca8aae053b829d80ce48947432e017940d088c66027f21ab91abc868c0347036dc1b8cf5360ba0f8b67d5886ee037c8381c0e140712071781c841c8e0e7f03a481d482eac8aae1f8c81e410ba03e271ee4833197d601cca7d6d054a429483cf909c226157b7b0401424a2faa97d5886ee070381c481c5e0e47073b039fc0e9207521f7a81e410ba004411190824990924be271ee482d5c39081b241c40220990938095604ab87238e4641529090c3ece454f846391a6e868c06ab8fb9d2eac8aae1f67a172009c2fb9a6c08f812092897c3421d01ba91bae8dde46eb01bb01bbe070c06fd81c780e3409d65f698251d116e32ee59b209df824a2127014ec04857c513dc97c0906654270815140ac485341f618fac06cac06724be18e018e4ec2e1c09e23dbd079f2f72108e00a1f421881ad56c080d1f07a721ab5f01ce201483a25041c0388ae070d2331e09288665429f033ddc56c1bb42f86e31a0f3abe4645c3817400b90079043d42f9e8124e84944332af6647cfc86ee07038383c0ea407551f4022ab8151c054603392251d19cc04a402ee05ea92e6809374346011e80d300d5706b3812313d6e08d7033e2257d18ac089709eb0562429a3e7d8376bb63837c8381c0ea4f9e20a94854d24630927424a219957cb80f3e453b829d80ce489475f0f019700960093742370f9950862091e434c2f88434cc12517aa80661428b0289c659888ef04b7867dcbbac249d08e03dc8450fa16141ace86b4435b21a300d1c0692069b81b883c708699035d036782aba064d024622d992fcc67227b920f4e5b2b0f6642f861c60437701cf40ea43e3202b1214d07c6e865c1de68cc68332a19c919cc3e03494a17aa8547015183c4ea0631ca29ce3822088c84390809265f118492850f242f83a6237580dd4176d700d04014baf1e34834601a382f7c78e21a6e97c82e69054a4a010f7e10a9c05500553055750dc48dc6434601a381aae0d5e02968f8250a12079d427a218f027f4f801086204c61f012f7e81e9c8c5f09e9079042e83dc682630d5d80f20bdfa07a722e396ca4f725169ef706098c052d02d20f7a5170e05d002e401e410f50850c0c9c216487b8a843105a7adfb9ee3a14307b920f4e45c70b65108621e660e30283a538b806ee0385039fc0ea43dd80c9c07a8824a215290cc8979c03ceaeb702f228c5f1c4022a780a700a6f0322a127041186f2e169ea46608e0f7026aec1e42398a78d20af00b164ccc218d9d7442e1d742424794eea287e0a18e3e61c0e071207178391c2514a09e7b320494429d026987b24056242a30f6952f8686ea4376a37580ddc0e27070381c48128e84f002292efa824a213b92f4e070c4386a251d1bac06ec022901c400e2804f05df507224723a37580ddc06ea03a101c39d2d41514be3c2e1d9acc12510cca853a04d30158975ec854502a3013c0128e89f6427d225587ac88678051b2de51351038da0b50392c44430231908b408c742f622e5c171e1cde5d9faece5165e0dd74378237580dd806f1038601ca80e5207451bca0163909da84e40b0504944332a269809f489f644ab019e0146c8e36471ba37580dd806ea038689d74bfc4eccc66341d311d3c8dd606ef81d081c3c1d1532650664467d0197019ac8684462f26299d7b8e079e430152917bc866447ff8f31909f804f11e7f0f40d150c0a871c8d21bb80de8074903a903abc18de3d1f4346036dc190e8bff062f0317c74dc8cd647ef218341b8c86e445a701a380d2008c646c78361c08aa423e124e8bde43322199518ec0d17069b836380dc43cd7049ba335978340ce6062f019c9190e865c036e21a380d5838d81d37230580c1a063a02d122ef8342415290aac86b9434601ab9e64c1001124e854a45ef23ffc0a9c155d431f01b891b8c8dc74372a1a300d1c0d1f03490355c1abc0d1e06d7034f8660286ee037a037b879ae05004307017d971b088971e0d022fd3982093747ef212c0089a32ed08b90400424a21154115e08c6445fa1029169c04ad04138454849ba10290bc008ae12dd054a42ab25ea5e4943ffc1eecb8c643770381c0e240e471dd90277c09c239384276a22dc116c128a0386237580e307f160a948bde47ff815540a9a118e469ba1a710d3a869e434601a381a3e069006ab81b681b6e0d5e06d7035582bba07e95980a1bb80df23c861e4903dd977220fde462f8321d319c863471c30bde47ff831bc190e8bff1d37218380a008455062f82319169c3f7a168cf1ea1ffe3b7603f4a189078988b461e353c7a82a5211f00a80117b09190fff1e3ba6c3d41341005118c88c75e34a1c091c0e8dd6037701c300dda17824276a20f8c7bcd37037cc12511ffe08c64463a12b4168e094747ef211687672bb3d42288ecdd1bac0dd742e5038580e18072a03a60b0c10dd804ee55c681ca4203409af42c1015c42c743ffc77920f765c618428c231c3301437701be41c0e07520b038249d0928854a4332a3ffc18de3c17455302a5c0a52218a43e2236dd14ec0a7703460251d0ce486ae0258033e80cb809375d720f068245284cd027721c311c3c8dd606ef81ba80e3a0e9e1c128291d144e19861ffe089702271cc28493a15290cc88fff1df322e1c0b943b8f47f3aefec2aba27b15c642dfc00db88a87054303f790d1c0cd65d72024dd398286a0035603738701e089770910bde47ff81b891b8c86e4434601a380d200db706c78361c190c8c5f031683f790b2005f645a702be8118c84550b410fff0e420ef6d2aba86e24346036dc190c8c5f07ef22d39d9ac15290cc8866550c52e3211b6e8a87034601b8819ac8ce60339219705474874c474f237581bbee3760a948fff1c6321bb80df20e070389038bc1c8e07521ddd21554231cb8681dc88fde87ff8ee441fbcbbb204ef8cdcc77403b8f77210401424a219950a78053d0be12e39c128eb63e4340034180c7008b7045fa7a3809f0082642711bbe87ff8277c18be3b9045c3817281fceb7f04aaea1b8909c2068c0503a36dc18cc321a169c60163908e1021ffe0b8702e503f9d2cc42892151209ea075c819161ffe04411a6822e1c718aed8a18ec08b70f43a2319114e16a61c0e0e4703a90e3819c5485c97232e50a6d768b870296bb6c83a821d491bac06ee038601bb41d0ee9661ffe3b5942620ed9176c2a77a43a928714e5b43ffddb145f0d980c17107f3c1105c62c13181ffe07e947f3a13106d7685c60f330b8e0f330fff07ef229580a183b50531121bb81c0ecd8a4c4486ee037c8ecfd767286f046eb01bc40e18072a03a282f7d6f280b1f458f213b50ae2de560df20e070200a1251118ca80b398308c656cc1cc19d9909de9d914e2540c48ec7e2c90331e0ea0875246eb01bb80e5406ed0743aa079d7c8cff824a215600a8c119339833b14468b013180a18ebfe0c48052d1c4a81430761c872a439621cb51bac0ddf037881d081d3c0e1f37d73b12455fa7ff9d8809f193f8415813ffc9d686634100576028b1f458f237580ae4070c13e3882685eb215842f5437580dd49d76110e1dd20dd407424edb0a56122aa43e9311446f024741a6132e61a6a0bc224de0ea486ee75e906654dae81bb44ebae17a0cca86ea4376a37580ddc072203a904018bac4480013bcd6b60cc886be496d8d7f821289bf85ef2199118bc062d066b21b894496371e72583e5a0928854502b125d8c128e88b775a308df268f0401424a211d011cc47320bc809071c598bd782002249d754e84080232012641df407825d5ea1d090e8a8dd6037881d300de039421ced8774882d014307558875043a9237580ddc070c03a601bb5ca0c1cf91cfe8dd6037701d080ea0074e452739181149a3a791bbe0e1e74b50401424a21529729686ee06f701be41c0e0e47073f83a380ea4075507578e91d0e988e9e474fa37581bbe06f1037501ca01cdc0742070f01c0474d0861a1d2da235809400efb03c003c5c1e3c0f064aeea1b551b5c868c068f836dc1b8e155d05a781e11141e06644332ae9bd74d406724673033590c6c7ab6716e1dea17bc85f6461f2985836ace6090c7089f674b28401424a211a008d20780078b83c781e0c849103baa2e399acce50c3f5414302f86e17e2f86050c3ea3393e047f84928371237191b8e868c03470347c1a9c06a506d7013a1139e96451c8a04e0828537e682a52199572be3a0707cb81d980fb00fd703f503e58723022935ca101d091d0c874443cb237580dd80ddf038601c980e6a0729073781cd073b20b561d05019c9169e050c0be18e5150c34370c1cc203dbd141c0c6f0844032f80cc48c97033c819e80ca22f164dda81f0514fe37144238015402aba9ccd46e3213340d1c04ea46af3825865b833190c40e60a08008bde4332ae789158e056402b2815981d8c0f8f03e481f801f8e39181ca101e51171c39eb0339232dc178e0cc6433122f5d0c340c9702ea09754587c152919cc0b4f028605f0c0fb4a6ab0aae8283d363ce7817292e2b2738e8a5e1c8c0e5081e4c8b8e1ca4b8568200a1995739206725314219400bb2278f53c5a1989188c0b7e05b722dbd165c04200aed0cb70da039689ca2a186820b48c46031001d091d0c874443a2a37580dd80ddf037881c980e6a0729073781cd00de0397902a521995169e050c0be18daed48aa1ca71cbe02d5873040672467302e380f340f2e5cc2090a1141c0c6f085184315124e84944332a19e80cf2056245eba6ed414fe0bbe04a3a28dc09480937422c041300cc88d8e037001b881b9e1cfe032d033592aba33fe710085453f1f0401465b82f1c0b8085c2442f8581824a2199518ece5da1f5c39421ca238569cb4019c94f3a262842ec819890bc8278b45bf0251d0c648b6e59af81148e5fc32dc178e066245ebae2d916ce1b8242e0224182c0c1005092884680234812800f000f17078f03c194526874246eb01bf860a0077545c70e5150c340b4f65d939480db10e8703a73946830d3945834907b1d4a144168197c331a171c3cde171c1e6a2edae3162f86772a153e9d56392e1faa080285e4047f8c1410b82841d6c83050902708cbb90e2c8e2e46eb01bb00e180e861bca04ed826305f45310c1319b83c41950e048e074382a37580ddc06f103a603a1c1d4e85f22fa238a8531081bb81cae0e870e9828138376b85e8acc81ba90de08dd60378a3e2820022f79085404dc02c4a301c2fb41001109e5a4e0e3a8dd6038609d6830d057750cc286d5436c21d310e9a868c0349037580dd80698034881ba80e3a0e37648938aa125e234580cc4a60e03a621d350e9c8e9f46eb01bb00ddc06f1037501c080e740e470380a43f837521bc11bac06f1038601d15c6dc180461f4125112fe04c2128f0742070f385f85efa72c42ffe13ba17bc8bff030089ee85ef218040c00144a08028b1f458f21080d3bc10050e5aa7e54378820fc1c3e13ba0a94b84e0aad0509518538bd4e53905a87ff83fe8214e3dda17bc8664462785908e5b0729c3d2e85f20af0162218dee0961a2cbc5a18de7ab609288e07073fb8a982ec817a037608aae097904410286243a92108bd783b701dc5154c2d3dc52c49a85ebc381c1cfe075250c9050c068b2f90858fa2c7909da84ee421801084413412510e9c8e9f4ca821bb80de20e7f0380993185efa1ba90de09b1846eb01bc40e5407450e9802c7d163c8571061785fe826a812104134152913fe855644f33830834616ac82e20f2f824a2381c0e240e2f0723839d81cfe07490e710947862f8dcf4322c100117bc8c1f030901370334a199802c4a20dc205416a00a5adaf60b8a1e16194e29fa70aa1992124e854a433222a58150c0a87049ba986c66b47d3c27741c381d0e17825bca1f4f8322a41440c58062e39730d166fb70d37469f279c00d18069206db81b94c99c1ae51aee868c034801b540dbc862a0a94853922df054a42a2017844b74199135d20cae19ad05090e3027170700c06ee151d21c480ea4e0de304a2f7a09c205450c14019700cbc09df0fc79ea58493a1529152c0a6f029c024dd2b981bd6501320f08200210a04dfc1001080284d804e381401104c88af3d110bdf4332a31d8155c0a77053b09d710ce485e80b2f219700d088e9e431d230b8e0cc249d092a094e02530253c08d82f0008e41229828481d311d3c8dd606ef81d081c3ccd720ddc06ed6fe30e47073f843dd0bda84944332a983d225c8d072ecf0cc74663232980ca256ba4eba988a58e6b292080286ed03870395c1d0e223d04132de50546a13b20a8a052642b1243ec38ec3a1c0e9c418a50681b8a2d3a275a0a94b53f2f97050965dd36bb1be921e995050050c0d8821bb80e1c0a562b7337cd477f81e090b500a566d7b040145efadb0c6f568ace0567882040fb2850c0443131e824a211080b1a931e4395239591cae872c42ae8285c1bac06ec03770377c0e04075006f381be41cfe10f74380017b5124c84ac2acd0a566f25054a4317029b8dc847a185ef42c7d163cb7a14210818293b2410056f3609d742180826820021058b3ec2f7d6f280b1f458f2275d15ce06190bfd1bc917bf047c58b9054a5b860283c6ee884311bba83e580fd437771bc303f39169ea936088217c343cb21ba90de08dd603788a8950e9807451512041681f9e8cc6432ea78482208a2483cb416a0e9ec15296e8286860687015406edab7071f2d06645ba1033590dc48dc7437221a301a3e069006ab836dc1b5c0d561ba382779badc3dbd1f9c850a6c810bde4286097fc1edeaa4d5b20071703ccc0b4607e72317c09ec98ce46432225c0c68243a42fb2134425141f066dcc2a4d45a302d3c3a0c3f3a6e0e1faa0a1825ff07cb01fa9b9dc86310d543178cfac249d549ab5760f3302d18169e079647e72a89558e4230906dba1b710dba868c03470347c1a6e06a0036281b341b7e069a1b8a212c0126eb71e23150c5f0537998882002152908dc05d60246210900814882e1b87ab218be941251128e84a41046215e823d048c8200220b80828165a0a948551055302a5c153cdc1a0b50daf60a9486644332adb981f2c07ea1526adb91169e050c1abb0325c1f9c87965512a14a41b6e86dc43e0a1a300d1c3656032881b881b9c17c31980a1bb80ea40672467d0600866b416a00a18870a0a948f9603f50a935168c0b4f02860d5d81f9c87965512a14a41b6e87c143460d9580dc417c31980a1bb80ea436cb033123a79344e430e0cc88665432a832f80cb80fcf4339279b19ad41f941fae85a81b5ea2abc156cbc5a0a1808864c490bde433223ffc160c35eb432303238191e0648033481dc41dcc078d078f01ec81f5c07e503fd03ff81ff484c6028636a485a7a7e682a52d90d149c055105530d9f108620d161b458d9310a94918942948345d0f8c9c604f33071700d1820e94377036dc168c07120717b64b82e803cdd2312848a02448345d0d1a868c0347017200d9806d003fb216c9160e16f26cd0b67902e80f3782e401fd90b480578020022c590d7c8d7e434601a381a2e0d9f0366816f1091008f70af185b282a5234586c98852903e32d9582f861c605074a799838b806ee05a302d3c0e240e2f03f8ad851b25c1ba90dda86f046eb01bb80de2074c03a901d1420b4ce866aec3cde0c889190063301ef52514054502b125c7c282450081a2cd8d60858209a169e2774502f0494437c8381c1c8e1e9d44a3a22dc151e1cf8117f052d1ab183cdd6c3a843108c4ad82d1a2e8b4605a781a300fe28db71b0f2a3090ddc04f1062f81c481c5e0c8644ef83199406474183decd7e46c1407bd5b05a2d18169e07f146378412908008db7436ea1a301a3e0d1706bf82c5d5178557a5c5283a6518486ee1b0201fc50b4a0c5f6c070b4f300b054a5b002155522f410010c8a92074934a36dd0ad8057a22e917c3437521bb50de08dd6037701bc45b50074c03a901d140fec905a02e4217c82a522f790cc88fff1aae218940c4c0c4e0314019a80edc0edf03c503c5c1ebc0fa703f101fe00ffc05f002f903fdd098c0a0f1acb059981eeeb5bb42188d72c0f34b5bf23133577480321d410ea48ea74ba5237580ddc06f102f481bf80e0a9dba1a2e868c06db81690643415296b548a4e055302a7824de86dc43470351c0d5835ab03cd214a80a5204f4545c84d2868b35768200234586aee079a42d2032191b6e86dd43460347c1a2e0d37034d035fc231c86c21b6e86dd43460347c1a2ea8a60a9484fc1abaa1a140a9c0aa602aa8d6000a5a357603cd2d6086b0e050c148ca8af85a3032191b6e868c0afc96649714a2d1945a410c46aee079a48c4a429d0a18052d05a30b7c5074c14b80a18d58e24de8db7436e21a300d1c06ac6ad3054a454b814a80a5004fe493c89bf82860d5802370079a4296034580ba004411a0ca4a282a522a5c153c28b92cc90fff19ac81ff01ff6076c03b681e200f1207ac03e801f441f7e0fef0a0101430674ad52208028bdf426b013553eacd3400a5ad50e092884924e62a97a84e70d4e166c4b4dc1c0f06b946bb21a301a3e0d17069b81a69220cd39d0b2405a407ff8d4a96a580f76546121bb81c8e075213bd175688440462593b43ffc0f32b515434289de90ea486ee146103dd93360327648c8231bc1b6e868c03610164033bc857807f3a2e58e5b41001080284944332a3ffc68328b9607f3a66c00af028394587a15b40adc246e442301094108e34e807bb2a3090ddc06f907038383c1c8e075202b121520151e067244a3a22980bba08bf44afa140808e40826437521bc11bac06f1038601d1560744221a2343ffc1fbca91442d288c24231207994cd80d36d4ef4875243773301824a23ffc15ac0b0f42bc03f9d172c2f164f33073145d0c7a1209288fff055b02adc0ab80aae1a5d83f79522885a51184846240f328ad60cd802c3d0af00fe745cb0799837e88aea0a9485921a3c22a9809288fff04e701690336034ab07bb2d271114e053c116585d64f43c3ffc64ec908806378464123120db743cca1a30683286c205cb016401fce857833bd04004332a3ffc518486ee070381c481c5e0e47039e81d481d5e09df19b981e6568328b9607f3aa0e50af00b0f42b5015b40adc246e442301094108e34410979a31980a089e9d445b814f80bcc5dda08008fff19df21218681a8b460cd80cd0868328b9607f3aa0e50af00b0f42b5015b40adc246e442301094108e04f117d48d1181eeca8c30200a125118ec0e070389038bc1cbc073107470277c0b2234494453025780a7c342c059ba20990c6286ea4a969cd6824a2251d116ecbba0a9498e859f9a34380a9c5fce0caa0660027883ffc5f5233f307bb2d0c90dd486f046eb01bc40e1807450270ac0e8200a209908a233f543770381c09288c76037c839780e620e8e045fa1644116e094744af014f812ae0b374318a7359135c070d490a04228200a125139081e660dfa0731409248947423f025bc104c8451487533c559f52195408008fff02d2066c05fa22fa919f422e580cc00fe742bc02c3d0ada056e12372109467e60f764c02a1bb80dda070e0743b35c85ef231bc2c0e18e842fb25575184c8dc6434706d991230cf8439081c604dfa02499092486ee037c973a8200a1251677605ce0463a231908a208a616cb237581bec06fe070b01c300e982c304217020990dda86f0437701bc41c0e074504a3ac2c012de08ee09210fff193b0a0e41eec8fe74c02a2e58e30c3ffc0f32ac2066cf0bdf4332a37bd0df086f946eb01bb00ddc0742039001cc00e8c0e96038701d3820b419324330a14540c12067a0c0a339587ff810c4671032761eed0cc64e920cc783a823a9d1bac06f1039101c1466c4158a1ffe0651023807c4863b019510c6205b502da059c86f7a1be91bac0ddf03a801c904ef4158a5486152a1ffe04410be1a1e650dd48dd74376a37580dd806ee0391038b81c0e071203a90cd8866ec8a4e66cf336d04ef8cd9d0a948fff029481f114ef4128a65dd054a47ff8cd9d0a5207c453bd261582d2066c0465cccfe09d209ef140d049444c3013004a3c1be41c0e0752450904ed523984ee86730cd682630ccad168c0b4f11548973065d80fb603f903c1c1e9e07cd03f801fb80f980768068b014b40a94b3380507866c06682ccb65fa2c13e465c30c1020022f79162c8b175776215e4106ca50e0a9485510553066c00a1822ed1742ac304162c857912e999eb879721431176ccba865d82eda162303ed80fe40f0707a781f340fe007ee03e601da014ac054a42860345865fc24bd1074a17400b902e85598801f090a520a0f5b27140216b8a1529154c3301437701be41c0e0e47073f81d48118c931b14320115543c41bb40e1c0e873ea3054a4218811042f86ae85437521bb5515e8dd60377015440e7c0e0703a90a19050721fb60a8a4d96108c102a0eb02c460f090401424a215290b24306a452701544154c2835194ea1044082404640234011a408d404a0025083bec0f180f1f02860cb080a948d16196681dd50a5232cc1def05d0485532a343770391c0ea432b0195fa311809ac2b9152a784ee821881104653c1dd617be85fe43a123a191bac06ec071b01c786566052442b1229dcad741995155c0a8e38fd06654272019780c400525438ea37580e18074c04eb219850ca20515251b0bdf438e038f81d0e2b91572705a462fd0494593a229780ec40efa07a301f280fa80faf024f0ca2508620d160be1a1ba91bac0722122aa142864ec1ed608028d160286091550e448e474392237580ddc0ddf037501bd40e84070e037d05eac118c845c42171b5182d2066c193242f7d0ccab25b45fb02fdc0ce00770078b03e9864c6050c0c922169033602fa908c4b1588cccaf358218834582f8686ed43770a0e40fea85c84f330bdf4332ac8c90bf80bfa066f03b9c0f1c07d6068b0c8d00f38850c1923a10c42f8686ea46eb01d305072a376646c85c818618fee8200210056476082644230271c08148525446f9f8482002209c582c040a447b9d968ca92649481d417405e50654a1a2c049442a521995640885d205d303b5c1e1c0f5607cf81f78127c05ec439f239fd0e808dd603770377c0dd406f503a1037fc0e1c06fa190801e610a520f87482d014302f861d1509dd21b30286023192f5605a4022e21ee9211030a00c7409fa90b923f9a080284944332ac6bd090c31cb4208011200892044a044b01d640ec20817024e814300882046246f7a1be10df286fa46eb01bb00ddc0ddf038b039dc0ea00e4e0398037fc0e8031d713f5217b509040bce4e7181da90b480d0617d48141031d03afa0cca85c902e681da95d988bb6033922a380b482fa90c7404d9475f4c6d00ba027e653ba01bb81bfe074e18daa100108028bdf4567015a01dfe07c814b60110422b205a40cd80bea45f7ec6c6436675fa08028bdf44cb990e858baa2f0af1cc63c0ee80f2603c881e540eb405a40cd80c69108622ed8517531904286092f45232a24615ba0bb580b902fa916cb23cbd1bac05780c74037bc161e879242b5022dc52005eae0a18ad1a0a94852802948143062ca316c13f321bb80e1c0e3e18bea3bfc0f9007c04ac0a1690086219b062b105a40200a2f7d523284cc077701e882b7299b002188a0e4162c87a942bc832f85e6a2c120f3d0401424a2207c0820044802248c1342314c5750eb2076102d2066c00b90076a586095eb82e40c5581dec0f7e18618f869776215b858bc17300b90310518810c5050a8c3144421f05f0d61d086ea46eba2edc1bac06ec039f01cf039c617b2448c2b74176b30e8824a2c4c8626e97c3437521bb51bac06ee03910381c943c1251448c2b74176b0c33c4a3c12510938312915a32891812de2b74187f8486d86c41995087c17c343752375d0dda8dd6037601bb81bde0706038601c880e4c0e5f039f01d300e3c0748075701d480ac48a77029d0c2b061a60672423121794116e0bdf463b019700d0885264617063a83e40560561c21f721ddc07a2186187a9824a2c3a0619e30e044a3a12e412de2b464be1a1ba90dda8dd60377037bc0e0c070c039101c981cbe073e03a605c4c6158158a08028aae02a305af908742b4642172c398218a839824a2c33c128eb0d846eb01c880ac48a7761a706ea038401d405b2c17c3256f0def070b01c300e98c3020e048e0746eb01bb81c2c070c039101d300dda0e8702b125f0d858416905072afa923130401489c219951bae86ed437821bb00ddc06f1038481d480e8a067242f2812f108ba2c304c9924168571a406a080286655850020991bae86ed437601bb81bf607520242ac27833941005085a454208028494463b012e412de08c6442b820991bae86ed437821bb00ddc06f1071701d201d5c0e070389039780e8a29b3082d019700cc28684428a818e909c8275a0ccab071583c8291d0cb80672453b8488cb2841995155c0a8e02a3019c9090a86510ad10dfa8292a2919197e06600557027594a9e1462506a0401424a2c10c601c841102090119008d00469077d81e301e3e0d1602a52283c60ae85d0174207758286014b44854077542d20bea42312bc0a0a5c12460a9485085e5f0def437ca1be91bac06ee06ef81d080ea0074e03a018548200a1251103e0410022401124112c04a204a301d640ec2077007738a8e00a18054a4231237bd0df086f946eb01bb00ddc0742039801c38141e301b075f2c0446040052d0e302172050721daa0a5a249b03ad246250b48422260220bdf482d0b0390a5a04ee44e3017f90c141cd60b35043102208bc083ad41529141e300347cf83458600a283907f3217218024bdf80a18a46a5fcc8a5e03d101f201f4c07d617faabfe01e4c8d16174228ba8243086cd5db69dd25fe4856017f2900697f703c995db6052c3afd0401574209dd04fcc9d5c037701c380a18be161a2cbf76092887504753a492d1bac06f106f781c15485412510ccaaf7d42188bdf85fa08a66053383d180f9407d407d7af1697e08bde8200a2f7d5f4e8ace02b403bfc1f8c07e614b609f9922b206ee02d2037fc0e9cbefe2db4a3505f3b0494428602319118e88a717d4846240f2a852c13f524a7112de094743812453d1bac1d12071f8397c0cc4aba8028b0a7e8e17a3178cdb42f795f328f160286016903360052d0c9224625465c06914cd2a1a480c68582e5f248f6613f321bb80e1c050c029695b997c621430207486ee03a7014b4ca949dd04fcc9d5c037701c380a1804015489abbe5176e045108ac820995822231a5d08bb165ee88eee077d03bfc1e2c078e17baaba11763414314d64bc61090c2f2102e80bdb45e9e8f5f5db9049447e301f9852d827e648ac814b80b4819b0141c81bb8162c87dc46ff815e42f74050c022089fa95e6a08c74c17823fc1edc88a704a3a60f42f6098524557131082d2066c050720b1642bc8bcd40a182f45429701104c9241104305e103a577081bb80bda85ee437681d38176c2f39429719528332aa05c0ce48bc70f730bde46378429c33d6a3240b90155d85ef2169033602350058b2861ccd1486ccda141d310e9c8dd6037701ba81cfe21b34f5504944332a299814ce0f4603e501f501f5e05d05e2d2f1257810f278286014b40ac497c553052eea1787aba1176c42f795e02955d43712371d0d180d1f035f034781b5c05a4058b28c90cd14a4d97764143177bc2f790cc8862d04f72478c180c48960a7813ea118e9264522705a40cd802c590af219eb42ce8167846960f3603ce01e454d6410015dcc2f7a08008bde43caaa4d80b4819b015c788cb845982c5a0e7c874046eb0377c0df4b66a1ecca0960ba03c9a455285a51d9f283902e40f2f84530231d1bde86f846eb01bb00e5c0e4e03980164576542f7d537e166617be8bb704530a6fc990c17403ba410c4506a05d002e403cd80f2a079c03cc01e440ee80775079383c985d0a8f2f42c90ba6c0a1804f102d2066c00af00b0f42b5015b85d4e96da44338725933b65c7a080084015237214b4568c884604238add0104c92f35480231bcf15c152917bc8d0e0aaea37191b8e86e443470347c0d200d8f06d70361c0b20050c02968ad190b48190d422a887c88ae415244a3cb1187974249d0cc884861714a297814be0530029903afc0ef80efb03d001e881f1e07c807cf81f481f4c07d503eb03e590b9007ce42d2015e05cb2843108c4a345d1a3c850c1416014b40d180d1f03e621af81b0c2b464587a164008aa056d47152d94058b21f310d7c8d7e46bfa1a300d1c0d1f068b81ab80d8406ac036e816400a182e2f03da214b409c22e334be1a1ba90de08dd60378837bc0e180745082d02759099a1284427a2225c0c5a0462422aa32095a328918116e2b745873040042a5231bc2320927902aa9ece820022f795be2840904c70132009920eb603bb03bbc0f420f4703d501eb40f5c07b003d88b8583d2c4a5027a416900a94866442e401ea1327085780286014b40b242dfb421882c590d7c8d7f4360266610d180d1f0348018d81a6e06e206bb034d819ac853831872b465123011545a84079d4637827f925e68d5e48cd955d85ef219915bc08be60313031380edc078a03f5217200fe885a40643236dd5448868c068b918996ee21dc4455285a40ecd0bde43322b64d17ce064606470323c0c90078d078f01ec81f5c07e503fd03ff81fae85c803fb2b6a108620866021a846251a2e868d4286014b40d18068e035f01b300da005a402bc016f1161e8b76423d0243c15ac0bbe084ba16c50fe284a402ea08918568c85ec55ba01cf91bacb65a0800a8b616cf8102911ee0af702de2367d57101b4211be056e02d927aa923f61b32118c88c7422882298080298e209290592522904004493a17300b902d7142040119008ca0466046783bb81df40eff078703c580f1c0402024b01e093c24078556be01690ecdc10c40a1805a402bc066c0161e856d34ed08df0f548237c0adc16c208008bde5678a2b18158e056402b2815980f0007a403e481f740fc207e40403010140be207d847dbab56d231cad571a6f2d5556a6a55750dc4868c035f11d88493a16290d7c86c0434601a401a6e0d364c4104310437014300a5a2cf203ed289185a8407b6569ea6000371410052e942b7415a3222d95bac249d0a94866456900b499152c0a87066b231785a4e2d29049ba34dd0d18069606ab836dc113c064244fd04f6823702eb82d84470c366c15295a468a6f23a10927449ba600069bc249d0a948664424a811e8150c2d0702ab21ae50d748d76434601a381a3e0d9f06970351c0d58069a05bba2278091885e1023804a6866b415290cc88538066b231b80bc20b7753b18367d0da286d243460347c0d2006be06db8357c0dd206a60587ab34c321416953644afc90862050c0200ab35d0efc0f4603e501f501f5e0f975416014b40f9aa45543912391d0e488dd603770377c0dd40742038701be857eab03a59a82cc7561007d996100f068493a2f790cc8863d06770279813fe8cd64b96212d419fe8611137f2c0d16228b0800800892742a523f3d1f9c89ce05a38b1c858e62ca442a8055750dc48dc64372a1a300d1c0692034c01a881b1e06d00370834f85904167d420a010540918847a049ba175899641001124e854a5512a9bf41b6e86dc436ea1a300d1c0d1f069b81a841b3e06e0036281b341b7e069a1641059f50828041504170123108f4093742eb074150b2c8b66429c814d80c58327a0800892742a521090108e04260246211b8126e85e004b7216f50b448544031a0658823e2c6e82a521554231c95af544b04004493ab1702aba2a2546dba1b750d180d1f069b81a68091888df0237011c02cfa893742129aec82002249d0dc48dc646e3a1b950d18068e068f81a480d300d6f06b3034f8091888df0237011c02cfa8937428681094b60c16952e64b0801fac07ec03d3014b40802ac26440b0ad190802842e022d01251448c2c3046eb01c080e840947560722298c68c37bc1c2c070c0463a13a909da88a6062301880203426be0802924b15a32891856ca2b74104d1189468ba34790d22868c068f81a481b6e0dc7036c2c10846b811c01f1c84d50a3504e1581f042e581d05a44f5d0545148f052d36a30401424a219950ba40ba607ab01fe41fec07e842f621cf91cfe874046eb01bb81bbe282c029681ba80e84070e037d01fb936a288c64463a10b8921c10050928866555e80aee50ba40ba605d383c3c1eac07de03f423f990bd8a892145b0ae545736073e473f257891bac06ec02d281ba80e6007ee55d9a211815ee082642c5211440ad416660802877e07a301f281f2e8f9e548aaa2d85124050c15d9a21180a5a2455439121c911bac0ddf037501be8104c97c3022888c795d8a3f590feaab9515cd81690af141001524a102a54b6050c15d1aaea40f0c07a907f701f715bccae7420041995176c0cf60b310710038b282783f601f640800ab7d478321e19516c2b8f081506be436021a300d200d37069b281f82a52598cf65417f909c87d6e09ac0ca60a3505a40cd828bc85efa2fb80c3009af428a8661834601a380d30069c503f0bdf482d06d4532648521027206bec330cade50f4ca8af54492b7694490ac75515e859252052b65104d04510463a37bd0df086f946eb01bb00ddc072e03a101cc00e8c070e02c88ac94c994125117be86ea46eba1bb50de08dd6037601bb80de20def0386038fc0e44074c037b060140e8a08c7422e2aa5120b419324453012e819cc04ed42b1229f90a2a29b42035040145efa2319448c0def437c21be51bac06ec037701ba80e5c0742039001cc00e8c070e02c884168326484ed55928209909ca05fe426b073580c14059a42cc22298176c0a7e32030401463b0114422c8042102cca1669176c18c60800840147e7aa890516c052d02052211811ee2a2507e72ab3454a80591157183dbd18de0642462b0abd8104c97c30228823192e148def437c21be5176c0bb706eb01bb00ddc190143a101cc00e8c070e08b69932824a215290dd486ed46eb01bb81bde0e07023122298128e8c5e0258046190d1806980247225f82c24a5620928aabc4be1a10f80dd48dd74376a37580dd806ee06f781c180e4c0e5f039f038b81c0e0712023122298128e8a8f536704945556a22dc557897c3422e810f80dd486ed46eb01bb81bde0726072f8381c1cbc106653890665492588918300a98740c3b01bb8311a06ed038703a1c0ce499044adf01520c5cc10051ede8c6f03212315854f6124b062f0aa50104c84510463a37bd0df086f946eb01bb00ddc072e03a101cc00e1c05910c99210842cd412510cc8866543752375d0dda8dd6037601bb81bde0722037b0231d08b888970258025d8097413344b89815890ba80672429a04cb0cfac125117be86654be1a1174087c06ea46eba1bb50de08dd6037601bb80de20726072f81d300dec0e5e03a901d1408b88591082d025d80974059a4b8982bb90c100672432e066184138a4d8543c0fcf47e72a2485448a8960e5c8e5e46eb01bb81bde06ed0be188c68286014b442d4905a4743a1d150ddc06f10820a1bc0be1c15542aba86e246e3a1a301a3e069806a703479304418900a5a331a0ac010065232846282180b1e83a105fe8332a337c110c9816168e23090e7e236dd0dba868c068f834dc0d340d4f08c7260885a39cfc86dba1b750d180d1f069b81a6940fc12510cca8d16150321748174c0ed7078783d580fbc07f907fb01fa10bd88b9e039f239fd1bac06ee037501d081cae26210e98276a8200a125153dc881f020801120089204a203b803b9c1d9ca9f90286046286f7a1be50df48dd603770377c0e84075003a701d000a5a5962534e0f9707eb01fb00f4c0f0603ec81430535885cc02e403f3d11be289214a1014b4536097c343752375d0dda8dd6037601bb81bde070603930397c0e7c0e2e03a40381c0e240e5e03a90a6f40bd8a9b551490277c5388845d52790bdf4231222dc5200859105772303859b412510cca8bb605db819c9128e854914d98a5ac7b7c1860330c8a48116e09df26cb040154b583dbd458060164fcca774037705f0c0a5a718217be866545cf0a5d453388bf7033881e300a1808860296a8098200a125153168411025003c7c0a18088602968189038c096cb058fa1bb80df210f745979cc1824a2199553028a66053383d181f5e050c1414814b4e2eca5f5110c052d0286260593ba0757052f2a5de0970251e5050052d2d4d26210e9827d48200a2f7d159c0acf03c081f281f8c07e613d6a7e68453110c82a52199152b0091e4b1fa1a610d32869a4537811300d18068e068f81b880d400d76025521559175c45760a948bde43322153412fc118e4b1721a711a7c868c034701a481b6e06e80372831bc0c84862d062f017d94862335a0bec86d546d721a301a3e0698034e91f9824a21189114c094742f282a3d235c10010a94a92542a8015542aba86e2434601a601aae06be048f21068105e0836058ba19004f74a41d231c8d37434ea34f90d180d1f0349036dc1b5c06e5522f052d48a31d5c082d216a82d206568f6cc1f350b4a97e6092885ee48fba1cf90e808dd606ef81c080df408c64463a11688c9c10010b481d930cd805f3c58bca36c51caa3de092886ea4376a37580ddc0e5f0703839785198251e51ce846e02002249d0b481d930cd801239162ca8bc02bc8425d081499eb44b3016751f0424790b48764e0a9484be04bf04639212e8d37434601af945e43fb90b90654a0a94a8cd44bf046391a6e869d43460347c0d3006be0366036981a3c0d96519505a42bf30bb702c89321833223ffc11be056e0246a58f40b5458d20ddc06ed038703a1c3264905a123984ed82d2015e858b49dd0be1c100109ec841809e90d1754598d1e94200c8683460347c0d30069d503f054a54542169448bca5cc42aa82a9cea1c3f7c1e9e07f21449050081a2c288443812381d1bac06ee06f781bb42f8608c6422a816903360234b458b216740af267ae0800892742a5215542aba86e246e3a1b950d180d1f034901a601a3c0d3e233528754a01010f850d6049444632231d113e09474258022dc26ae1ee20f7087ed463792f38200a152950b886ee037682099108c0a0f0be18a1851bde86fa46eb0377c0ea007401424212510cca85c82fad174003dc216902408856e242f054a437a01be409e20a0f142804105118e85c8022a21fb50948a1120a5a17c3437821bc40e8a105a10b5217200fdaa84342a5225f83d94a10a2cc405a40cd815e286dba1b750d180d1f068b834dc0d34908a0b4805780cd80b16920d848e82d222a986e3a1b950d180d1f034901a601a3c0d3e4883059202d288aa52e6422187cbc22183d34277c50342d1c7ef4100550442f7e168e3b3e132e4a061f9e879648c71d39824a219951c0e0e7f0832a1748174c17aa501e98120bd5a9fa0c76c100517be8b1f4eb58b1e8bd5a5f8d321445660a8a5c32114c0451201506240d59810050dda070e072b813b5163c8b1f42181bdd824a219954fe685d205d309fd84f8c8bd6455f27e782b0815784fce17aa4fe0855e13e5106585efa9f214fa88abe03108311ceaec13140a58124a176e17ba4c4639fe0ea49f2e08028bdf439521cb10e5a8dd606ef81bc40dd4074203800387c104c8492442f06f24276c7a4041349e554ee8100643a821d491bac06ee039503a1d3b5440193acc1c094f40381e4ee89eda086013b60928866542e902e981eac07f907fb01fb917ae85a6039f239fd1bac06ee037501d093d949e904eb29d5c03770395d3b6c19150cc8a7a8237d195a334b06ee072b818902c6417b9176e654217bc86444322a319cb0ac1580200c875043a9237580ddc072a4c3d0bdf4332a19480ca056aa09288e07073f875882f7416983ab8275953ba01bb81cae9daa0cca8cc7466321940970c12510cca8bc702f2019c9128e8650300f06ea4376a1bc136628dd6037701bc40e98075203a2a17b8332a1a241a1e19ca171c05c51f9f17410d3306ed4909a1bb81c0e07520ec010f7852b9b6585efa9d743792040145efa2c7d163c857102b9075e42ff432b80b7c8cff4368a347c374c9c603ed49860200c12511c0e8aaa0cbc59461c0e0e7f03a9086d087bc9d290862274b48c7234dd0d1806be044301f61171c162208821e524e56861a028609c81231c8d37434e21a790d18068e03480355c0d880db706978363c1aac0c5f10bc2321d0ba80c6f0cc386339167e84cd05df02f5d1cfe86ee038704ee82a529c7c4e40918e44bf034dd1a7c868c0349036dc0dca984a4e1a1e52124e9665462f86f810c8a84a5138b8db7828627118346034dc1b1c09374637811602d049bd40f28844102e8010050928a1725190871703ccc06ee0249224990df20e76073f86c903678726e0b501ea639e5066446c72363d0d18068e06db8371930ec17505ebc98940fb0a6dc4aaea1b891b8c86e5434601a380d2406be03620363c1a7c0b8e0493a2c3d0c7c0c7f02caa2c9d09520937459f212d42d04249d0cc88b8e1364210c40b1086be46bf21a300d1c0d3706c701b880d8a06cd130d099f419ac893742f11cb0933309b144d383ede0b901c604377039fc124e86645355833590c6c1eae4346034dc1b1c1cb042d022ef80bc4045505eba24dd487485d4133ea225c0d9c92850b2906e246e321a300d1c06be03620363c161ea5d642ea02f5d177c0b3e459fa31dd318c249d0cc8992f5335a1a300d8806cc06db899ed18ee267d134283359177e1cb046c7a1b210d1c0d1f034e01b44126e847a16ef092746e321b950d1c069206c7834f8399e24de08dc05d60b610927433222c9d190e85d6031b033591b8c86e5434701a480da00d3e049ba11e80bc02dde0cc88d8e037103359177e72c2124e854a4332233980c5c264742e403edd4c3485d5036221b150d8c868c03470347c1a6e0d9f035d035f80d9c058845afa16c10cea048a0487811b80aac8b77425b09378332a718138b81e660e4201bb80df2070a0389038bc0e9207520339298b8190e8db7436e21a300d1c0d8e0362816810b2a8455044ba43a8633031bc0f6ca2b802a4216886330c878332a39fc0ea45c8a0b50870e208286ee072ba61e8e9d8401848f25010247488f4bc14191134d01916175e33be0c5c05d5164f043c02200826834606da84d3014e92f4414f04a3c19910c8a9e6233db1ea7225d073e473fa37580ddc070206ffa4668e978273d4bfc13a232a49ab40e9d05a832490bde462f82678cd1c16a10e141001091c891e421401068205410010a948bde52f522b1c0ac80f8f058ba1af90d1806e20aae8283c0cc8a5dd24d325dc43d025df8270815140ac487224723a37580ddc07420387106782a52283cadac69a0ccc43ffc4b98078803e801529141e8fd215ac85e216be915b1afd059e02cea3de82ea81930677c15290aa012962abb09274332227384a068a5e052f814c00a64076103be03bec0f4407c807cf83e980fac04980334013180a18140212a70152917bc8d1602968961d088217c3479321ba90de08dd6037881c300e8a0ad6082d02c5d0d7c8d7e46bfa1a300d1c0d1f036a81ab00dba259845530191124125a020a948bde52c8017d90c68064442aa857e528bc2f7d17fc062c02ff232192b8089c604eb2133427a415294a94a30f435f235fd0d80868c068f81a401a2e06dd069b04c0d154c05550247224794ac007b44200257e408e02517420523df90c5808f7064321f3918cc05c802708151438b81e660e3024a280ddc0e2f0a0b0400435f235f90d80868c034701a401a2e06ae0356034d8091c891e492101029105e041a250916ef1c6f0431068b014b44a9224a21e4d118944330345d0d1a8691434601a380d240d57035f036dc1a5e0d5e036c094c909f825340587a479d0c5815c0190d0ad70845904a85ef21ed108b22529456b817d90c68238a45930c8685ef22c3d0af205f64316032190af0059d03e728c650b900897027a290e938b81e66026884a287bf4100117bc8fff1187a1af90d80868c03480345c1b1c0da7036a834d8081485f64247223dc109c0bc639fd241d2f8704004493a152949b88464023281198119e0759077703be81dfe0f0e078b01e38080404041270a12183c2404c602860283c3b36a2db021886b7d15ae0b0f468b014b43c2685c802bc078583ba213140a58050c0220a4a2926d24678423850082a5292490aa8155d518481b891b8c8dc748c481a300d1c0d1f035f01b101b6e0d8f06d70100117bc999102fb215e40c680b0f4643215b0164c246e4423a1f282e620e9824a2199519bc0d1602e8065490e98874d43a723a7d1bac06ec037701bc40dd4070206fb81ce81c8e0e7f038086c90124c9c3e4f2602558477434580ba021724e2e079983908245147e50401424a2207c0890044903b803b9c1a2c05d04875040042a522f790cc8a471056b0283c18be22db0322a2c3d1b6e86dc421301a300d1c246e469b81a840d5206d5037001b881b9e06ac020a01058203c0cd642bc8671c2fb410053d582f7e0a9491894507a3098200221bd2cf4102a18ec0a0642822271831cc5009209417350f6448c86f7c1d310e9c8dd6037701ba82f8640ea15ac0b17435f21b010d180690068b834dc1a6c908a0928866545330299c2b1412510cca85d205d303b5c1eac07de03fc83fd817ae873e473fa37580ddc06ea0be19c608247290b848f4100509288492449326c910bbc22fd2220718217bc86644327019340bec8cd6431a02efc0cac33fe09c278a2080089274236823788ddc110437e812461edc07924220885c939081e6647e72417091d0947454799648633018d91efc1bb52b328fa208008927447b919e88ce040a82002249d123c846e0afc91bb820022f79461224014aaea1b891b8e868c068f81af81b5c0b17458b22b5c0ad805f642be040a820022f7945b60b17458b22b5c0ad8040a42be017d90daa868c06db93038cd8230f8e2e01bb81cec0e7f0200a12512eda23210e6281249364875ee0dd486f046eb01bc40e98074545bb074c03a2a2939196a38a913e9b2582a522f79169e23b94553015502aba86e246e32371d0d18068e068f81af80d880db706c7834781b5c21f202fb28f10465c23244cc881e111a6c1001124e8464023281198119e0402020203c1d3ace852e473d236942002249d0a94a39a42320119408cc08cf0201010101e0ea3a0434608c8115ae23a74507a2db858ba2c3d0862057803c2a14b40b9078620a948db7471704410f0c21724459a1e1617bc866451c488c810d180db70a01019150c888634031b017d91b5c8d1f06e391be85079cfc91950bde82a528ddc46f4862c056b8283c080099b01196848254638232e0587a10500af467d20f0814020cd8234e820021529149c05510cd808cb4465c2324420a010290af40b0f456b81e111b048be01e0e07840a01066c0469c8a4e11afa8cb845da3cba17bc8664519021a301b6e064448c8018d00c6c05f646d72347c0d540dc704ef21f4919685b6919248d2c1e5c852c45db092745ef21991465c2320434601a600d720db70322a19110c68063602fb236b90db08d1f034901a741b8e069108c7033592312091e4247233b82fcc046e126f232b4e17a315ccdb4462519241a350d22868e03490363c0db08c7608008b174cd08b1682e81bf485ef236380daa21f20bed22fe4b6d02b5d183c2f791a2e868d4348a1a300d1c069203620363c0db08bba08008bde458ba2c5915ae056c459d19b64317230485ef286fc430e17da0cc88d1e4e4e266951a3e0c6733d90bde458ba2c3d2db49c9c460f19a58a0102f7939f88db7436e21a300d1c0d8e036a81b1443e47cda0802849442208174042e49e660e2e06fd039081cc5024921bb8128e8e76073f811f9155c173020b485ea17bc8664435f235fd3330868c068f81b540dc406dd0322a18b00c5c65d60af48b3215ac4a760af2411e17be87024703a37580ddc070c074384168326484ed426a170b837701bb40e1c0e87041324168b874731435c0124a080284945142215200ac4853c04a3a22dc32c804bc445fa7a3809f045da3648209a3790251e0800892742a523ffc080c080e022201114088c088e0447824d80eb00eb703b003b1c1dac076c476f01dc8125e0a0f44f5105a42f90494445381189116e059104a3a14f0176e095f42f722cd90b32863002db0aee824a219950ce497c2429e82a3c3d72251e178e0548065b868482a522f79098c2239112da1a140d0c05500aaea1b891b8c8dc7429681a300d1c0d1f06ab8363c0da80dae028608981169e21f30767a889c2fb43ffc438607664e69218f027b48915170e225705cf076685ef219910b9007694f2a015e043e00cd64c7aa1b891b8e856d03460347c1b6e0dae0b4006448da517298296834580a181c6043770410543a0862d43d70bdf4ede2311c0c142c7e0862220e111305f0d0dda86ee03a9040180a5a17c3437821bc40e8a105a0b3ba2d3c43a08ecf431621eb85ef21a142aba86e246e32371d0a5a068c03470347c0d880d8f06d705f0d110c06f043b321bc40e8a105a0b3ba2d3c43e61f361d9f0b871100a55750dc48dc745cf017200d180d1f03b321da50d7c0dae2bc521f7433222e780b90076642b68481d33a00c570f2a0cd685ef22e780b90878a43e0335a2418863402bc85a082a5214e03a8a8c5e2ecb1e4b124d0b4f090623b3d21688ad7036226f810d1806e22abb076643b4a87640c88863402fb21b550d1806be22dd0bde46dba1b750d180d1f036a835fc0bec8af6162d0bde45a7848311d9ea1c74317019151b6e9a793e811bca0fa01cdc837701bb50d9c2e783a7a16cb0eb0103a85ef286ed183c0c1f22290bde4322266600dba8b16468f818488ad476002f6c10050872043d104d0b16458ba2479091c88360214840a85ef236dd432c457e124e854a45ef219910bec8c67060f8273d1a9c8d4f43460347c0dc40d76066b2297c0a60155a08008db7436ea1a301a3e0d1706a78273d09d084dc2bfd062d04cf11338322a19110c5a422e080086d5436c21a300d240d4e035f01a44139e8b164da3165f8663285d8663c331942e0331e18be2c9e11ce75ee17be8665465b81974e9041bb42eda718217be86654329019400bfc8cb60ce516770be1a0e984ef970c8493a15290daa8dae43460347c0d72069d08c7121a82a52199541b88cd7107403e580fd407a503c101d980fb00fd70507883a5168c0b4f07e728428424c1d2c0e2ea1001124e854a45ef214d014ec07c1462f819151b6e86dc436f21a300d1c0690069b81aa41b1c06d50356035dc231c093742ab22a18096c04b404ef063393c3804d002fb210290c680afb0b450401424a2186838b8056242568721038c086ee06f701be41cfe0752045fa7328198c874c474f237581bbe0742070f064c909da842e041321171135c7a32080284944332a29fc155c0548034103dbd18de20f0430d033190e98874e474f237580ddc0ddf037a81be436a08e1e0257022fd08b8842e09db054a4e6da7b640c8886de4348035dcb3f47184820c16a0092896cb0eafa1bb81c8e073d073f843dd0bda895e05e39cf99012a2d180a948bde433221995241805a805a783e580fd407a503c103f390fb00fd7104b2186841408634063b882d40bec860103000721038c0a06303770331d0ea4067246730194419ac87c14371214d408e06f120cc88665436aa36b90d180d1f03730371c19ac8ce6033921d411bac074c06632331d192e11940677a1750197c6e960cc886654e3021bb80ea4140203392339819ac9eaf0dc506654fc7a718114fe06ee03a9050080ce48ce60de52077833223338199e0668067d019984032202545a308204241882020b501f660b500b4f03d281e081f9c87d8031b07e4040be1ed902a52199539081c60437701d4828040672432226f590dbc86550348035dc0aaca0630331219440a6a1f060e988e9e46eb0377cfa9c186840541c6043770789d177c20550e8f250084074813a1a6e869c434601a380db406e810238cff82f1081051a3e0db61023833fd3d5e373e17bc8655030603319187c8bfe21870bde436e81ba4190e9ba74316018302fb42f790daa86d646d721a300d1c0d1f036d036dc0dd0069d0643a74790c581ba743060c3e82a5214202c289eaf0dab1e3d0cb51ea7437701c641c7c0e8703a707dd908028bdf456702b3c26b01f6608028bdf4fc8a2b18159c0568076383bfc1e8e05f8100522d180b4a110c44530fb682a52199518ec1fe50fc187e213214182f053f819c90bb805ee473f21bb0171c0e0e039801d180ea8095f4990811481f6c86320f6302b58141e18074adf8325c0f808470029a815593d7e92a84f6515dd8493a1529169e0fb6431b07b183f8e8c360aeea1b591b5c868e068f81b840dd0069d049ba15100bc41ba74f6aa1d310e9c8dd60377039dc3c4e8bce42dc028dc32d47e5428047f12143c5696124e854a433221911334a1bd64f38036dd0dba86de48c48195419f6093743460347c0d2006a106c701b801b9e069a06bb815590a681fa002b127e853e4004580f1e825b90b44865a42dc99eb82a28f6e8332a1c891c8e8dd6037701d400e9c06724331219443d981f020a94866442a6019f8deb47e1914fe06654e2e015890a7c067243a8279903a947dfc3f06158a3eb41c613d4f08ef3b2d04944332a14f812bc48fe0cca87224392a37580de2075003a0819c90bb817ba08028bdf4332a6428305e067242ee014f80bdc873e473f21d011bac06ec06ef838380ea806fa04afa721c118c92934acc017f9085a04e6050f01978292c2d183e9c874c474f237581bbe06ea03a10387820b419324e8d04ed82002249d3e568406040701118111e0b4f0767a18d83e689ed545df0799cf5842f791b6e86dc434601a381b1c06d50362816810af205f6431610b48f5821bb83c4e8bbe02d0a36390d180db7062f864182a527c4d3e4e0a0f3cc5061a0663232f83d6086ee039e82f38f13c249d0a94866445070414521461bd646dba24dd19f6068c023c81160ae0c1001124e86654e2e07ac10ddc073d03a90789d0ce48bbe029f015893df8880f023281198119e04020202018d83daa0b8e3c31054a451b818d83de4854503cea2f39141c0cbe0acf9e5282a527b543db20bce42dc07bad0d187b360800892745ef2345c1a6e06e006e784624126e8cff432d21840171c15f9058b210290d8084782bdb054a4553846392b5e19120c3415dd466321b590caa068e03740cff8afc840a86db97d3823802e3848f41b612c2486920348918982a522a9c231c869d4f382347c1b5c57760d7286ba434601a380d9406cd2fb3040142291eb3864b819441e7c84700a231bdc445fa269cbbdc1c38f26c1a301b6e0c5f190f04e204e31d1682d9224792ede1b362ed2199632144a7209288c760703838bc0e920947431c82a3c503c12511c0e0e2f04a3a2a3c116e14120e988e9f46eb01bc40dd4070203809b42837824a5c2ff46d2808a022fe17be85fe482d02718e0dc209c20546d2845fc273d3ce665520cca8fff07f3a729c396c1bf4082d019c9092484810f3ba6be8193e331e17be9ca70f35a19742ff41001139e926b3a890d374f1921a300c585daa0c6c7216394e0481082d06be866341bb8f13c1c091c0e8dd603771e4f82002249d17bc856402b283bf80c6c064446dba1a301a6e0d8e049ba178859f410013c90249e20a291fc3c71050d3c55070c03a603a1cdf5c6d8c24a41251329808e7128f0446044781da50c6c0bbf0e6e85a182a2873980ac4849248a88e4785ef2178837228458030805a2820022f79099004c92f551bf40f0f849285ef234dd0d3a868c068f836dc1b5c6576116e1e4a0a948542147d0545148d04944332a381c1cfe075204a3a4a2c5ebc37583a64125111fc115334cf054a4316813440a6a489a0a948a0f0f08878481a2c1df43c1f1d970a950d160efa1e0e82861adf8f04a781c3c06155d0efd9adf83c1216a0ebe41430398a1cf7056b0f0785ef21b891b8e868c068f81af81b5c19a2161f0bde428481de52c0e05f6484586660cfb42ff8139c1d8a0ee8277743ba68b4f028603c1d0c580ad70322a1b710dba868e068f81b341afe0b0f42bc01e150b648c97218b054a4553055753ace86e2424301a300d2806be0ee9016a03c1415b410de2c5e3b5c1dc9437701c381d0e074e02861beb8703839fc0ea410f742f6a17503b000f07431602b7c0b6086cc4acf06cd8200a2f7d0dda070e072b83a1c0bfc96f3431082c790b0006190413210842764100508621da703c12110008781687104d1d9b4bb6a1bb5242686ee070381d4821ee9d8002b683c1d3a9c48260a9487744ecb2764d154c759e0a94891742a9048d834c21a691a6c868c068f81a400daa06dd03601be185a307619110c05a40f0505a403c1276050ddc0e573abf050c362104944ea88665828607314e7bc221cebc4251d08fc209a0b00209a092896d60b658757d124c849243770381c1cfe10f742f6a12b00972251e15fc0aff02ff22b9c413415290aaa155d4371247a8c0f417b5176e48ee0ddc0e8703a71d3882ff212510cca87424743a37580ddc073e070381d4821ee85ed45db82ed821f0251e2aba86e2429701a300d9805b042d921750192e443a18bc13da136c102a0cc8866a03b701e2824de95af231d04014b43821d810fc209a231458c617be9d300d872331d163c8b1f4617818202ff4594c5efc10010864043408151c2f431719b6820021b612cc486920219010d0b33c2f7d0cca865e032e017f9193e19ca124e8f9603c101d9849bc100517be84e404e386d682ff42f7d09aa04d639af04944332a251d0e048e0646eb01bb00e7c073c02f6a2dfc0d022f3a18de412a124e8db7436e21a300d1c0d37035012e0831a015e42d1419150c88862e37951ce30ac504f80ac50b4f0897266152538915936a7049442d406c4125389985437701bb41bfe173a4c79037bd2e0e44be092888fe02a291d78d9306658547865900ac48bd74d8c86658bc60d8e8de506448332233590dc499f932d71c750bfd0bdf43020303c27741340205416850b408578178d05e002bc0b3e83e0a3e580fd465b60928866544af014f825c22f5e09289c5e44ab9bf587ef22d38463c64ec5efc1005169e08bf42bb2205822e41a083394199119ac92002f1b07504d85a3758090206fe092509c62085040045ef219910ac8056507c781f801f8e1806167d07424743a1d151bac06ee037881bf81c0e06f03685152e0e85065c198d169117bd0401441326be8e2bc17103e7417103fa410010c8a99b6036ea5b6808148d1f026717d78e38232d8da0410050902042d0e3e21770dfcc327c213819f2177e6e3e0dd486f046eb01bc40e18074c38a5067243288519845fa37bd0df48dd606ef839dc0e80569a08028dde070f0209909ca13b609288665466b86eb50d04068102b12391d0e4a86ee0378837fc0e82092642560bd7837701c381d0e70b638a2056243912391d1bac06ee03a11c2e837521bc11bac06f1038601d14df5c100509289bf5423902398095808e704ab071050e84874546eb01bc41bde06fe03781c348e0e270a90cbc70ca0802874c43a723a7d1bac06ee037881ba80df2070104132455045fc416808029c22198d1c2c0cc9070e03a71beb868f2666ccd2c2f7d0bfc8c9f0e11842700cf89bf60eab040143a623a7d1bac06f1037501c0481e4705cdfcc33191d3c8ddf070f04ed8200a2f7d0cca86820e0122fb8378686ee037c822fd380a04924216820990dd48dd603a501d30c18c1c0537c686f11d3f04014d4726ce0366206ee0249220990df2042d117f0665433921d490ddc40fe124c86fe438021c051bac0ddf037881d081c3c0e9f05efa4168347a0cc64276a18602ff4327c0c44331e0cca8682367f19c90c8b064542caa481436e415c841341be40e2a0e47045fa13e90a02158a124e86644de5019111b6e868c069b81b881b9e09374dd38cd689068db78cc186648623923d8332a39fc0ea410f817af068c32a70dff074b81d38124c9b7b0cc50665463b038bc0e9207520757828180ce4863a0d0904944723839fc0ac4897717af0665472381d48bdec1251351c9b3803770249909586d420a94854437230665433921d4136fe1d460928874c43a723a7d1bac06ee037881ba80e040e77073f81c04124c8492425606ca4ad34178867fc1934c00c191119fe955a1b6f0494424921bf91bac07020733039b8128e8b5602f205c282f20170916ce2f5e1bac06ec039f01cf0ad34239c32a412490dfc8dd6038c01c7490ac125120548a7603770381c128e88fe024921bf90e028dd6037881c741d3e052445138662849326d8424945c9811cc251e09289b2a207f04924940052583770391c0ea44a36135c209a08028494441f811c822a65e0a135c406e0ddc06ed2e75105a09db06654723839fc0ea4056248818bd786f7a63811bac074220b50400421b02c5d106e13a2124c9b2909250620198d105a198d0401424a210b408fc094744ab08bf85efa1bf90e028dd6037881d081d3e6a2e17be86ea4378237580de2074c03a29a8b847f1afc8200a125109026bfa1a0e2f3a2150335a0928866544932124908ea047204a3a12e00972056245eba33dc2ef42f7d0dd486f046eb01bc40e9807450b298cc682d4104185a7172983a706a39187e331a0802849443a821d491d4e8dd6037701bc40dfc06ed03828249909248826447f811c84a3c18242ff410050e988e9e474fa37581bbe06f1037501d081c3c07010413264c9107e249a0a94847d02a0966f8493a152914dc102d4326814700a82051042388937847f894782002249d1ffe0465023302338119e0499077703c380f108f1603c701008092c092e0d3b01e09173c052d068b02f79350e064446dba1b750d180d1f06b7036381b3e0da7036a81b800dc4069a02fb2305835621ab60d590785865f06a390b5006ee20750afa0b790bde433223ffc0caa0610030886a7d0b501a950d4c83359178c0ce602d121154118c929c4c85112083ba26818344605a80d4a8196516ee8bbe0d47243e42f6c199519f41a8e437701d4821ee928b225d0bdf474381d380bfc8cc64302866286eb07428d3d8191535020bde4b402667033242f790c6805f6436aa1a300d9869ae17bc8db7434601b54b404217c41342f791a2c1a5f02fb21b551b5c868c068f836dc1b8e19a80c8b0664433b0339c2d8c18d8cf6c2f7d0e1c0e8703a7068f420b405fe432f0cc6860b014b43440064546dba1b710dba868c03470347c0d840d8e06cf81b881a5c06ac06bf818d0d25412491cdc8dd60dfd0bdf4d1403c1d0b20089e05a7868e4207486ee038703a1c0e9c05fe45efa64c920b40609198f066442e401e1515ec1a01066b2168108aa08c646f7a1be51bac06ee080f21d080e1c04cd3265057934490c46026b0377cd10c2b58587c15290a50147a1c3c13ba0cc88c560cff818d03330064446dba1a300d840d8e06cf81b8819ac8cfa0d0081e150b9005790587a15a818be0f0742c802d3c24fc92630b41054a454b81534c0f438791bbe3a7a15ec06560b790664433b0339c0c6806444cf786dc8346036dccb74225c45fc15e4587c33e866b41915240e86dd4437a347c34ac1a380d9a16c60c5c335a1b8e335a08008bde4ccc066940c888b17458b236dd0af4068c020521b5415bc17da08008b0f441719818200215e40c681998032222c3d1b6e882e0346066050d8442420dc48dc743460347c0d7c0db706d7065e032242eb849bc249d0a9497d844f722779153e0a960537831b8126e85e2067fa15e008b0065a44b721474bfa4345d1a3c868c068f836dc2d4e19160d7c8d7f4ccc21a301a3e06d5037101b74cad419110cc88c5e300d0d174cd00d1e8b400c8682bc85f6856f134783460347c1b6e0dc733250dae468f8371cc03415e458b41af91afe868c068f81b880dba155d0c890400431602b5c190c8b0f42ce810980b2a84140815044e09ed092742590459881d24544249418d00c6c65e60800864446dba1a301a2e0d8e02052211c2d0465ac66b42f79162e95e5162d05f646338cd683460347c0daa06e2036e995b831a06448aaea5e2c28942f790dc48dc743460347c1b6e0dae226d049445efa31d80bca09760be10277cbd9c17d918ce19120c888bde4332218d80c680cd6482a05f684db85f686b3851285efa6518332c12510e989944225f04e40bfd04014376837fc09248926423f104e832481928331412510e9c8e9f437701bc41cfe070102f6a12e424941989198c86050ca919301e9d040045ef21590325e1f6a31e6335a20b413ba2086249a0af0054a456b06435161e8d0e06bfa44c0c7a4199519ae05dc264506ee0e9d049445efa2fd817ee0f36468b01740207486ee0376837fc092489264b9d264281bde86fa46eb0377c0e0407400b7b094782e810ee82bc18f582e4032f85c34125112ac5fea118c88c74b7801148805419952e94110f319304944332a37bd0df48dd606ef81c080ea007240bde89478217082685df8cd68c7197558baaa18b8322c12512538849244ab85ce90cca86fa48902377c19ee455608008c6f0b86a4bcd0adc41262b642c3e0dd407022015040145efa37bd0df28dd6037701ba80e84070e0276a13b909a809a702ff21394413447a4463c462415ac16220800892744f7213d1088a277a2ef405624afba1c91116c0ddf2ff7092748c702479091c846e049ba11e82fcc87f603fa155d8200a125117be86654c4ba2578095a095702f62231d0d020d0606f7a1be10df28dd6037601bb80dd40710038b01d080de40e9603a70277c0a0888b60413241680cc2865443040182421145d7114fc86ee071fa1c810dda0dd6037601c080df05d0217be8665463b0335c30bc18794557033dc0bd88bce445b84cd1118c86ec06f7a1c441bac09df038b03a3cbd9c5de8179c18710bd9073e48179812839e261910dd8375e0802980c42ee02ed80e048dd606f3037bc0e18072204632231d307e158a1cee873c46eb01bb01bde0e062e81053d0bbd05bb43024177e46f7a37580e040e770c06132282f725b5c2f6c12510cca867242a40158930888e7e43a021bb01bbe0720037d029f9095a231e092885ee42f6a25780bca60c20a0416ee08a9049445db017b90e7c874046eb0377c0e0406fa04632231d116e464e0ca8198a3042251e0ea08ea746eb01bc41bde073e038290378332a15140cb85efe0c8a864443161680823e0a3f8381229f91bac38fe2fba1dd2080089274223022384ffc317809ec84f442680432c44f4229c114c29fa0e7c874046eb0377c0e0406fa2e8104944332a177019ee177a128f053e2f93063619ad06f90bae22298463c18b80baa33be0d185ffa09a817fa0d280db708c80438837d08c6825605ca0463c100509dc84ed441f101b8ac6066485ef219912400050046af21a380dac0dc602fb2195866b4249d0cc885310a1d092742a5212c48dec5ead0df09159437602edc114c5d9a08008927423281198246416a82d9418b427ac353c274417b50bdc85e42cd90a0f0c8917ce080116e442f21213841b091e8236012a90828247a0aac85350a9505dc0cf9068c2f7705624bc3a1c89205e10b608030665472381d482edc158a0d585ab60ce485490ac50d572d5b0494439121c951bac06f1038101d0491e41411140c8c2e0c73049448a78251d151e11432e011790080317940cc90d77434806de83812381d0e088dd603770377c0e180e2707438389809e05e4a0a9486644bc8a317c0a70064546dba1a300d5c06e22e5b177f17bf0c5f244d08c64463a22d8921c1b8923f819122e6a1b8a0a7409a602a2815891c8e86ee03870138427542f7d0e1c0e8724d109a62df90401446325bc0116c209a151e08b702b125be446341a103394152914de046e04f3a12310d58868e0d33053d0ce50401443f821dc413436dc322c1d48251643de12bc158a1c1c257e0d58904d0c8b04944332a25780a7c130517af048002390826824a21be41c0e4cda116e251e0ac48a770ce505450ac5066442bc02c3d0d7c8d7f43460347c0dc406dd066b218d832241d410ea48ea746eb01bb80de20def037681c14ba041a3835a41005092888c64463a22d8116e4a3e080288c64463a10b4083c209a0d18359e0cc8869c469f21a380d240d5e0372833590a948c6e21330536143f08a7118f06fa493285ee8200a1249124c847e2049067242ec8bd7885605f6829d09df85ef2345d0d22868c034901af81b6e06d80587a19150c0417da0cca8e47073f8158919ee17b209c413b60af05bd609c2281e138c17fa08a20b3648e988c7824a244b90ddc0dff0249212e4097005ed42b121d050de21c9622e404ee4b7b89f683922377c37d418102ff412e42f6c2c3d232435fe17be858d430a8b1f822808c78376070d841f04ea824a21ba90dda8dd60377037bc1c0e08c742290947824a219950dda9213437702f1c1c0e0752087ba4a2c4a3c1001086c59fe2c10585220b44b960dfc8dff4380a37580ddc06f103a101d401cfe0e9f2cb10c5f09ed072a472ba1cb11bac06ee06ef81d080ea00e7f074f165882a5211e40a82147a0802849445efa251d0e048e0746eb01bb81bec0e36037682099132c04cc0ac2a1461194e11da18bc13d208008d1702052137411ec59be1b8e55760f4c86240200a2f7d132c099703d3213b1173c070c4387238791bac06ee06ef81d401cfe10f7474f167885ef218384df4345d1a3c869143460347c0d240db706e381b602aba44da17be86f04b3ba1bc40c440c3f03a285fe831a05f68433840a829c055682002102908708d1743460694897285ed837521bb524268dd6037701d300ea412e521ef06b106b70143428f4251d178e4a2e09ba102a08dc044e095506910815050a1eef050a0f6d16470801097e036aa58490d1848620854102a0cca867242ef21970194e05cc0cc50bdf45cf017b90bda92e5461f818882ff432982ff4100517be866544cb0265c099805184523a1944ac6c345c24f0102a08008bde426d042380bec926b0815162e48f516318200219911ffe08f70487010290adc058a42dd016c10b6486740bb1048e448f211e89e9c249d0a948bde4332234dc0dc40dcf049ba46382aba047a0543012390d348d1f06bb01b740aac8538066b2178418dc0cff4321219580c5a17da17bc8c372b410927436aa36b90d180d1f034c01a74af841b602fb44625208a57760d241b620cc886d546d721a301a3e0db706e384144237c42ce099c102a17bc8664431303138643c237c0adc4f5a0ac487224392237581bbe1293037d08c7849ba463808f4123a27a8123a096a2dde08008b17458b257890adc0af7208d0602060f05f682b7040a85ef22c5d162c856d057b05f685ef21870186c17da124e86d546d721b610d180d1f034901a600d3a0691049ba46382312047a122f092742a52428c190c893748c7036dd150c05e0022c011e899041a844b7431bc3da4194433e410052b720826482d013542774100517be899604cb84ea856b05565162e955d48dc86be83460d3788fe0d3785efa19950cb8065e0339217f90ea486ee1d0f0bce17af071d0ac4232f8523c37581c6c14620c3a17da0c34331a0d18068e037101b702aba19160ddc1d4a0cca90f742f721bb80e7c90f446eb019440ea019ca0ba00b9e0f2d065c0ce506ae03710408466b41d48339437e80e3a0485148d040145efa2658099828be08028bdf47ff82b18159c0acf02b4015a417f60ec7077f83d1c0f9007ca07dfa1f881f8c07e503f301030081c05f802fc84c100f2a8d1602861556824a21995128e897602f2811810ce48bb608a9056c0815054a433221a1884641a306e7c169418be0ad6240f092745ef24d600fb2940205c7051f10b9007dc4a8b0547c0ac48a7f02a30151427288f6e422a854a10c34061c061b017d90daa86d646d721a300d1c0d1f06ab81a881abc069d06e3846382a5884a4049ba11e80bc025ba09da8dd60e19049444a3a1c091bac527e0928854a4a2322a982a380947470321bb00dec547a155c538a0ac4854508b90a76095401589118e854509d78f6e824a215290e448e464723a1c911bac06ec03770377c0dea070206f381c380df408c64463a115429f8849c0a7f85119154c4aa20c3404ed4270845c824a22f79128e88b707b7216900af00c6f0a72a18680c380c3602fb213b90dac8dae44d301a381a3e045446c7836180b24423e0a9494464553130282a52199518ec0534053b014e814ee14bc0a2322a98298a0672432e05328118c939446f7a17941bac0710038b03a3c0eac09df26cf049449810251d1c0c93f027b1049443a823a9d1bac06f106f781c14118c9302128f0bde4332a18680c380c3602fb21b550dac8dae434601a381a3e0d570373035781b8e14a3033921d411bac0def03910527c118c94091edd054a4332233e8211852720cc88def0386133c824a2199119f4065c066b23178290a066143a621d391d3c8dd603770377c0e04071d037c83878128e88c64277225bc144c1492192e05150677a13b90ba805d50386a3ed90dd84cbe09288665463b04105263206ee037e01c380e38074e0a300158914ec0a770890023192812140a44bb017b50e7c8dd6074781d400eac063a03392197034242ab80a8a0a8e07b72515128ae861a066321484276c1529288c8aa6289f123a43288507108ec85d921c304944332a4ebc118e89560257050710bdc8651247d054a4332250050d0c0d0e02aa833590dc48dc646e3a1b910dca868c03470347c0d200692034c01af81b6e0d8f068f0361c1a7c118902002249d123c848e446b8501c20829319037701c700e9c141a4557050710ca2123a4252119783312148028cc1001124e8562453b029dc224008c6422a850241edc940a4258024dd08d805a4084a840a89ed0494845b84fc098dc249d0b9007dc4237011e849bc283c2a54125126fe1394422a84f750a8a13f004a3a4a290e48931946ef82e1c0b9006fa03ee24aa0463c19950e048e064382a37580dd806f10391037ec0e3c0ea702b1229dc0ce4865c09ef0121409c2149a0b904c4209288f6e49e88251d1c0c86ec037b045c858ba45e048f41a4069b423dc11be425e124e854a43322129014ec13af0463a22981f6c8c5f02d28191521460db7436f24638126e868c034802a181b1c06e003710373c1aee0556429c0335918dc05e202d1233fd0af005790cb5066546f7a1be10df48dd603760377c0ea0073003aa01c900e8005624547019c90bb8065102f724c840cf88b8707db231580b4a0ad6085384624903c12510cca88c646f7a1be91bac0ddf0381039dc0ea0072403a00251d14ec05624547019c90bb805ee42f6217205e7412510cca8c76025801518268c0562429d029dc26c808c646f7a37580e100710038b03a3c0ea00756095ba277c0ce484b9032e01a110c7484e1140d0494445b825d812de0f6e49aba2e1c0b8c104143ee21bb80e701706173c4c7a0800892742d204641214610a7036ea4638126e9189068f81a681afe091e458b211b00af4102a0e48931946ef82e1c173c05c8037d01f650fb89302118d08c64463a13b509dc8455044b92ae84a3a22dc463412510df00e7e0463225d82f6431d80e60074625310927437121b950d180692069f834f8126e918e023704aa85e705ec8453059984b721a30350c41050b1a86ee1caf050a094508c6839121c910e4a8dd606ef81bc40e0406fa03a090378332a1c090e0a8dd6037881c880e7c0ea702b1217b514ee0bc70ce5050c26030c5f0c8b045525ab0494495504b7d11fc0947438121c151bac06f1039101d301d4e1006097812a982d2015e0258a1912123e12ea02b1248e90a4406510cc50665453b814580ce4865c0cc506654663a33190cf206810ce504aa126f12c146eb01bf80ba0124a0d180d1f037101b7419ac8c5e0c8b08b707b7216900af00c6f08c8236dd0dba868c068f81b081b1c0d7f02d022c3d15ac16421b6e868c036103638847c12510e04070803a80251d200c0546095ba25d80ba049ea0cca88c6425e21be90bca0ddf033921c9014ee158a099a04d808108407866b423980ba04a720a9488a607db2283c18be05a5056b019150dba8d1f06bf815e0587c249922a2410609a4407a09ac17fa0c6216620de21d160dc489ee43460d578200a12510dd4070204132227c4a3c1589151c19ca0bb819ca092888b702a28251d14ec158a1a3e1b1a124e866442991008829610ee837f2375838ec199523ee924b05db06728830849289380400820022f790cc886ae036a817d92116062808f409ff85ef219910c4c0c4e0c85099f09d105da128f113b0c8b04ee48b90311c2ff4377c3a042edc8acc121009288665422a823191bde86f846eb01bb00e040708039701d400e6005910803016690b3088a605db04481128e867245e790988200a1d410ea48dd60377037bc0dda08c7422888268200210a0109c408e0bdc90aa0ce506210bfd05ed42f20947824a219950a8c0a8e04a3a19c90e0a86f11d4f0dd60ea1040045ef2132009920eb608c7231bc215c1a7213dc8642482686ac8912064586778cd688e086dc871b238dd1bac06ec038101d401c8c1065238511d4118f093745430556834c118a82002429c2054287829241bb037941ba90dda8dd6037701cf80ea4416e2372335a1ffe076642d4076c82d2818b0162e913a0c8b068e0d8b05a408c8244e858bc31bc27f4199118dc108b48560cd683460db78346034dc8c74463848f413542114100521ee86ee03768209908a208c746f7a1be91bac0ddf03a801d0087ac1a3034c4438837cc213c27f42f790bec908b030904fe82a522a1c18dc064246dba1b790d180690069b835dc231c155a0b482c3e128e8562487d870286eb0def888206f882a009bf829c0cd682ab235dd0d2006de2321094744132381d0ddc1bb6124e869c06a3824dd08da134a0d1c4702200c158a0d1c46fe0db846420d5813d218bc335a12ce155a08dc040a423c0937834606e28493a2f790cc886260627018a00edc078a07bba19091b6e86dd43460347c1a2e0d37035701a682312118e02472247908dc093744b3825984ffc102908f4046c126f068e1b8d048e448f211b8126e8478046f840a829c054a84530947868f81b7418de05a40c89092742a5225f8097c24de08dc247a08008866021a840a8493a15290cc88d370371024dd19ac897e053782a1c091c8556434d2347c6bb434d90d201b02104c885e140d068c068b840a85efa13b90c2c13aa175c12aa0af02c5a08028bdf4332a31d80842059a4607833d809f218c617be857404d7016690c0813ba0bec868c0dab0a8719ad056d0bed068e0d9b0d4f139f06fa48902377c176c07400bdd042d092506ee0703894783770dff842b88c68332a1c090e0a8dd6037881c880e7c0ea702b1217b90bda8bb62207049444bb844090ac48bb60392a17b90de21d06162c86dd468f8d7f84132116889a417d90c5819160874231a09d0864546a7a347c36ec41204a3c12510cca8e070723839fc0ea410f744a3a17b512ee05e502b1233dc3394443c2b1412510cca8def437d237581bbe070203a801d00128e867242f285ed858b2273d0d8286920d5106ee0df305480ce510f4437710f78200a2f7d159c056807db22edc0bdc90af0b3306ec0e610d070ce504944332a179412ee067242b121d411bac1c8a0ddc391e0ddc39fe0bca19ca1cfe0752080305ee85efa3a1c0e9c05fe433121850663c100517be899603ae81de01e8c0f5603c8a143008821041427521bb83874100517be85ee439f239f91cfe8dd6037601bb80e84073603a70331d0cc4861402ff22b380ad22dba124e854a42ab2259c48b4249d095004a919df054a42a0014a051f432f80cc4840145efa1d311d3c8dd606ef81ba80e840e1e02ff2416809c804ed421d010f841342b5c2cac15290cc89051084606458846873083470357827f436b91a3e371e0ea08dd60e7d0ce60ce50bde43322345d213e422217bc8664469ba41f10d1806260627102e85efa18100c0c331e150e13fa0a9212f208009005124f0c6f02bd032190b1285a04593059082c805a0826c89cf83760e7e86870cd685ef21991189c41ae0a948bde43322345d1a3c869143460347c0d240db706e381b608384152917bc8664469ba1a751a7c868c068f81a481b6e0dae03728414419ac8d0e082a019110c6a17da124e8fff03e80937882d09d685db8947824a21304130e251e20b4331e0dfc8dff46eb01bb80ea00e7f080305ed85efa31180c4017fa124e8664424d0cd682a52343818ae19160a94868606370644823a8826834706dc8346036dc18be321a115e102a1bac1c0a0bec840a436c21a48348c12b02f741884276c1d48200c40ea080286ed06ff820990900124a0df20e07073f8231d118c849442f6a17b912ec04ae128f068c0d890dd60dd50db7190d054a45370293c2ab410050dda0dff02492249909000474104d054a450709fb82a522a1c18dc14020a948c5e029c09ee84e388268200a125117be84d5026b017f90e848e8743a2a37580ddc06f106f78381c0de008c644a3a116841341529141e279e2002199608148937468f2347c34ec1a200d1419ca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18126 22221 == pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18126 22221 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 183, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124

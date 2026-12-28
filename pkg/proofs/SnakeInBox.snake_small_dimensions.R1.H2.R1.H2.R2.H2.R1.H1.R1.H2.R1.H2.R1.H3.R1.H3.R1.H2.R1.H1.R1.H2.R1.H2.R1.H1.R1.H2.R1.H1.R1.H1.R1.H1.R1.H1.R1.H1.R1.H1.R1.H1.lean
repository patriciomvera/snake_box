import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 96216999387271) (leaf 96217938911367))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 119307280507017)) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 86322065875085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29139809902597) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 66524816023607) (leaf 66524816023605))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 130306960662733) (leaf 139035177109789777520525452)) (.fork (leaf 61028197556295) (leaf 61028197523471)))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 47834326425623))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104664461525)))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440393785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315755)) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4276489))) (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4210987) (leaf 4243755))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4243805)) (.fork (leaf 4211039) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4440453))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (leaf 4456951))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4522491))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (leaf 548883))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8b06a583c2c43e225e095a4c7d3418563c49051585d7412ba0b0704564e5261742098094a4c7ec415960bcb076585f2c10d6176b1ab082ec464930c0906f8489264c2217589e24c2b2c17962b31076585f2c128e0ac71e788d5827f130df105468a9c26f131f4d0bba82d341a9a3cf111c4c25742eba08ac96c4c5d342f3a35f092c4c3c2c2f9939898ba682a8c1bba0bdd06be4fa262e9a350910f885d9416ca177d04d68b42245130b990fbb4f22617320ece9644c20042eca0b65158482f141d4a24809044c26b41bda17cc9784c2f14130137099ad08cf024e132c211d84ce8246a112b098ba685d9416ca0dc51684c2a942f9935098ba682174173a17cc9484c5ef41c5d310985f28345242130c010fa682324199217a89304cfd4416e53a0986858a8262ea60e3319e0488261c1a38089e04c2e64159d2c099e18830ca681309090ff088fc270130b8d04a64a0261d460acb05e583b2c2f960dc7056388ac277e3080d0bc68cfc616aa08b491f8c31f412120a1104aa4d7c618ba17cc92f8c5f2c158d39f184638358a53e308f50bba87eda43e30aa306c9884825de30e5306654dbc6194a09809378c224c17193af1850d8321c15ba0c689178c2a341ac53cf187518328c11460ee305898358a51e31f250bde8a1441d160d8b072985d4c11e609f30bb98325412ca09c506f24d5c618960d2292b8c30043f620acb06b5839043fc20df09738c3834128a09f906b14e9c6180617cc9538c38341ac532718ff985d4c1de53c718fd68222c19160e5306a98392c131621909038c21ac1d960a5a97d8c5d3415460ddd05ee839f25763271104564cec61a0e08ac91d8cf7842ef93db1853489c446b6308dd0456496c659021f8a9cd8c2d74115929b186a68c6c61d1a0df090d8c7ec41d460ef904fc837c41ac608eb05158271a456317e306b14f2c653a20b229658c8b44164534b184008ce84130138b1840085d342e8a1f450bde8224416fa273196c0832527663085905ec4acc615960bcb076585f2c2ff60ac719a0494c67ea21fa29c98c2a8c3f460e4304a58354c2f152e3186a98322a6c63176516f085df274630aa305de8f884446322610fd14f0c61ca60e8a9618c5d34175a09ad1c18c2c8c506325110bbe4c0c613960dcb0bd54ff4672a20e8a97e8c2a8c15660db3072987d4c1d160b4b10c84f7461be2094511b0835aa4ba30e7d128882c8a53a31ffd0fd14c74615460a5305a98394c2ea61f8b12688352c4b2132d187298294a45a339510fc54f3466f2220509668c7e8c130609129268c5d341d161f8b073e827b41a453f5187298392a5ea30aa307458362c1ca6175307258312c3f46098306914d5461a462551840987e8a72a30e5306198814262a3174d0be68f9461a1617531b28c38cc40a12651859183ab42f992a51847c82ef41cfa1fe91628c3a2c68a30e5305d9491462ea60d8b1428c5ef4172a0b7c9028c5ec42f120d8906b84de4615460c3306998394c19a60e8b0fc585d2c1cfa2591869182c8c130631918bb187e8a43230e7d05de87e8a5d2317fd0fd14da462ea60d0a9348c394c2ea60e0b07258362c55413c918fa6835b451213491840083a842f4209809448c5db42fc530918bd48386416d209689788c2974462137118614839e24e231f4d0534824742f5133118ba98312a4623085516104f446610217a89688c5f341ca60e0a9288ca784189539118bc185f3252231ffd05914c4461d6e0843063b4f8467422084a9708c394c3f1536118fc5898461ca60e729d08c354c2fe52a118b9e85f8a642317cb0bb5837c2782317cb05354b0463e9a0a1d060e83a4a70230ea306b5823ac1d960a2b04ed85fec138e094505a683534181a20e09ef0c2d945bc30d8b0ba985dca4bc317cd049e85df253c3175306c54c7863f620ea30bb582f6c100e0ac71ab0837c41a9a0a8904c68251417c60d629270c2f6c128938e184a28a38617f20d629870c2a4c128920e185498358a7ec31fb107518263415120d6304a28231c46c30ecb04ed4f5862f96080696b0c26341ac53561840382b1c50020b4c94b0c7d341a0e0b47045683c8c143a0ca29330c20042f620ee104f087e4244c30d0b0ba98352a58c31fb10751835ac1dd608c719504c1861d9617fa9030c30042ff625810765825842ec2272095d0c2d8c1ac533a18ba682a8c14a631a112104d6862e9a0aa306198b70463430e5306ee82f745c012ea18fa6821b412da0ca29d50c23e417d12aa19bc08ec8265430df106b18f2861c6217f907444d28610020da11e404e2863fca0de49450c35e414720b589050c20041e0208171d904dc861cd21fe89390c2b2c1c813b218ba682a8c6a420bdd1f108fe043f4535218ba682a8c12fa0b7d06ee8848617261fa29f10c5d3415460bdd1660498863efa0c17049b8293c14be0bff1610cb704678134218fc4835c24843174d05518294c16a608d3072985d4c19a60e8b06a583c2c758133c18bd887e2417120d7096e0c5d3415460c330719834cc1ca61753066983a2c1a16174b1d60cde043f460b931fc082df4598309bd0be64d3062f621f9f06b84e3063f620c490524837c2418317bd05be4fd0610d60a6b076585f2c118e080719a0ca0041a9923418fa687d741aba08ac9aa0c5ec42e9a0aa3112082e243f120c850bbe82df413ba09bd0be682e8c1ae122418ba68379c102e17cd0642826f416f928418bd882a8c1ce21fa29fc0c2e4c1c7a177c9bc0c364c177a0b7c9dc0c37441c812b818bde8224412fa0a9516c0c3a2c1ca609f292c0c7d342ff60807076585f2c15960e0705358386c115a0bb106ae8c20418d13c8184308260259030e5304054d2063ea20ab09240c26041e160cd304694c20618021f4d0554824741c82270184e0829a276030c0905a64ac0616ba0c689980c3b2c2f960acb05358d4061c820d3106d84e40618020bcb05358390412620db09700c3a2c12f936018fd88286c12360ecb0415835ac1cd60df10518836c2480308f905de8206250030ea30fc98214c1ac5) (ReplayFast.packedGroup 6 0xe1304098348c3f16084b05258394c1aa61f530f9987ecc1ce60e0b05e9829cc2fe60c0b0fb9834a42f9a0dc50756836b4127a0d0504b282fd41daa08d50568838d414b20cd90fcc49f562e9a0aa310ea8394c3f160d23059185e0c3ffa0c0314eac7e8c44c217cc90eac5d3415460e0b072588d524dab0e6d04564eb5615460e8b06c58394c2ea60e4b06258f2c249ab0e4b06a58394c2ea60b7305a98b1125eab0e8b06c58394c2ea60a530bb98b11246ab1fa31fc08d7225aab0c0107518264c10a609850422829143f261f8d1a2283a646d2a08bf06af832fc1ace1757078f8243c157e095f06878358c118e0cc7056383b2c1b9617cb050d827ac17960e41061883a241d220921059785e546e12099d06344da5610020c010ba683a8c172a331506a282d142e8a0e0f05ef830fc1ac60a5d066382b1c69d20dcb0be588d14125d3315852e820041802174d075189f9412920b490ba48283c2f1e0a4f06b18331c158e0dcb0be5827ac17960e41061883a2416220e91067b8a1442f7a0e8b1a2885fa24fcb080107518f59414020e0116728c7941c9e0a3f0bff8c3941ac531e59b72890943f1e17df18724db961d460d63076e839fc504a3945051c8809259cb1f7d05ff835fc728a0a391ae24c396180208c7056383b2c2f960eab043582f2c1c820c311b744f59610020c010bd883a8c10aa3ba504f0837842e4e0a6705f38305c11ce0d63066382b1c1b9617cb04f582f2c1c820c31074483a441d4e1f25142885ef44e613ba58400830042e9a0aa307518ea945a4a1f7d047e833f41c9e0a3f0bff8308c1ac63a250fc54ea9618020ea3078b8255c3fae0837049b82b5c1ac60cc705638372c2f9609eb05e58390418620e89058883a4451e209969692c200418020ea3121283b743f1e17df05ff8bec41ac60e8b1d12c2b1c1ca617cb052982f2c13021fc1072049096598a0f051ca24a0963f3e3d290757480963e9a0ea3063e820f4187a082d05168307c165209191e628366a6b8b1f4d0751831f413fa0dfd0616838b4143e26210518836bc17b20b29052d8f3161d963af09662c30041d460d7f073f8237c1d3e0c8f06b18f4a4198e0ac70f978372c2f96234584f582f2c1c823545861883a441d1139458ba68d7a41a460b230bc18300c2f9a0e0b07858394c19a60b7304698b11669422c889a22c30041702178104a08d6141dba0be7041b85e3c17be17ff045f8297410aa27390fb74b616165209189ac2c3a8c6c7209e91e428267414ba0d9d055f8358c118e0ecb050d831a416522ed89e42c9214510a0e9918424921610023b590ba64a216164e32989842c20042e9a0aa31302823f419fa0817071b832fc12fe0c23042a87e2c14960e530fa98294c3ee609811a5083a9416c9260587518d4e41ac608c7066382b1c1d960dcb0be5821ac17360e5b07238216c10b230b916fc8bec414fe081f06c58cc447bd12df98ba68c5e475720da704738359c174e0e3907018215410863de90fc58212c18960e5306a985d4c1ce60e0b05398362c16fa177d070283414197a2d79055887d441ab20dad1ae44b5e63f6217d10584833641c520f1898bcc20042f62174d05288394412a20e71068082e5c15ae17570fcb838e41c06085504218f7a43f16084b06258292c1ca60d530ba987d4c3e660e7307058392c14e60d8b0fb98236412b20b7d1f44836a417da0d289d5ccb2e41e3e0d3f04f78c9a47bd12cb9842a89ce412de0baf1af48f7a261731f4d051882f6413b20c9d056149ce61c720e03059187e2c6bd20e53074f8f1a26a730c17049b82ffc1afe0abf042a8d7a467d20cee9b1cc3a6450721f7d060b824dc149e0a5f061f82ffc157e2f1106d74a0e618021f4d07518358c118e0ac7076585f2c10d60a1b06838bd64133a0a6904e0820a4156208ad051882bb45db3174d052e87e74197e1f3f04878257c14de0d3f04f785f341c720e0304218382c5c220e2297acc20042e9a2d591dacc2d142e8a095f0437821547ed12d598bd88916412e20da707538359c1c720e03042a82c8c3f160c4b072985d4c1c160e4b06c58de0441412459994c8fe643fae0e37168c8265a7f330aa315cc8aa642f4622190bb74ae662e9a0aa3047e833f4199a09af065f8308c10aa1f8b06258394c2ea60c3307058362c6a812a999d0c88062653308010bd885d341a921f49058b85fdc1dee0e39070182c8c3f16084b07298354c18660a7306b88334412b12d198bd88e8641ce20b970bab838e41c060855059187e2c4d220c4a9d0ccf0641e3e0a6f110cc38e445d13c19918885ebc1d3e0e390701821546bd20b22900cc33dc132e0b2f0f97821546bd20c2f19f4c38e41c060b229ef4c28e410860d229af4c7e2c14960e530fa98294c1c161f731a508ac226dd30bd1055849ba6150629609d74c281c14561fda9974c3c24128922e987018f3a664d20b229674c7e5416bd34e984b2891442ee538e98fa6833941c3a09e49074cfaa418013f6986da825943ee60e39070187d4c14960b2291b4c5ed41a7d3d6994008b5a63f6208c704e383b2c1456086b0675823ac1be20c11076882424109a0bb09934c7e2c44d30e531e34c30cc67812c698fd882b2c17960ecb0be5821ac2ff6176b05d88c924169927a98fb482ba457530b6d0f9e4cea617623c111ab04f6a618021f7505d8836c41a9a0dc10b9885cd419c93ea98660827043ed136a9875183b441762086b053583b2c2f9608c705ed8b9c46ac138a98fd883a8c17962b310be582a342ed60ac71ab08a9c41be1332984008318472913d29852e8b0825a53080104d087e84130139298435829ac12d60ecb0be5828ac1c0e08c7040387d1c6f1132299a848b082445317790fd14f0a61a76173b0f9d83b2c2f96082b07038231c100e17471bc44df2610aa095e93e4c30cc1c660e530ba9832cc1a162d8905d44d7261d7a17cc92e4c352c43e139c98ba68294c16a608d3072985d4c19a60cb307458352c1e160ba910f885f341b5a177c9264c294c16a608d3072985d4c19a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe030468898324d470aa30619834cc1ca60cd30fc585d2c16460d230ffe8c28a51470e9306b14c28e1b061fa29051ccb0c538627230bca8b70a4e471fb1044c8326419ee1f7715118f3725a470ea30435829ac1d9617cb07758231c17b60e8904a28263474470c7906b14a88e1ad6176b076585f2c1d56086b050d82f2c1dee258d17e18dd741b612fc38600825d4111e32991a6e899341bee21ad07204b70e4512340d17568b5747db929c38fd88dd0c179617cb0bb58f3726d870e8b0fc585df42ec60b229961c7ec416e2254305c28a004118e0ac7076585f2c10d60bcb15a18dd0e1802176104b08390256870c011e2e82ac44b3a0e4116b487dda4a87228914a14e50e1d16177c94a1cd90c19ee0c991a064f90e158e2e4395388d5826c872d031fc18890c5afa0e99165e4890e12ea088f132e8f17415620a6b0be582f6c66fa09449fc1c3a6473061f75048782e541802176104b08390415960ecb04ed8d97273070c01104185d8412c20e4105658272c17961fcb07658372c2f96082b04ed85fec1b8e0e5b05638316c667920838600826547006230307208e2a47a06265d044748c0e1ac228029e81ca80c3f612d03860087ec42fa2259d1fbe832c41d3227fd04ca8c00c70060e411501c2b2c17960ecb0be58276c6ac2240387048251270071f611401c2154121d3003860089974111e38a90bb0839024ffb0c01075185d841c820acb04e582f2c1d960dcb0be58276c2ff617ab05cd83c6c158e32fd05fc8ae844b7932fd8fd883a8c128a0e09053c821e440f938fd8bbe82c8c1a46081318c84fdf646fa1f750487821541d322d5d122e4cdf610f21f7691becaef46afa2d7d84ca8c1726afb0e990fd883a8c1dee258d12de8251410120e09053c821e41762086b053583b2c2f960bab058d8366c118e0807103ec25a41ac625dd04a68224c5b0a173095dec276c17b60ecb0be582b2c14d63b9c92dec2a8c12f20af906fb8cf7416b20e5304b983a2c3f160d5305be8348c12962550965ec36c410d60c6b053583b2c1b9617cb0fcd8296c118e0bc705ed8201c667b1fb1075183bdc10b2258d191e82a141c120a7912ee825341ac6088f05898d37417b20df6991ec3a8c128a097905fc82be41ac60df707068cf741ca60e8b0fc585df416460a3d05fe85f8a67bb0aa307398392c2eb235dd85c187e8a4bbb1fb107518382414f221dd9178825327dbb1fb1197a83bdc6eba0db1043583b2c1ad63cdd86f883424653134dd85518210c7bd21f8b0729839cc1c9622290bac4dd763f6217d113ba837c41ad60ecb0435893325abb097506268cbd41dee329912c6834244dda259d112e4d97664ba0ef6932ec25e415f2227506fb4c9764b1a28cc912ec96344f593c5d8fa883bdc1c72360c922ecca74733a200d182ecfe74555a2d9c9fcec7ec416e22949134e8ee7618020db105d8896741da20e4096cec3bdc1c7236ac92cec24c47659399d86da88674555a352c90cec7ec416e22949198e89a7614d617cb17fa8d582653b1fb107518bab416e2251d06da8a524663a086b053583b2c2f9608c705ed8d5845002236c998ec30041b620bb10768887341c81251d86008ffb4500208c7056383b2c2f96086b05e589074703a0bb10768839041dee0e391396490761b62381d84ba87dd4111e3e8d04874ffb63f620ea3077b838e44b1a3eed139689bb41b62086b053583b2c2f9608c705ed88db46ac13eed96b68c9b459da26ed946682f6c1c0617cb1306829ac69012ced860087ec41d46294906d88390410d60a6b076883b2c2f9633a9046382f6c46db0e0907068e3825adb0c010751825d471520e41076882ec46752086b1fa0838341d960a8d1cf84c9b618021fb113d68a5241c820ed105d88cea410d60e0907658daa41756173093d6c3004519a09db05ed83b2c2f960acb05d58386c1c8217310fbb886b6165217c90bd44bab6555a2f2c9b56cc7842f960a6b12664aab63f62280104638271c1d960a2b0435823ac1be20d09194c836d451e92f2d9c168d4b46531272d869888cb2765b0df70698828e4465b088f0be8824c466e9352d860087d341b6a31e10be582f2c14d6173b0683836c4176221cd07208370410ea090f04f28e3a46b61382d8fd8834241be20d6b05b585dac1d960dcb0be5821ac13b60d3b0bfd85eac179622cd06da836c47d9a21cd8698883d27d9b0c010720821d42f6a090f044782cc47b5122cd877b838e44b1a28cd1266c2ec43ea2360c9466c2a8c12ea088f07018e6d416460b7d0fc58212c1ca60d5307398392c14e61fa3052c8384c10260bb90bac8251415f20df69326c30041b02378d05ba82f441c060ab1059185f4412621f8b06fb8394c16f20e7305ac4de361b6239010be8834c41bee088f05bc8f7a46c220b5892c6c200c701a2a0d05914c6363f460dbd05be4fa363f62098505c28a004118e0cc705638271c1d960dcb0be5828ac10d60b9b05e5823ac10aa3b0d06f8834247ee93b0d860087ec416e232f51cda82df4197a1f7716b483904441a0ab10fa883bdc6c1b0e031306c2c8c12b22a0d84258354c14e5220d860082c841c420f189a06c33dc2f2a27f49c06c38e4100617b9052c480363eea0b9504874bfd6141a1f95058749fd62f620aa31e7a883041d16098b07298354c18660bb30725829cc1ae222f50fd187ee465ea0ef704018296265eb0e39077b48bd6177a3aa09e7ac7de4192217bd06f48b14416f928f586d8838c441eb17b504474fdd612ea1f7505ba8b5524eeb0e3105188223c66eb0df71ef48210c6c2208d89abac7ec41d460f090bfc836c410d60a6b076585f2c118e0807153ac358c64eb1ff504a6489d67bd20843112487e2a68eb0aa30bd18e1d61bce1fd7183acb2d45f6120758ba682b5418460dc51c8849ed6736a0b7d0bbe8de045d6a1f8b07298382c1c963b209cdac362c75aa175306c18d5c27d6b09ed0be64bad62e9a0aa3069182c8c102609ed0ffe83ab453a92cb5913483a2a696b174d055187ffc16fa177d13ea8268c157a) (ReplayFast.packedGroup 6 0x3bdb0bb18f24a77b70aa306118204c47b71fa30471833525bb70aa3041c8c76c73b7201b04d18d66a63b70aa312f98858c2ec60b2304258354c14e60e5905cb48b6e2e9a177d07458394c1c1620db0be64a36e16462d9b12f94836e58b63f5b871c82e5a5eb70aa31aad87ff43f861fa3055e8207412520891064a4d56e2e9a1fff0611881d413da09830646822525cb70aa3162d8806c1346359b1f9982c8c14060b96962dc5d34154608cd12f98ee6c60b71763047182c8c10960d530bf9833527737177d06c585d4c18960b2316cdc200c172d359b9cf985d324b370e390fd74e66e100217b10ba68ffac13c20de106f385e4c6e3608cd144d85df41b16175306258bc6c522225f2944dc2a8c5e3625f30bb1887ca5e370e3906d34dc6e7c36177d07458362c1ca6175304f98312c1e0a0aa3100d8348c10260c13054a4f86e2e9a3c1b0be68382c1ca60e8b05be83c1470353c1b8ba683ab47e660f0505914e06e62c62c92940dc34f43f45301b871c831ba403734f31f794ffae5f9636130bb74dfae100217b10ba682a8c1c7225f318b18c74442c609a30bb18394c66523ad50591830cc3f660e7305be8212c14960ded05f6827b41aa61f530b99829cc3ee6096505a08260417920c211c068a04c3f320cd1066c82de41ae1356b8400822941d7a3bf305be825941d160b4107298e9cc11e638a09535c882c40d60e4b06a58394c2ea60b7307458342c60d73eb305be481ae2e9a0aa312d582d9416e61f731df98394c3ea60e0b05258a8ac2f9925ab840085d344d5609a506f68efcc52962f090bb249aae1002174d0be68382c1e160e53066982dcc11a6354a9c55caf2c2efa0e8b04c58362c1ca60d530ba9823cc1c160e4b064585dcc1896350b1295c5d3415462c2b04b282714178a0dc506f285f3474e62a2b855e827b43f461ffd06114b0ae1002174d07328288413020d4116858ff2e18061fac97e5ce32c1b8a3acb12e585d9257970a5305a98394c2ea60e8b12e485df24b9734a105a98234c52962cb50ba98334c6d970d4b07858ef4a75970b730bb98efcc1ca6175307058392c1b163bd29c65c5d345b16394b0be68382c1e160e53066982dcc11a63d4b11a5cd28416c93d4b84008d2846a97176505e28dbc2729708a510a54a52e14a6280b05a94852e6c960b65075e8efca6c973c4b165a88cca74970d3d04e2825944ee63bf29e25c200443e20a7d04a58352c16963bf306a985d4c3ea6096506f982d4c19e609c505e28379468e52d8b8ba689a2c43e20e4b06a58394c2ea60e8b06858d72412f9268b8ba685df41d160d8b072985d4c14a608f3070585dcc2f9a2b0b045282594138a0bc506f283af474e52b0b840088ec46c6209a517844b42e114a17cc9a85c20042e9a17930bbe88ec46c620e8b07298294c1c1608a50be68c82e2f8a36f09105c5d341c7a09ad075685d945ae63bf29405c394c2ea60e8b06a58d7ca5fe70d0b1bf9c5d4c1a963c929df9c2dcc2ee60e530ba98392c1b1635f390f882df24be72f511fa94e7ce2f9a2c931e318382a43e73f3305914fbce2e9a0aa30fd18c58c1ca60e0b1ff185f34164625111fc04d3ce2e9a0e4b06a58394c2ea60e8b0fc58342c4ca2177c93b9c5d3415460ded055e825944c121fa296b9c2a8c16e61f73072987d4c1c960a4b0fd18204c18453673875e836f463653a73840082df41d160e530529827cc68e7098104108325270e70c010fa682ec410d60c6b053583b2c1b9617cb05658381c1c560b5b05ed83904115a09451b8885f0263672d330fd1486ce1c720ab69f59c5d342eca208905b249ace2f9a0abd0fd14aace2e9a0aa319348b2d41646177d05be85d8c1d5a2c929859c34e414720eb69f99c7e2c18960e530ba98382c1c960d8b13e948cce1d7a0b7c9e99c34a419b12d338ba68392c1a960e530ba983a2c1a1625e09f19c7ec43e9a0c7d04c68322465c609691b31488ce1632091904908264268671f4d04568e0ce145227109419c5f34157a0b7c9019c30041d560a1b138082f424fa70b7d1de9c5d3415460dbd11aa48f4e1a620b8c9ee9c300417960a6b06d882ec418623b8098e9c834c3f4521d391a0829a27da70c01066082f442fea09109d69c7ec419360a9b07658372c1ad60c6b06ed837c465d20db09869cec04176120d3869e85df27ea72c9305be4bd4e2f263ad50bbe49d4e139e0b4f066785f3c105e0d95070185e4c4ca60b229ca9c25a41b360d871b314854e1b9609ca9f29c2a0c1e452e538be58386c421126538ba687e2c18960e530ba98382c1b1634538bbe82df4127a35c89429c20042f72080305918388c1cba1f9d042187e64701a2393872c85d0417912d938ba68c64c16460d2305018e4426327174d0fce836742f992e9387018388a6d270a1b108449a4e1b960bc69d49c5fec16992a9386c182e0c17dd2293853c8ab8a79270dbd0fd14b24e2e9a0aa31d8987e8c1c960d4b072985d4c3f160d0b1f5a8348a7627174d055182af4102617cd1d098348a6a270df505714944e3f9208ac9c89c20042f620a5104a8839627c270b231506839626c270e3915094984e78e20aa29d09cb8441c152a138ba682a8c1bba0bdd0f9f85e4c14ba0e0312e84a04e10060d589809c5e643eb1201387468fe227fc7174d05518382c1c962ee29df1c379c3fae3fd117d848f8e60c20d6a9ef1c3a8c118e1fc714514978e71520e8d15984a78e1896175306c583a645f612ee3974885f326dc708010ba687d247d452ae3870685f8a65c70ea305ed82b1c744609449a71c216c12b62a629c71c358c2ff209449871c7ec413b61fdb0765828ac1ad60a0714d84ad8e15460c3306998394c19a60e8b0fc585d2c6aa20b7c98b1cdb0c1545216385518338c3ec638309b31c2c641c320f1d0fde4a98e10b20dd89931c392c3f45226387258f18e78620b7c9631c2874115934638fa6835ac16d6176b07658372c2f960a1b05cd8396c10b60d070bd4821643f920b6906ec822b41a3a091894d1c7d341c360d071ed84fa8e1dee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97506bf8aa3c19dd212f901785e0c1afe0b3106d8881c417b12a2f8fa683a8c3ffe3f4f06fe8298c182e0dff18678bf3c405f2707071c833ba5f9f17b10fd885d3413da1fed05be83a2c1ca60c3305d98a8dc2f060a1f06bf82cc41b62086b0765835ac14b60bd904bc83be415f20df106d782fc410320c9106b84c33e3eea3b17055f4fd3e771e1fff1cb38e13c1dce174d0fff8a7dc13da17ed0bc182df477e60c7f07458262c1b160d7507298354c2ea6173f04798382c19160c4b1a27c2d946ad6252a9c27c7dd412ea3b17069f8aa3c14dd2f8f8fff82dfc12ea268e9dc7c7ec41d461fff1947833d415ea0b7f04a68201c2f960a6b06d88a8dc2fde0b311347c21fc1ade2a8f871c8ec1a651f0c010fa688c3c19920ac914478a8dc17ed288f958782cc44e1e0c8e9f87c358c118e0ecb1b4949c3e760e0e3904fb4ac3e1b6220710bec48c3e2e9a1f4d055187ffc5dee3967151b87fbc7bee0db10435839ac1d96082b05658381c123639f714fb82bb413da0983045682df43f460e8b04c58394c1aa61fb3053987e645b2d23f7843e8f78a7bef1fff0598831fc2f0629f69cfbcfbdc53ef1fff18fbc9c1c43ef0e3905b74fbde5bce174c977bc5d34154632370be68382c12160b0b07298354c3ea60c73074585e2c10e60b7d04098addc762e27071dbbc38e414dd2b77855183a8c5b6e0db10435829ac1d9617cb06b587e6c14b60efb046387f1c100e2a370721828d43f46270705b1838e41ac60baf0fd88dedc13f20df104c68ce9a6f6f1fb1075182dc4476e385706b148ede1d46086311044b6de5e6e2a37055187e643f46270705b1838e4616e2cb706b585dac1d9617cb050d8341c4a6d2cb7860087ec4175e0a3104988a99a616f0bcb0be58ef5c175d2f3785d8821ac1cd60ecb041582b2c1c0e091b151b87e644a6f1f4d055187e8c4e0e2d97071c822b416ba0c69065482eba546f0a3919634c8de2e9a0aed04f682df41d16098b07298354c3f660a730fc18df5a5faf082907204df5e3f323b1712eb4ef5e1d46176b05ed82b1c44ae0d6296ebc300451ae1fb092ebc7d341546178304c187e8c16c63697142b8ab5c40ae0db0956bc30043f6223571fab82fbc12620a3107208a35e13820ed119088a68a7eaf0c011b33834c42ed60e410be58cd5e138229a291abc7ec41d460acb05e583b2c2f9609db0bfd85dac158e0d63112b82fbc151a0e3119248253244af1fb10518827e41be2080904a24e15e13f23b30942bc7d34176220578435839ac1d96082b05658381c12362d97045648e5e151a0ba504da4b65e180208dd0534831a41d9208291c068390411520bae9b4bc30041d4609ef069f82cc41b62086b07658296c14760d7b04638358c151a09f904da87f64114208649d8bc299473352b179a0b8f45c75ce0db09e8bc30043f620b210618837c4181208091d0b85f2c1c360d0711a0831a2742f0ea305ed8201c158e0945107082532682f0c010fa68af1c11460f2306368357446822b670703839041d961f871cf348f9e17623de79b33836c25bcf09ed0bf68efcc49cd39e786e882a0a53cf0c010fd8837c42e620ed10bd58854c1c813ae78435825ac1d960a2b070387d1c69cf234104514939e3ffe0ee711a585cfa61cf1f4d0435825ac1d960a2b070387d1c7ef52b678fa682b2c18560ecb05158251c160e3f7a9cb3c5d3411a6294b0669827b44b112e6785188ef1a6ccf0c010fd8834c46f8d2a679de38390264cf0c010fd883a8c624e0c5517538390418620d3106f8830241012094d04a28ee9e15260b8c95d3cc384129933a7855183a8c197a081307498ae843f4539a784b58a29c1456095d0fa38228a5d4f1fb1075182ec41b620dd10768837c41e12088904a282534714f0be305864a29e3e9a086b04b583b2c14560e070fa3822b42eba08a29993c5d341c960d4b072985d4c1d160d0b1f5a82df2624f1fb11c948c81a7c4f174d1d0485f326c4f0b47147d8257411452a27860087ec4118e0ac704e383b2c2f960a2b043582f2c11d60bb106d88df1e1c820e311de3c3b441be12bc786008251c2e8e1f470765820ac14560acb07038246c12d60e4110e982704176126c78fd8835ac63622c609963c7e0c4e0d22c78fd882b2c17960ecb0be5821ac2ed60bb106d8827441c620df09ba3c20042f621fff0528825441aa20a7104eb82f5c106e09370680831c46b76175718238961c1072174d1c2389c1c13da0b7d06c585d4c189628da9c23cb76c50620d229823c39d43eea0ad7048b834e44e0e25f31d838e6d41a46177d04258e84474f5258799838a004118e0ecb04358d21c1b623f5b13838ca1c550f3f3306914ca1e3f0617830fcb82cc415ad34878ba68245c1a723f33069189c1c13da09831c7d82df24e0f39db05514ec1e2f060d83100d4cc1e2e9a3b7b05be83a2c1b160e530ba9827cc14160e0b07258312c2f9a2c0707828348a540f0d3107204c81e1762356106048c782580f174d055185fb449f609830fd182d8c2f061fff056b832341d2a0b1104488265c63f617cb0535836c416621f830fcb4c7ee3f620ea30bb5837ac17b6080705638358c17f20a8d1e50825144bba0df0927dc2124122d38fb869c8eb5251f71f4d068382d1c7ef708ad17bdc228c18da0f2293bdc3b2c1c0d3b7b9f3d85df46af6174d1ae48bfcc1545357b8ba683af42f9a0e0b072982fcc74f53e7b8ba683a2c1ca60e0b1ae44e9ee154608e30bb18335244f71f4d070d8341c168e2bbb11a0822b43e8608a2903dc2b64180a08d897ddc26d41b6227bb86bd8eeee1d96086a95ddc7d3443a623410fb68328a5b773d6104a64d6ee154622db191d886ec60b625f290ddc28e412723f3305518d4ec2ec6233b0fd182af416fa0e8b04c58394c1aa61f330479827cc14160e0b054585fcc114a3a4b06f28bd6a46770e4b1e9dc394c1d1623329a9dc5d3415460c2304f68260c16fa0e8b04c58394c1aa60e4b0bf988f6a6477174d0be68382c1a160e530ba982fcc1d161f8b06a582df41546) (ReplayFast.packedGroup 6 0xbc70be383b2c1b9617cb06b58291c18d639012eb0c36c46cce0dc2a6b0c3004128e1f470765828ac15960a4704b5839041b620d3104988370a82c30c010fa687ffc51f630e715b383c8c2f960db1072085d1c2f8e0d310790820ac792217e3063f87cec147a086d057285df45eaa173ea230d1e84a0c1786184ae8228c1d3a094707658221aa0c31f4d07518358cd74208c7056387f341d9617cb0fc389ba28f431fff05fc8b084195d6ba1860083a8c1ac608c7066382b1c1d960dcb0be5821ac1c8e0bcb1c808a3ec1b622a0706e15a686176249a18435839ac12d60ecb0415828ac1c0e6ea1848d87d1ced431f4d11a08aeec11460c69064e822b2d5431fff212082ec410d60c6b0535839ac1d960dcb0be5820ac16360e07046382bac15360e8705ed8246c128a79210582838e416de400104ca828e41c7273210bd7823bc65ea176f04379f482e6430ea307068358c13f20baebe90c2424172e3b173e40830043e9a0ac11ed8829baf24308010ba687ffccc420d4905a485d243e920b27058b85fdc131e0b8f06278828acc431fff36109a884b4820b6eb510c7ffcb8414a218fa683a8c18fa0ae90fb48378c57515c21afa082dbad843400104ca83a6490420c67072b8387c1bbe083f3d60520862e9a0aa337e0823f417460817071b8f3a2df8377c13ae053f0660d6177cbbe0c5e7ca782090935e08327c1c221f4eb5e0c994c97830b23070185ebaa7830ea30706828341ac60bf906b497b043e9d75c19c3a85d341d4651c107068358c3fc6201b04669ca02a3833a1705b19070685025800bf60c7d5416a95ec18fd887d3418fa0e0d05049330457521f68bd60c3a8cf9820e0d06b187f8c5ea60a3d26608333af9833a1705b18ad8c67814cc18fd883a8c1c1a0a0906b182ba417f20d68b460dd90443e548c18ba682a8c1c160e4b06658b3442f995f418fff82bfc13fe0bd706cf83b7c1d32174d075187ffccc821f8b06258394c2ea60e0b06c585df416fa61410466824f440360dbf05e787f8c1c220d63068682422c2830ea30fff960047c420b631470832baec830803050196002cc830b2306918280c727d5a418fff8265480020ee705eb8367c45d142418fd887ffc3ea20ed10604961041dce0bd706cf8886416dd5841840085d34dd024181071c94604cf02668105a2823149f030e033bc0c2c8c7c220ad4b3c0c5d3415461fff047e82bf41dfa0da305918212c18960d530ba9829cc2fe60c0b06c58396415aa0cd5048282fd4102a0c150bbe546061c0629e305915060611de176f043799a02dd0308010ba6835243e923c5cb340c5e54f50146819ccd829baf5037c812e8098a041d3272819ba38e4fc550d6281874c90a06180621f2be40c5d34160a0a39071c85ebc172e0da705d78ec5c72020a6f0be582f6c1bf608071ab08e85c128a0c5505b188edc15f20e6f2880828d4185e393f044882334127a393117e8839a454a15d018bd882a8c157209b90bd78380c7c254501855583a6c17b608510fb483064128951018bd882a8c94020b7d07458394c18660e4b0665835c46b7e1fa2bd00c2df45a7e25310745528066ce60aa2b900c7ec41012087905d8825a410d60ecb058d530065bae0bd0ba00c23747361540187518201c158e2d6104a6560064be62706b400c5cc41b6148018600824c416420d190ffc500061d46086b05358fd041d9617cb05498231c5c8523ff8fd882f6c3fb617cb0515829ac140e30d298ffc7ec410120e0919d44bbfe3f6230ff0be58e85c1812080d05d8831ac12d60dcb05158211c3e8e3e52987fc29ac188e0b4705d88e37c1e45277f8fd88e5fc2f960a6b06d883c24111209451d748253272ff1fb105ed8201c128a0a8904a64b9fe3f623f6117df85f2c14d63dd306d883c24128a0ddb0fed8372c14561f7b050382c3412992fbf875182f6c158e38e29ddfc7ec451f630e70be582ec418123a169adfc33e4617d25bf84638ef7c198d29bf8fd88251c168e1f47076585f2c14560acb06b583bec100e096b05d8836c4181238bf9b338e022517f2cb505be4c2fe111a0912905fc240c6a253f3f860082ec41b62366714f388cfc1c420d18919fc300416421730969fc2df412262ef107454e4fe3e9a0ea30fff83a0c2e72332711cf824b4165a0e6305f383bfc51be2a37060f4d0fe3f620db1043583b2c1ad6087b06bd837c416aa0e8d055a4ef7e1d960dcb0bfd827ec70113ddf860087ec413b60ddb05ed83b2c1b9617cb0565835ac108e0a6b05a382ec41b620f231cf38390418620df11c6fc2744150528df9dcf8c17c5ebe0a85102f4bd7e3f62174d1bcf827b43fda178305be839fc1d160b310729836c418660bb30435829ac1d9617cb06b582f6c128a0979077c82be41be20eaf05f8820641e2234c0982fc261440bf379f0bc1887bc1cfd379f9383838e43edd3b9f84ba839fc551e1f6e91cfca8bc130a0b851d978a67a4b3f0bb115f7836c2533f1fb107518e59c613e0af5077a8be3c546e17ef1c4f85e0c10fe0b3106d889eec1569389f9383838e41add309f860087d343ffe251f066482b241b1e280106638a8dc1b960bf7072d837624a3f32ef1ef78314c3f26280104638331c158e09c707658372c2f960a2b04358396c1c8e0bcb042d823ac17620db11b338afbc546e33ef0bc182fba57df2aef0fd84cfbe4e0e0e391c574f7be3ffe2a370ff78c7dc3ffe1783063f887be16620db1043583b2c3f360a5b1d984abbe5cce39009977c5d3417862a3717d7827b42fda178305be8efcc1d16098b06c58394c1aa6175304798382c19160c4b1c3787e4c50021f7504ba8331c158e0d3f047382fbc1b9617cb05b28e2ac1cb60e4705e58216c6fd628ae9c37c7ffc1dce0c7f06ba8d13c2e7d2faf8ba682a8c3ffe17cd13838382c12160e3907298354c1d16178b05be8204c1c860a3505b787e4c50020cc705638372c2f960e5b072382f2c10b638af85d78a2be1802085905a78d38c617208a91eb483902765f1f4d075187ffc1bfa0dff151b8287c425e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fc98bbe8ff2c5c62098aabe4c2a8c170633270fd15ef26129a3561078685cd4132a62c9062a91b228793174d0551823f419fa0a22a6e4c5ec415460ab904dc85ebc1c060e58ace4c20042e9a0aa30ba287d141c3e0ddf041f8f24c11296ec98fa68f24415ca0c6d043688a4a8d936ac91e4896b2611ba0ae4b564c7d34115a172505ae82b92c59355492264993249992087504af53326a9920e993c645532610ea090eb264c21d4197d44c9843a83c7af1931f4d21a4822b419062293051e85df41d16098b07298354cc2920c8b23a48a84470654749863e9ecc4117a45010764821d47f961fc5049f50d26195a3c912b2499524f6620a1904285552610ea1f3eb2a4c7d34c2920e53074585df4147a22930fb685ea2c293174d05518382c1c9617cd0fd182af491815649859e8c422cc931f4d0751912241e2608ad065690922e4930c0104ed8cc0417b54249860083a8cbb120db10435829ac1d9617cb0565821ec1af60bdb040383904128a0bf9054982ad4136a0b5505d299e24101a094cb3c4c7ffc15fe09ff077382f5c131e0d9f076f832bc2e7e0c9911885762618021fb10ba687ffc1a620b31072082b2c458e0ecb3584821ac13b617fb0b9a82ec4128a0c0905fc82534195e0aff04ff8263c1b3e0edf05b787fbc19320e39070185ef42f2a3f3305be8288c1d161f8316885122618021fb10fff8230caa126b090fd2836941c820acb0765821ac2ff60bb106d8830242e6a094d2d84c21d42e7d6b09860083a8cfbe20ecb04358276c1b620945069882a4cffe20e40aa84c30041d4609d1116382ec41c82086b0535834c43f4a0ecb0be5835ec17b630e104da5d82618021f4d075187ffcec620ee705eb8263c1b3e65312b989dbc493e25bf123f88218c1a8608a30791831b4115a3ddf070e8251415267ff10720834c45f757ff184e587f2c458e0dcb041582dec14f633f0a3f8d93448be234e6adf8c3004128e1f470765828ac1596096b1a805f7c618020acb043d835ec1c820b55069883ad28be31f4d0ba19358482e208aca4f8c381c1a0e0b07076585f2c1456086b0bb5830ac47cd76f18fff831fcd0e264d12db882bb4f9e21747041582ed42e7e095d34a85f3c63ffe0b6f05da85cfc12ba08a3074187d0c3fde0c393878924c41cd570f186d885f44e1a21fc104d49a54410560edb0bed8251412f21ff904f493042b6e30c010fa687ffcbce2417104568381c120e0b0707658372c1456086b0723830ac1b620e4104988370c176a08a3066e85cfa82e30d03342883c8abce30c010fa687ffc128e0d470ba3935841d960dcb04158c39c56ce0e0705e387cec1b620e4104568f2441e420d030bf182ed410da0ae50b9f5a1c618021f4d075187ffc10c659b104a382d1c2e8e1f47076585f2c10560a2b05658381c17b6091b04b583904128a0db1059083c841e260c9305da85cfcf0c208ad0bae831a2b3637f31060087d341d461fff245882ec41b6209d105da85cfcb962175d04518328c1e260b430bb682514e1a20bdb079085f2c2e760ae4ae58c7d341d4608ad070383b2c13b61f8704a282a0c1e260f22a458c3a8c14d630e70be583c4c49c17f318fff8250c1146095d05da85cfaae631fb106049a6828e6324c90ba65ecc618020c7d04aa82eec3f760ecb041582b2c1df60c07072088f4c12997531b5509d8c4d3216531876882ec412d60a2b0fa39c4c29263082b34a85c4c61da20bb10435839ac1d96082b07038246ced4176318600967441b020ed105d8821ac18d60a6b04b583b2c1b9617cb051587cac1df60e07046382bac178e0aab05ed85eec100e1f4704a290004e7a21fb107518218cb722094305fc8e85c734e0a09050692f4417220850a5e8c31f412a973d18fa683a8c1ac60e0d0484895c4eba265d104565d7461a062ea10bf159746476e17431cd388fc2b3a30ea336289074410c65b9104a18bbfa83a341512068993441c1a66d0a768c3904129a3061056559b46c5a20d31103083574d2a2094d041582fec171962d1860083904f9a30acb061583b2c14560a1b04a392a42c9a30ea328308358c13a208c71ddd82ec2e1a30c0107208c0c42e6140d1860083a8c1b62086b0535825ac1d9617cb051582b2c10f60d7b077d8231c100e1f4707208358c1c1a094d05c685d0cf2a20f23058182d52f2a317430fd283ad2d2a30c010fe58246c1c820aa90634505463e9a08ad35d08381c120e0d070583838341d960dcb0be5828ac10d617fb04fd85dac18560bb11c5f836c2d8a31f4d0fe696e44d7420d0307069a144537e0f22b428d35845d4217e314048371c178e17c707658372c2f960d6b0523831ac4b3e5d6105d856e463f620ea304318eefc1e260b1304a282f6c3fb617cb0515829ac140e0bb1060482532f3230e1b06839d382d3231fff057f827fc1dce0bd704c78367c1dbe0e9935489da46128a569184ed82f6c1d9617cb070393382d5230979394852a46160e76a0b948c30043f621fff34d083b44181209d105b79d0441c0e0907068382c1c1d960dcb0be5828ac10d61f8704a38336c1c8e176b0615836c41c8217d11b3387f0412620c7f0ff7830e42f2a1f4d0751914443f9a751107898bdeaea23506106e18340c82c145118751978441d060f1306e1941843ff20aed05b1827a4d5c15e11855183a8c3ffe0f23045182a0c10c60b630ffc827a413520cdd0b9f8a2fc49aa1fa3062182af498232a092e705d0461d46179522308218c16c640e1057690f8446820c0104518251c2e8e1f470765820ac14560acb05d5835ac1236096b0720836c412623667119f831a287c30c010fff83a0c3e8617430ff7830e4c3c20e4105658272c1d960dcb043585eacd00161e18fe0933842f960adb0ffc827a4d5c20db10735825ac10560a2b37505ab862fa20aa32a70973842ea60d8b06a58c632b9c308b306b98f4ca99c30e1b3a70c2d1ced4154e185519a3845a520b531bf98a52ad1c308011ce482604139227c919e0503863e9a08ad0681905849ac22ea10bf18a0241b8e) (ReplayFast.packedGroup 6 0x45858fd887d341d460c7d2f8283154910a5b0504a28276c1bb60bdb0fed83b2c1b9617cb051582eac1ad60b1b06cd83bec15360e8705358281c4b3e0bb106d8825342e621ff105c68224c10c6220d2c7c522161d4608c712df83b2c13b617fb15d357c1647fe0b4d04a285fec12f20ecb04639ac12f60b09452d82c25e4d60b0c010fd8923e417620db107688302413a21ff136bc975e4adf270d10fe083c84920a69058bda8239a920b0ea329fc82fe41ac60b630bda85d343e9a0bef04b78380c147264290466832b49ff20ebf062a8a5246ac2381105a685f2c2ff61ffb0fd585cec1a0e0c4707658372c1dca08ad064182c6c1b360bc7060e8a84412d23f3ea7fcc20043f8a093d239885df41302098b06e48354c19163fcaa9fcc5ed417de1f2f04b78380c147234b138fc9cbe41d7e0b630412990a4127a0dc913095c7e63e9a0c551ab085f2c2e760d0707728339414da39b0ab7cc3a8c720209f90be58358c1bf6080711db5cbe63e9a0ea3063e8358c1526094d0bfd87fec1d960dcb058d82a6c1d0e58f986b489ea49af148f98fd883a8c10d60c6b0535900041d960dcb0be58315416360efb054d83a1c100e23b706b18e85c17f20a0906b4928849af15d798bda829fadaf317b5056b535e62f6a0dcebabcc7ffc2f6a0c7eb2bcc7ffc93e265e93b2c834c416624039305c8251412f26fb9057f827fc1dce0bd704c78367c1dbe1fef051c9c9e4d0725b08b93cc7d343ffe0ed105d8831ac1cd60dcb0415838ac3e760e99275c826541b2a085506df85cfc1c4a0a111c74827944daa17c0b7dcc3a8cc3720ed105d8831ac14d60dcb0be582bac12f6080734dc936e41c1a080d06b183c4c8fb14db9860082424129a0ec10f9a834d42faa47d8b4dcc3a8ca1b26e5907898358ac3730ea3332497ea41ac60e0d28b453ae61d460ed105d8821ac18d60e6b07658372c105608db0575825ec178e091b0f9d912e43ff20f13286c87d549e7144b9875187ffc17f20d632d8493ce4fbd24518b05cc2f6ce49217cb0768829ac17614f39875187ffc12f26839076882ec410d60c6b07658372c11b6087b06bd82bac15360b55351c832bc17f20d6305b19c4e41b7e0d0d050882422e2731fff05e783a8c3ffe0c1104848378c1dd20b6f07648380cc8521fc5049e9bf22d4731f4d0751827a43ff21fe3078982a4c116a0da50456832b47e6658d91f1387ff43f060a22b41cc3a8ccc927d6906b1927a4bf51403985dd85eec1d9617cb0565835ac14d6366705d851f665ada0c553b6c83a8c18fa0d632fd4838341da20bb10635829ac1cd60dcb0be5820ac15d60e87042382f1c100e1f3b048482534182217353764822f4190617e2bb6cc3a8c10c60bf9332483b441762086b0535839ac1d9617cb041587fac10f60d7b1d0b8246c77e20da50fb283aa418d158d9855187e8c74622262b86cce2c4125d50d98fd883a8caab2086305fc999241da20bb10435831ac14d60ecb06e585f2c16360a9b0743835a4cf123a17050482834944208750767555661d461fff06b197ea41da20bb10635829ac1b9617cb057585eecb6126e59a00083834681176598751831f41b62086b0635829ac1cd60ecb06e585f2c10561f2b058d8366c3f3608db043d835ec1df60a470575825ec178e0bdb0bdd8201c12361f3b04a2825e4c632400104ca9aa6487320d632fd4838341da20909050887f84ab320954a1ccc3a8c10c60a931d0b82ad4101a0b54aaccc30043e9a0ea306b197ea41c1a0d8107688264412120ec1060882b0412d25a99376482b94115a091d060e942a2b5331f6505345aa6618021f4d0751831f41d060f1306b182d8c1c1a094d078682cd481320ed10484828443fc20ec104aa82b94dd922c62a04cd15a43e9a44c92aa499324c0d21f4d0fe683b0c15f25319064c92c662f7a7a01055154c6610ea0b2eb18cc7ffc15fe09ff077382f5c131e0d9f076f9f864b6114519860087d341d460d632fd48243412125f2905608aec2fc335419270c99924bf514e19875183b44f43209b5054983632f4331f4d075183694115a421905499fb041569421987518358c1b1a0ab505aa82434be515419875187ffc1d060f1306b182d8c93d20ed13ef482d5497d209090686836fcd7d20da5076183654a2020af9064c832bad7d30d8d065a52fa618020ac1138885ea41db20ec2bef4c7d34121a5f290692822b41b4a6c68b2f4c231c544e0ecb06989a7a610d60db0a4f4c30043e9a0c7d27b4836c410d60c6b0535839ac1d960dcb0be5820ac1596092b046d821ec1af60efb04bd85eec3e760e4105d283634196a0b5504e882434be5208ad066182874193a1ff9057283b9419420a910612835529ed30c01069882cc41c820acb04e583b2c1b960a1b066d8391c3ff2542907615f5a618020dc705e383b2c1b960acb06358d4028ad30e0d2634945a41b620c6b13499f9a2a2d30c01069887cd49da17e69860087d3410d60c6b0735900041d960dcb04158315415960c3b0f9d83904174a6ec9045685c94d8d30a1d0572531a63e9a09d105d8831ac1cd60dcb0415825ec178e091b2f94981a6115a0a1d064e831a2bf530c01075196ca41b62086b0635829ac1cd60ecb06e585f2c10560acb058d8366c3f3608db065d8361c118e0aeb0bf5836ec12f60bc7055585eec12360e4106b187ffcce525b09060087d3418fa0e0d2000972a4121209d13ef887e941a4208ad04288f244ac920954ae54c30043f620c7d0ff893ca412d27f293ef887e941a4208a10fde942a61a321ff9042c8ac3afe5334332f94cf2441e060c34a794c31f41c22081104aa59ca6174a1f553ef85eca6124a08acad94c30043f621f4d075187ffc1a620b3107208a89c159609cb05e588b1c1ac60ecb06e585f2c16c60cab043582fac1436083b069d826ec2ff60a870fc38371c19b60abb05d887fe418121ff13de4821d42e7e542904568237414d20b6d0fb685f8aa8531f291580590a6154657c9051187e2c18960e530ba98392cc2920d8b0fd18284c16f9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf90b9883884900254290fde515d61d460a85307295b144de2094cb8bac3a64d5ca48952a6a82a14a8ea5bd4b73ac3a8cb4ea3dd3363a85f2c17c6175b073c569d63f620df106b582dac1d960dcb06ad85fec13f669d4b63ac7ec411122dbb1ee9551d63f620c79359a837449b6a607506f88f74c2f965400b03ac30043e9a0d6b0bb587dac1d9617cb0415834ec1cf61f8705e5831ec1a0e0e410baa83c84e14a0ae505ea831b411054db5860087ec41d46178d06ea9f2d41be20d6b05b585dac11d60ecb06e585f2c14560d3b05c38391c104e0bcb1c808271c1c820d63079095cd415ca0e9316088270af96b0c010fa6828c418623dd3072085f2c159609cb0bc38309c65c60ecb06e5834ec1c8e573507498270c113a2c11057255cd63e9a0c7d043e8b044163a0ae4b59ac30043f621f4d063e918d4c1ca177b0fbd823ec19f60ecb06e585f2c10560d6b058d828ec16760dab0b958266c130e0df106b482f447da60c3104e083704ffa94635860087ec43e9a0c7d3bea822241862540104a685f2c2ff61ffb05e5824ec2e760ecb06e58390416360a9b07438330413820dc106b49ff5619d21f3d0fe6821b4bac977d58fd8837c41ad60ecb075593002b7ab1fb10751987541be20d6b05b583b2c1b960d5b0bbd85fec13f669d5307282534171a0863073c5a7561d460e79043187fd4701161d58fd882224186246d51ee985f2c2eb60807193a839e28dab0c01216a825342ff60807076585f2c15966f54a16ac3a8c17c660e5073c82bec14561f5aaa6ac30043f623ad327aa8251413b60bdb076585f2c15960d6b06f8830c4deab3357072053d563f620ea304bc83c241be20d6b05b587dac11d60ecb06e5820ac14560d2b075585fec150e09fb044d8271c1ad2685504a6827d4b24a17cf0fa7930043fea0d6310d887f8c194e179328e29a954b4aa786504e7569562f720b4eb52ad0194f0ca0d3d0bbe83a2c13160e5306a987ecc1ce608cb05718208c100617c3180982ebad0ab3ba70751521563f620ea30435831ac14d60e6b07658372c2f96082b056587cac1ad60eeb058d8366c3f360a5b051d821ec1af60e0706c38291c118e1fc7059582a6c16b6097b0fbd83c1c1d0e084705ed8201c12361f3b06f883424962a1755074c98a545cfe094513bf837e41bc60d693a9299252c52b0bb905429e254c1ca094d2a008f8cc18f2649586539c254afc97895a5729ab94c12a489585939c2562fee17932e22582562f6257e504b88379c2ece17933fd28329ce0ca32e32a0087f8c13ea6d64a58ac30043e9a0ea3071883a34129a48153d7287fd46aea0d631363928546a8a0e4106e8834949c2a08ad1c398dc441a2256150636829a29c2b2c1106d282b92ac2b1f4d04568e1cc18521769046e833b2942b0c010fa6835a41b220d8111cb82e94122208c3065a822b413aa0ae50736821b419d20e78a40ac3a8c16aa343f307282c34196a0945043183694efcb0ef9076155f962eaa0e990faa94f941bf23e3304a29cf96c1ca094ca9f2c3a8c1ad26ae534f28b9fc128a277f077c8378cea4a17cf3672828e42e9d69e58ba682a8c150a60e504a683c34131a0859185c96714d9ca0e39051c82eba8dcb0e390bd75eb965cfe1ff513bf5ab962f2670d8a572c3a8c1bf23e331aa282514129a0be332725b396de4a0bb905429e294b1c964e58600839041ba24b64ac72c5e4c81ca60e52a00831e4924960e59c5383a8a81cb0c0107519fe94e0ca0d632a0087f8c131a09f53f328d5141c824b658692820d411061f4d0fe6831b4bacb0c6505725b5963e9a7865069e85df41d16098b07298354c11960ae305fe8ff8c106a0aed3d945f9962f620aa320329e9943f46174b0669834cc68417a658bd8834f42efa0e8b04c58394c1aa60c3305798232c1ae20ae305fe85fc4106a0ec5070a5e19615461fa307258f4ec5a65706587518278c17c61fd4a032cdc242e5d7fa5860087d341d460dd1042c8390418625aa5073c8218c16c609e305f18c2e4129a0bd507868f8cc124a08ad05769e694ed4a7ea5075f5e696154661a5169987e8c2ef208f90517586961bde0d790b975fa96ed4a0def0b978210c963176a585518b4cc3f462a9325008b4fab54b0c01063e831e465c62d232a00826341d220d2104908375415ca09d916088270c47ed78a5874f8327c2f2626532f925c2963e9a0d25047282494fe4b6951045657c962f6a4bc0b792c3a8c5cfe094513bf82d8c1df20df906f1835a4ea4a6d25074f8327c15de17930bda9e492da4b4d790bc990702ea4b0c012510823a415820910bc92c994c7bd15925a510883a412214925a6bc89d4ae24b1fb105b882fc42f264e24bf12c7d3410da0b6d0534538963f620ea3302282a1410120e09043c829e4e4020bb10435829ac1d9617cb0f958366c118e080706b19bb141d32179504179af143ffe17f7070f8367c2f3e17af18ff8977418aa0e39074f8327c4ca60e030bda82c8ad78b174d055183a8cbd8a31ff12ee825341caa0f0d044995b14e1b20ca72e229c714b38b0ddd0bee8ae04155d71c5a6bc94716152e0b4f071c9fb167e666640af62c7ffc179d6ec58fff99b144bba0bceab62c88cc180166c58fff82f3c2f620ea318ff82534132a089327c291d1419320a05058287d3c105e0dcf05a785f3c194e0a9706a789a8c1c0609190594835c416460e290ba7820c43f1608431308833628e8b08010bd88333cfa8a0b010780825c4102e399b06b35f516b08a1f4f30a282954105e1f7728a28ffac3e7e093f05378994ce28b0e393320545163fae4a44b0a2c30044466174d3b2282f341c6e2b98bb22d711468ea4a451ff582cbc14de0e3913da52916100217b1052883544848b0b97071c8b96ab88b08010ba683524169217490fa482c5c171e340cac22c223c1a7e0e9f04bf82b5c762d6045ba989d824caf2757933c293e16af0a0875069f55e163f6a2368b3c2c5ed4111e1f5f074f825fc1d3217950fd89161418120bb10435829ac1d9617cb046382f6cf609) (ReplayFast.packedGroup 6 0x1fb1075185dac100e0ac706f88a9c412994edd8ba69cb7418b156dd8fd8828c46422227abd6ec3a6485b95add8f99839cc1a520b58b96ec5eb41cb152dd84568289413c942dd8bca85e4c84895cdd85cc82a5ad9bb0c010fa682f2c1c36173b0683822b471d20b5d077285e94153a0e4105e0821a2febb091727ae83214eeb94f5d8782822c2eebb17d30fe9820cc1ca617530fa98382c1b161f7327e054d763f62745d075150d761be20c310720575762f4a0e40b6aedd9749abb1fb11c948f0a48cba0bb106d885f2c2ed608071ab0835341812088906f85f9761b4a0ba5045682c941c81765d8600835843ec20e40a32ec341c168e685cad2ec7ec41d460e07068383b2c2f9617fb0bb582b1c6ac20d4d3a2ec2834181a2d6106f851176148617ccbc2ec2a8c2f463be2b42ec7d34df3a3627065183b9413ca089d0bb6822b2df3b23890fa653e762e9a0d23059185e0c74e1479d840085d342f260d9d0fce8c2cca53a599d0ba282314176e1f5f043783bbc1c061fd1042198c341c45599d840085d34f53a469d0fa485cdc111e0ef706fb8380c3fa2084307118d84440f5469dad4e85d32f53b084904bb56a762f9a0e0b072987e2ce939529d8bda831d418ed429d84738369c174e0e0304218388ae93b084918888ba4c156d449d860087d34195208a9244ecbf5c1159709da99685e54c13b17930faa96472fe3b177d05be834f494014f1d840085d3415460b450ba28387c1bbe095f04b28efcc16e617730fb98394c2ea61f5307258362c149638fcb28eda1541289451d8477943341001591d8ba682a8cd15a4e1d047e833f4174608172f0ed9324dc3b32690611538761002174d26d6908741a920b490ba487d24164e17f705c7953244145421d874c97072f83b0d831118570761002174d05519c1b4e7da4f852df682d142e8a0ddf04af87d7c12ca39b505b987dcc2efa0e530fa98392c14960b23069185d8c61455bedac228d1d497db3b0715435cfb618021f4d0751927c4cbd258ed18f08c38c4bc617cb05358386c17620db10598834c46cce0e4106b58330413820ecb064d85fec169a0d4d05468358c16c60be306f1825141dd217cf04bc8329c199e78ed0537827bc1c063d113214832b4115978ed843a8ffaab1db0801060087ec42e9a486d0765821ac143609bb0bbd85fec17620db10fa8838c416620d3106f882dac2ed61f6b06e585f2c10560e3b05bd82f2c18f60ebb072082d5419820dc104e0979b4168a08c504af821bc10ea4f80af36de1b4aa9208750fa6829bc13de0e031f998288c1d060b830fc19d1b47a2208ad04329f8946212178d045a5d1b61546778d049f82d8c6365786d9d8b829bc3e7e7ec4a436d1eb43f61706d8fd885e9c1c3e179f078f91324bb5a6bad06d8821ac1d9647ad86b583bacbd5a0df0b5d6c7ec41c620df106b583b2c10d66dad05d8576b6728a5844b6d6c7d44ba014dad8582838e4147232f50bd7821bc3f6274ad0be585dac1bd60df12f5693e148d015ead860087d341c620e8d06d88d0fc10d60ecb051d821ec1af60a4705aa832d4113a6cad069082192d95b0e891e509df92e95b0a6b06d8962b49f0a0b3105d7562b673363b76b456c20042f620c810540829441aa20e710feb838dc2eae0875239682c149489472d972d82414172e0e0305918a8347225532d840085ec4f19a0c810540839c43fae0e370bc98fd6c2f2a1f550bc883a647e664e2d33a68315411ae4fcd0fcb8d804cc594e2d856b9b5e4760e0d22b316c7ec493e265e90598836c410d60c6b0535839ac1d960dcb0be5820ac15961f2b06b583bac1636087b06bd8291c3f8e0b2b054d82d6c3ef60f0705ed8201cdd994fcd8fd89933493e265e93b66836c410d60c6b0535839ac1d960dcb0be5820ac15961f2b06b583bac1636087b06bd8291c3f8e0b2b054d82d6c3ef60f0705ed8201c12366ecd8f9d92c541be176cd8fd882a8c1c620df106b583b2c2ef617fb3bc682d8c94020b9705be8380c1d160a23072982e0c64c564cd856b9b5e47bd178cd855197534174608170bc993d32a19b2393052c583363e9a0e1b06838a68ca8522512a7a6d5d341c7208eeaba6cc9a48791674d86008c7844bc617cb0fd5829ac1276173b05d8836c4fa9b5a4d150357536989a31e10be582f2c1b561fab0535824ec2e760bb106d89e93418021fb106e88f74c1c820df10790835ac19ca0ecb06ea8ea4af49b0bd12d26c30041b020dc11c748339418ca0e3105988d99c47c63da8a626c30043f620995062a8395490aa0bb106d885f44cf1a0e310698837c42ed617cb05e58b75c1c81778d875182c3443b9678db8ba9dfd4da1a4a8d1d699fa3418021fb1075197c341e120c31173f89dfc128a0de304ed8376c1d960dcb056582cac13560e411f69827041dd17e8d8fd8828c415f23dd0a746c20042e9a0b45046287d7c10de0e030bda9de02951b0a85060087ec4a11a5f0d0444830c4e61a0ecb0565835ac1c8209c114d185f2c17b608fb04038ba9aa11b1fb1051882ca468c60df0af86c30043f620df106b582dac1d960dcb075585eac17a20d810b985cc362ef617fb39f258c364b620934a186c3a7c2f2617b52e805b43618020dd12306830c4d8ea0e4106ea82b2c13960c2b07658372c14560a1b069d838ec160e1f4d2a14822b418ca5ac8a306c30043f620df106b582dac2ed61f6b047583b2c1b9617cb0415828ac143609db0bfd85eac173609fb05e58e404113609c7072088cfc1c424ff51848825129feb55f507515dfd63f620ea322fa9b9d4f5ca0df106b582dac11d60ecb06e5828ac13b617fb04fd8271c128a55f585fc9a15454e945f58fd887d341d460c7d2c7a822241e120b093e7a90b54129a17fb0ffd83b2c1b960b1b06cd8361c16b60969070c839e416320f1d043187ef2f9eb1f4d0751831f4128a2e7f04ed8218c1d960b1b1ca9563d618021fb1063e837c41ad60b6b0fb583b2c1b96082b050d8276c2ef617fb045585eac17360cdb04fd82e1c1136096922ba8251415f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7aa304c05198e10921f36bd31c5e547e655a63846897402d4c70b39075b5298e1a7a17b9105f5498e13ca0ee5363182f0411da7c82b631c3004c8c61fa9045083902c8c71f4d2831827941dca1fa905929c18e153a08aca831dd0043e99606384bb85e4cf0b97fa384258354c2e660a73228e5de8e172a3feaabd1c2f2ccf470e1b06839ee8e18d24c0305345ae8e1a721f36a5d1c20dc126e2800a9d1c30041b62259f3ed1c2c841d515da385b29fbf45a154da3855182c8c1a464f9d0ffe9f072f347080105b983a2c2eca0b653d5182df458620bc5058a83c54b3fa0980bb51d880c12f956a3845083b92cd470d953f8e51a8e3e727690bd51c2e54194a0b64b551cb2c43ffa0c0316498f34462a142a3ae5182e54ac455ca385ca8fccad9470817071b90f2445a20b76b251dd904164544a386708349af1471fb1075185dac100e38c1067a82bd4149940a38b9c9670afe47174d055187e2c18960e530ba98382c1c960d8b2b7e82df2d647748319e052c8e7e665622b991c30043e9a09e53f2e83b92fa477d4d06005748e1d3245233d1187e7c2ffe51232291c3114148a178505cc9550c3f9e6342a891de88c1dba0be7041b85e3c17be17933b11df70c67815623859187ff418065800bd11c7ec41d467423067a82bd4b8465543072682114cd855c23872287e14cd860a4cba11d108c3f0a73431c605108e97861f4cbc11c39242e720db0b411c303c1d1e084f04a783c3c3e6e0af7256185ce41b322e52bbe1c21ac1cd60ecb041582b2c1c0e1f3b234152f0e958670c30be582d7411ba33b0bee1c30cc1c660d33072985d4c19a60e8b068585d2c4fa559c3b1c1978f2d38756c3076e85f9c186e1f8f042f85f7c2efe0bff05df9db0e18aa46c2ab61d0d0c678166c3ac818201a8d875e83256185f2c2e767242a561c2b1c968572c3860087d341a761f3b045d83b2c10560a2b05658381c1cd60d1b0720836c41642740106345c30ef3065e8314008231c158e0ecb0be5834ec1a0e6a82aba1c33941a76173b076585f2c118e4b43940098c0ae6870d6b36c185daac6875e832b2150d0e1c666a431ad05750e1d460c0f07478253c7e1d55438fd883a8c19ea0af5074787dfc19fe09bf04a6831542ff60807076585f2c15960e072d215590ec70663032d2e85f2cb487173b23415a90e6d223192a521cef4c52957243868391a0aa487563d2b48930f49dfa7cd10be5836c4176208fb06fd8201c64cd78438fff82e64179d6843bf419e60a9087080130c185d32a0871fff07078347c1dbe0bdf061f82d7c176e0a5d0b9c8257c18aa0ce131c19e60a970730a307115ce0e173208f6a9c1c2114c7070a4514008231c158e6d83876585f2c1a764902aac1c2e64119d6583854683a349c797983862a96974c6065e830be585cecd505618385a285d14d9057e83ae4197a0e17962b310be585dac158e535d1ab051a0e3e9a5c833a009aa0e18021f4d04f283b94144a0e253e41d757411595c83b70183002d9076d0304249120ae9070c3315b18394c62c5448385db85e4ca1055883bb2e83154179617cb31815420e3f1233c10619834cc1ca60cd305b983a2c2e960d6504af9d974179617cb2b0182d7c18aa63038bb58201c158e6e3d1ab05b40e10920bb706708297412bd650385cc8333a8a070a5d2f1e9c6f2b20717cb3481c5cec920750bd14d15c40e1bea1ffd3f018c9c411a97e03869e837d414296e0385b0823841c817603871c821baac070aa30bbe910f450357a03a51e8c782b4070e4915a49b572940708010ba69480e1a9236e2b101ccb441d15420385cc87d3af80725f114005700e14a20d513d6e5300e18025a3d0fa65500e18021fb106d882ec45d4e763cb401c7ec42ed60f1b0bcd82f6c11f60dfb040385e1cd7fa47fd06f8837e47c6547fd8fd882dc410f2651cb5fec3a8ca47a094d043182fe48c7a0b0cbefec321467820c3307198394c2ea60b7307458342c9f8159fd8ba68254c11a60d530669837cc1e1676fcbf7ec20042eca320b05b253bf611ea49a0bb7ed74f42f9956fd8bbe824f41a7a26b2bd7edc494e1395afd840085ec43ffe0b0107808220415c20971051385c9c3f4e0a67067383b9c17ce0c1705008240410e20e9904d4826249e7a0c85233e92df41b6a3b1706b387dd41cea09270473834e497d94b7da8de82994bafa17390493829d4be795d7d84248249cacfa2801046382b1c138e65e9076585f2c145608e70fda821ac11d6259f05d3828e44f6a39b51a5a559f6e24a7a7d304e519f617320ca6bd3ec30043f620ea33e68930f4ad22563d24d09c4942f960bb106d8837c4fbba0f1b074d85e6c2eb608fb040382b1c63c20f09061882224174e0da704a283904129a0c3905f1839e45d4e09c106608358c562e091506748344c1d060d692ade838145af155bd8739825cc1ca60d5307458242c129627d2b8dedc494c13951bd86b395cf4d57a0c530f9c82124124e0e612bee83b4c2ece7abd8ba98362cfe396abdac5e82124124e0e610b9c82b4c1da64d3d072985d4c1b320e0b07258362c55420ea6ac5ecfccc1e0a08493a9e8249aa17b1f4d366e8237411da09e4af9ec20e4d1820da6a79ec2a84a67a573d93308274c1ba60e5306698382c1c960b8b13e954cf643e20e4b07298274c4cc15d3d875e8229419294d3daf1e8249aea7b084514008231c158e09c732f483b2c2f960a2b0435823ac4b3e6905214e578f6e24a532cb71ed4d741a994e3da51e837c2ec7b09d121ae558f6179637433cc8518f610f20944bd1ed127418d15a3d8b9487ca491394a3d9f2183a8ae47b65e91400548f6e3ba0df91971508f618666ddd0729824f472854c3d86b585dac1d9617cb29ee510f6100217b10ba685d143e8a0e5706de82df41d160e530619827cc1ae2088d044a55f7618aa4d5cb3eeca004118e65e90765821ac17621f51274654f761436094706839da82fbbb49a12b6e836c2dbbb174d0619838cc1ca6175307458342c506559dd8bbc87d62d3bb17cb05e58dd0ae3bb) (ReplayFast.packedGroup 6 0xb072cc552e2ea85252dcb9c5d8e0c91c5538b85518380cfb15438b9d048c64afb17285325c15762e93e2598b050d8246c1d96082b0565839ac7bcd598ba4c587d32d317087528295262ea852251305345462e180208bb3961828ac13820d1b053453a2e61027da2bb45c5e4c14ba3474b345cec2483c5468ba945820fc14ba1793043a9d80c9e39528bb0459322cc91609d7052e821d4ab654c8b845782974a63255b2b245c5d347412488b0566829746e11488b9914823fcc992770ab045c7ffc15fe09ff05eb89c24195d4f0bad858a002ee170a5d2ad955c2e1aa61f530bd9836cc6e415b0bb4ee82b1ad6170aa1242152c2e1bce08172d7e54c2e1e3e41e2b185c5ce41ced430bb23993e12fa170d4d060688bc2da170a652685c2f0c1d3209a937f985e54b016510b270585ce4c7066252a885d702c9c1617392051931cc84a647d2a705c7ec4e41617cb0bb58201c158e280106a69960ca539720b85e585cec1a0e5063399194a72b8170e3721e491d8c3f160e5306198814481460b76ac05dc02ca0165d230fdf5c02eba460c9ea805d7fcc109251232051821dabfe7178530295bfce132a0c55287998fcc84064bf305df8235c3f7e41e2a5f9d094c8ec65cdd33e958fce154675f322f985e8c3fae307522f95d7ce15460ba332f9c38dcae9945f3a4798994ce3e608493be9826dae3e766a307458262c1ca60d53055982ecc14e65af320f1831d48de75e3d048b5ebcef47a0a68ad79c20042f620b3920f18394412a20d0105cb87e5cf1e674730be187e0c722608052d6e5e3ce2f7a089106bc8dc8291e708d7064f9078aa1e7084505228a004118e0ac7076383b2c2f96082b050d82f2c1a0e66733ab9995cc87920c4b283185d4cf7460d8b1060826ba9ae74ab305d85d5ce3e9a76730fa7595ce100217b120f1956f41ca2095114d19418cf7460c6904cb838a4893a28a10fcb5d9ce534650632659599ce2e9a0aa30fee8bec41d16506307299ee8c18d20bb30557838a4d8e708912ae9531ced0e67072ba39c288c10064472b239c2114e479447387398392cb3ba2840b439c2f2cf8066c52b839c7ec4cf664fb305358fd042f96658336bc53ece17620db11b339b5e2cf670d6b05b5823ac1d960dcb0515821ac1a7617ab071d8271c17620db114009f48cdaf155b3a7998264c108a2801046382b1c1d9617cb043582f2c2f2a174d05519cacc11fa0cfd05d1838dcdc3946b3a83182ec4f7460c692559cc204a74572b3840085ec4a9660a5106a8839c43fae7adca659c5f243f927f24aa59c2a8cb16617a3074c9e14ab1670e9920f18203c123e4ae31ba182ec4cbd246e50fa890c329e6772930f9897e4c2f2a6e333c1983c5c101e1f8f074c924cc154265331b8482bdc1b3217933f919c51413ed6533b4998343c93c669c334115a4cefdc634a0a499d9f4cc266565324f1584cefbfa0d0f34e183384d0456e33860087d34198a0ac504ab8247c2fbe0e991d659fb8cb8660d5f3a19908ce2ebe0ce12619570ce69423a092409530ce18aa5742ba19cc06c2f2626533251831baf067174d05519ff4c1bba0bdd0bd187f5c1d324de2bfe9c3a64cba67b5320f19df4e1e3e0ce13ee959f4e190a47d385518cf0418660d33211e8394c19a60e8b0ba58c74afba70f1f0b9c87d3c173252433d7e5574e2f7a17e8b2e9c2004d6a60aa106d082184f6a6098105298254c16a608d307298354c2ea60cd3063983a2c2f66097306a583c2c2e7217b10fd885d3415464a43055c83ae413720db9228983664f5fa712524d0930f4fbba0df105d8836c415de17af0fa885f441c620c39276e87d6488ba0e9ebda9c5ec41ce27c52b5a9c20042f627d530528835441ce242dcbea9d594c2f26174d3af19d94c1ca60e0b240985dcc3ee617530fa98362c1496177d05be83af42f9a0ead237282c8aeca70f053cd15594e190a75e319e0830cc1c660e530ba982dcc1a164812b129d080cbc79425385cc85f3af8a708012e0185ec2d8a71fb105658b1a456620ecb04449a7a2f0a7174d05518377417ba1fd726f15414e2f262ab2b029c2e647912634304e757e4e2e9a0aa3047e833f41dfa0ba3071b8393c147e0f052ec982a842e726b631a5095a4c197d5d938b9c91a4c9d2633c10619838cc1ca61753063982dcc16a6176504009998c10021f4104608256411dd4e93865f83384ad270bc323b1978f28d2709950fca821543f7e6963065f5ca4e15465093041c9b24c1746179336515b24e1d32179522495d24e101e0f1f23418327a89277a9d2571821242f2668c1055b5c24e18aa4422a849c20042f625ae304ca9a04cce260a5106a8839c4b9c56713b6099a44c18be09b7074c8d24414c20a53046983c7c1ca60cd3062a83a2c1e160c9f0bc99704a8a270e2f1484822443fd16913874c85d3415466613047e833f416ee349105298394c3f16179306115984eb0267ee31a508321467821fb70619831541ca6087707459fc72b82734530ba65b04e2e9a0aa306ee82f7412ee0e993b518d242b0277ee31a485a04e1d327012a409d768c2e997013840085ec4e7c60a510728839c43fae0e37048b83214feba175727ae831543fa67abd046b5cf8ec7c65b6328f158f8e2e9a0aa306ee82f742f464de3965a825f2ebc70a5304698394c19a60b73074583c2c9f8149e38687831541e1d51e38424826dc83c70c853b115fb8e14a60b5304698a52c1ca61753066983a2c6d957ae3ae4198332b5c74663397192b8e109209b6b971c20042f624ce3052883544b9c71fd7071b9eb7299c77b630582834e416ee17b734719de8c3f6d68e3b8b19238ec1c670e38be582f2c86c560e385ed8201c6ac20d4d0fd883a8cf40631e105498900a8ec70b9904175ed8ea6c65b63842482ddad6c70a53072987e2c12455363beb183a64c0c54363ae419a40afac708490bdb83a642f265963043b9a58c3f6e085525915658e3f2a6b22b4b1d6974a0c66842b8b1c2e64116d5163860082f2c1c36173b0683942f41c8250632b51821a2ccc7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174d389d83b34139a1f8f0bef82ffc17867afd2ced826741cba1f3f3d4d9e60c927747db2bd15c4eefc760c17049b8293cf3b57e3bab1d825242e4e0f1707079312aac776a3b06a28299c12ae0a0f26255a8ee17867afd04ce9f0ece076099534655f0ee10020e812ced8243cf30657a30be585dac17b608fb04039376c3eed703bbbed9140ca086095f04d495e8cf59617e523ed5df6eebb657dbbcc1826a4e7b547db8be585dac17b608fb04039376ae7b757a30be585dac17b608fb04039eb2c9bb7578b2d255d76e8d3659db0bab90e2a8bb759db04875e76e187e4c4aacedc2994fdb569db874c99a2a93b70c8519e08b024731161db874c82154cd157edb840085d343ffe0bc30bc982974feb6094906a482d242e921f49059387c9c162e08970bfb87fdc141e0a8f04c782e3c2f1e0c4f052782624c1b61737069c829d4940560dbaa648cbd4ed957f5b8ba682a8cf6b608fd067e82e8c102e0e372f0e5ed6ed6b60e99334d5ad6e1092555b36ad90d6c19ce615aa1adc7ffcf2b60ee730ad5b56e3ffe099f3cad8367aaab71fff04eb82f5cf2b77b9b20ad83924124e091704db9856e1d32464aa0add996c19721fa7062b83a6410aa259b34c55996e1d324a5b04938245c136e464aa52ddf16cd8b60c5105138295c8c957c5b85708389cec956c5bafcd95b2cd0b608570fcf82154ef3644c92ad95a16ea0b6494b1fad90a8aa0b70b95043a8e2acd2662a6aafcdc305c126e0a5f23255de6e1b6a0975074f91b9472897b9b8bab8359c3f6e08bf0fab8343c1abe0abf044f82d9c1e3e0e49074c9866c7912519b1dbb9af2c1b6a173938a59ebf2a337099534a55866e50020ac70be582f2c76ee6bcb06da8dd0c8615669bbb4587cfa8d37654b06b35ea6ef59666caad4dd806c2f7d6a9b8ba682ef448020d7d077682ab42f997c9b8fff9326c1b7d6c9b8fca99f4a9937611b378d826248935649b86cc9ee8a893778432f8d927c4ef860bb1298d9418c1d96518b050d99c6abe371fff2b8d5bc6e3ffe0c7f3e8d9cc6aae370849073b59c6e3e9a506304f283b9418d20a2538315cc6e2f6a4ecaa98dc381cb1d6506328c55f46e3ffe319307058342c16160e530ba987d4c16660c730fc58352c10e6778b05b75846e3ffe084931855f86e9c36581b068f9d86a9c371ff72c0d5d86e1092581b0fd8827c42ee20db7072482f0c2f265deb04ce85ce4ef860bb12ac19462cb1d609e50765830944065781ba5f5977aab037481b06229e88a9037501b2aa19108aa0370a453d115806e1d461fff076e8258c17ce08370bc787e7c17be17ff29f583bfab7d74beb069c9cfaa97d73e5118c95cfae2f26416aa9f5d0e2c2f2a5d22a1f5c39341c8a0a4caef5d3bac197217a7052b8203c123e41eb3f4183914f14617cb05e585cec1a0e7492a0f5dbbac136e0e4922115bbae1a72516aa775c30043e9a52eb066282b1416ae0b1f3975821242f6d72eb8724908caa5d70f05217558bae19c20916a175d73ac102e65f2ae75d23ac3f4e0c57042f83a642f2a7622a275c338410920db6ac75c2b2c1c0e4682a475c3a64d6d61727078b8325c3f1e7b6b2ad9831d43e6e0ce1341191dae2f2a69c2bdb5c3924b6d7416b0f9b5adae86d6636b0628830dcd4d5636bb415945aa86d75d6b061b9e5aabad7456b062882124122e0e492f419d9728ad76a6b3cb5dfa0c1c8a78a30be59c5ae17965c82a8b5de92c188a7422a0b5c31d4d5457e6b87518201c158e7d0b1ab05d9ae2f2a41e2ab35c36d43eea6aa30bbb8349cbb556a6b860087ec418820a4105a885d4411e20cf105138225c166e53ab06da821241a2e0e490b9c968ac1d62086b073583b2c10560e07048d87cec19c250630bca87d348fa60cd734e18315497160d96a9d5daa8c1a2e0e492d159f0aabb570db50fba996ac144e6aa3068b596aef356722b04935e6aed5460db70bdb87cdce5566bcb0fc28e3041ad6176b0fb583b2c2f96082b050d82f2c1a0e5c8328319152c14d172ab8622984aaa5571fff06a28319c1cce0e5706ab8383c1a3e0cdf076f82f7c187e7b2b0fc2831141c9238c105db85dac2f960bcb339585e54199e7ae3357259cae12be0a753be55ecaeaa56095f1be49df2c14ea0db505db9d4ac2e726b0b38de836648d15752bb0a590c2aaa57692b06da831d4176e65032fe55a4aeca066a2aa495c2a84b1062ce92421584aed0565e2b11449aa8abc57762b32e5918ac7911762b840085d34129259caa315d56cc3eea7162ad15c2e641d2d6a2b84249f0aa94576c4b14d15c8aed05608010ba69480cd5457c2bac15825242e4e0c97070787cdccb9655b33c15c7dd41a1d582ba4159a0ae2f2a4b0aa415daf2c1a8a0d5705db9df2c3eea5fcb8b9c83384cfba66cabbe5cdf249e3957cbbde587dd412ea0d3ebde5c7edc1cea0c76b5e5d8f2c112e17953d319588ac79745cb2ad99072ccb961fb704ba834fcf4c64da2b2e5c2154a0a545cb840085d34b3970d4905a485d243e920a0f3b6585cda839755b30fba839d418ee4ecb99349368aed971739105155b2e10aa4b0ab365c33843eea7afcbd65c267414ba72cb0fba83b3ae59774cb067085d5c1ace095f065f87cfc1e3e438aba65da32c132a082f2c655132e2f7a2cb506be5632e199e7b4ab465c3004c1c668730be5829ac18360e1b068395e8cf0460bb106349ebcc9d15474baea582002f69717cf04008c64c1c160e5305698274c1d32754b2ea5c280412020e6113305d52e3e9e0a9721c55952e14ba4b0aa2a5db12c116d794b865c8397c83c5694b8bab94c2a929708750bab5c52e6e8625e327c25852e1cce0d57070f8377c6f924f0b35855d92e10ce17e705b39192e10aa41e2bd25d342cab655a4ba92582ec4a8065d8b34015492e10d67f8b07355092eda1655b2be25c22fc18aa17beb625d32cc3e994c4b8bca83a642f263a0918c99d88af0970c010fa683314158a0adf0fef85d7c98660d5ebfc5c3b2c10560e07048d9662aef1717b529c555e2e15960c2b0765828ac1436) (ReplayFast.packedGroup 6 0x7017062882d44112e0d57320b8335cc42e1f85042283a141b0a46a329758c64c1a1617390ba98d9441a2d6217b60b9821c10d66c8707355b05e1786781aa60bc386c2e760d07338d5905e94ce08490fca8345c1d2e626723335c05e1002174d2b9d9a39cc88e55e705a495f9c108a738aabf3d2c1c10725be70b9c85cdab7cf1f31059c93b9c9c1617cb250185dac100e0ac71ab08353499ce479caaf3c20042e9a54e705a287d14118a0b5f39c585ce410720bb704379382c3f2a76e6a773c2f2c96cd76e785518380c11a27103056a82fcc2fe60e5306a9827cc1c96084b2ce487e8c18260e22a673c7ec440260ea2aa73d231c11ae5383258382124c68d68e7862b87fdc1a3e4626a873c7ffc144e1fa707739911ca7064b070b9c902eaaecf089923b359d9e4d4633c0a3b3c2e64194e5cdd0fbb94d9a96cf173b06839309aa6cf0ccf074b94d1c154e1fff2313887dc3ffe462705cf9f26a8acf0c010fd887ffc132a4267062882d44144e0897052b8355c2fae0c37069b83a64f4ce4667ab618365af4cf0d99074b9c99c94cf0e4929335c99ec4ce526784248345ac4cf173924135099e17860e990fff9619c1972086706cf9080c95c6786787249769ab0cf1fff2fd38285c1cbe09ff3033d6d8c1c9247632ed357e9e1002174d0fff9b69c16921749059387c9c162e1ff704c790bec19ee0d992c239841cbb4f173935535b69e1002412720d3822041bce4b0b04248397463260e0b072982b4c13a6474aa0d3c7ffcd14e0e57068f83b7c8d4e084905db59a9e1a0e4a2aa353c39242e7278873553d17ec500208c7066382b1c138e0ecb06e585f2c1456086b050d8206c17960d07047591acad14f70a70feb9276ae14f1fff22938315c17ae5cdd127d87cc41c92173922fd92e8c118e0cc7056383b1c138e0ecb06e585f2c10560a2b04358286c10360bcb0683823accb8d45278fff9189c173e179336fd9849c87167706b093c7ffc43ed41278fff82b841c4e0e6704f385f9c18aa6dfb0fb35189eff8e0b3f30139609cdf0e17fb040383b2c2f960acb070385cec984f506323c3827942f0a516305929b372b04f0995062a97e1a904f0bb104359fe1ca495602786708212414ed7fc7bde38227c8f8e099506ca82a7c89d6761aa3e3d0e2cf2957bc78bc99231c132a51c7062a83c14bb8e0e4904249571abb8f08492ae3833848716424aaae3db7ec10ed65c7a8319720cc9360c6905349b12c9ae608b6a8e3de31ca98e084506298a004118e0ac704e383b2c2f960a2b043582f2c11d668c70fdb9e56c6e860bb106d883674c8e6430b15f78bb62a98f68c70fdb85ce4e18d78c7872487edcd18f4beb34a55231e109250c6b863cf224960d50c7afa387e141c9244470fdb57d1ea68e774705e193deaee8f474706709db0c10ed4747bb0d821dc2e72738b06cc91dac2e5d53478fca9b7eac68f0aa3041c85ce4d4c6424b270582adc63260e0307058342c1ca617530fc587d2c1a960e2325318d772fc8f0c010fa687ffc198a0ac5058f82b7c13be0d5f042485edc1c920ce10b9c9f11c78124b06be23ca004118e0ecb069d82b94133a766ab223c7e14888f0c45387199e1ab08f1f851c6085dac2f960bcb06839418ccf457f8793bd9418abf0f6dfb04df5be1e3f620ea3067a82bd487d5678787229e28a8f0f0c010fa68386c2e760d0729315ce1e3ffe08a7064b8303c1d1e0d8f04278253ce30e59db06879661c3eea4986acc3d1a1c2e724987a5f587cdae30f7e87042487cdc2e724686bf43d5a1c2f2659db068787dd4b6d55687b5d19676cf0554687b1438291410a61f932ced8343ccbf65d42b143c2f0cb90e738331835721e1c924662b643c3b2c10560e07048d87cecce3544878bf39a76af10f0ddf07028cf04e60e092f04cc8333ac10f0c010fd882d442ea209b1068b53c1e19c20e76bb83d1c1cf93557078fff9192c2e7d470784ca9078af60f1fff2ced85cfad60f08b92d0152c1e17866306b983c5ef411227abab183d17ec15424dfb22838387cb3b60f1f2a83c212419c209b6a283c20042f26410707409676c121e510786709841e10921736a083c5d34ac0e0dcd2ced832fcec0f0ce12db15581e2e9a7c0707668379c3fae17df2ced87cfc1d3248e304ca9276af80f6ffb3bbd9001ce00e780704af83a6410aa4842bc03d676c871655b3063a9ee6ae00f080104409676c1acd4007840082a04b3b61756b7fdc3a64cff60849067085edacff75bfb042483384124d5bfba5fd9afee109262eaa5fddf7ec19c248e3062a8212410ed7dfb8fca9210cdbf7438b33e9537ee1c1e59db0687997ee19c24662a2fdd07ec12921727078b8203c1c1e1f8f07279312a83f708010ba6953ec16921749059382c5c2fee0a0f267d826741d3208490b9b9f0ec19ee42fbb63985ecc1aa60a3319e0533ee10927afd0b9b553eecef6777b0bc982124a1f637c905db9140c12bd50fbaced87cfc1ace1757065f83c7c9ef7438b3cad5ddee1a8a59db06af59dee14ca6abb04249d5ec1a8a0a6704ab8247c2fbe0a3f06979e12c19321f952b615d5ee2f620aa3074c85e4cecf60eb906dc8387c2f3e0c5f04db9ebf46326090b06a985ecc8a25767b8ba682a8ca4f60ddd06f387f5c155e738b04ca9132aa4f70801383d82204102e4d3d18c9826741cba0e0b3cc18394c2ece0ad304e987e548e95707ba03d8395cdf76092ea03dddeec1c6e09af37ddc5ef4112266babbdddc24ce71609953add8265c8de608d70bde82244632645bb0485839a41aa617b3070287fa2eb7756c3065b90e2cf5f945bb855182acc1d6609b306d98394c1aa617530fa983a2c2f660d0b05a5835f4d536281ab35dc381467827abb851995c2c12656abbbe5d8247c109209b73d7e82674afb57cbba65d8255cce7624faa65dd12ec147e0849399d85eda8977174d385d82b341092733b04bb5c2eece765b633f9d902ee10920926bf9dc2124176e179310d990e2cf495573b8bf29f86ace771f313d7e82674f3060e5d249d9d32ae677)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f75073a8345c1dae1793069c83a64a61e319331db85e5ae85f642f0fbf9813ac85f1fff24178277c3fbe0e3f2827520be2e9a0aa30fff92b3ce79e1f7d047e833f41dfa0ccd04ff91e3c15320885048282c14ff460e22b9e7c7ffcd39e0aff06ff83b7c3ffe59cf0b9f83a643ffe0849073b9c75cbced59cf85329ec1ad39f5e4f38279fb3c1d32478f042485ddafd9f1f310fba9676c3e7e57cb055f9423c2f266757058291c3c63254acf8fff83b7417ce0bdf0bff83bfc1d32530f2a6792fac1aed54cf8fba82974117d44cf8fa69913c8e9e0d2d059683b743fce0a3705ef85ffc10920d77074c9876c117e7f3736bb51d3eb69e0e8f302756d3ee69e6b4f87078393c809d734f86009953c14820d57061b834dc109261db0fab9c35c88ad654f8fff9053c1dbe09df0fff9676cf8ae173f04249c75a829f724f37279793e187e504eb727c7d34a09e172d0fbe82ffc1d3261db055f9895c10925736b927c399c2fce0a17070b9325c1d321f312a2790bdc16cd544f842a99e3ac89f1fff05708289c2e4e0ee705f39c13e182e504f874c91e3ac09f0e992fc75013e1d321f8f39c357e3e3ffe0ae706eb82dfc19fe478eb3c7d121ccd1d478fb1c782a3c19be0adf0bbf823fcb3b645f6b1c7c2004db1e0e8105079843adb1f174d055199a3c1b9a08fd067e8205c1c6e0a3f28c79676c197d518f853285e4cad1e0db50fba82ddc1a7222d1071155a3eec0e4456b347c2004c51e088105339676c1ace0849356b8249ac51f174d324783b342fbe084904bb9676cd5ae1f3eb247d223c14ca40072ced82974e61d488fa8478255ce7ed508fad7b9ec3cf3ee095f3fe382124af9631930bc98eddc8e1f63b705375ec3ea61e095f0bc9997dc85ed730fbb019b7daa61f1fff26fb9e43c18a20a27044b85f5c146e450f3287d876c3ead450f85329e7daf21f1fff37078283c151e098f0bc79843eb3b6090f259b9441c88ad6e0f8fa687ffc881e092d069682f9c106e0eff39079876c117d720f85329b26cf89617bf3a0787dd41aee179332fb5d03ec036179332fb93ada881f1fff27fb837fc1dce0bd704ef95c1c14ca1fff0424839dc9d6e5e76a7fbd6fdc13ae0adf067f99d5c14ca45f6adfbd0fdc12ae59db39fbd001cb4ae1f75127d50fded05661db3cfb9835adbef17932cfb537de3f620ef10f9395d5acbef0d392cfb517de109278f6bcfbc212485ed59f785e19ccdcb3b65af7277b828dc117e73eb275b9fddc1aed4ef78fff91bdc2e7e0b3f317b51bde109278f73e7b56bde3ffe09df0fef8357c10926876b17bc2124f73542f7a75b9d1daf9ef1fff275b9115ce8ee0db5073b835d484ee0c7ebc7bc33fcdcee0b3eb47bc93ec95c61fff2b8d82124124e7476bfbbc7ffc3e62637723bb83b742efe7737057f51dde3ffe6d7706338395c1c3e0edf05ef9d1dac6ef1fff047f85ffcee6e09feb6bbc7ffcd2ee5e7705f3820dc3f3e0eff0fba928dad2ef0ea30fff8318c182e0937052f9d1dc1bfd5e77ab3b9b9de19ce09d704cf9e75aacef1fff222b836d43eea0d75077382f5c1b3e0c7f0bc9909de3ffe0b6f071c98edc64d22d92ba3bd21dc3eea68772f9b9115c19be6b36b43bc35148e6d48778bbb829dc1b6e17b705db8349c1a2e48d7222b85e4c1b6a57cb045b82e64b36e0ab7071c9af2c632663b787058342c16160e530ba987d4c16660c730fc58352c10e6778aacdbc7e14718258470bb587dac196e53370be5820ac133a66a6a75bd128ce1ae57373f9b96adcd56e71d6ad5bc3384176d6ab7a39b9235c8c4e79d72be585e4cd96e0e39339b5b2debb56319307058342c16160e530ba987d4c16660c730fc58352c10e6778b339b5fcde19c20d76af9bc7ec41de20d273b9bc7dd488ad5737867085ddace6f5257231351cde12ce0b57071f91f5ad66f0cff3ceb52cde3eea6106b99bc2f0ca55553378fa683a8c3ffe0849389b85cb43e5a0c6305318293c187e0dff0bbb9935c46226ad6b89bc7d343ffe5237069682cb43fce0a370bc782f7c1dfe0d771188822fc3eea0ce1251bd515ca68e5a9aa91bdcb5c14ca76d73c6b930dc1c1e7386a61bc7ffc9fae0d4506ab8347c19be0edf05db839243eea44573b2e82f2c2f960ac71400924aa9faf1fff2deb82d5c13be47d7bf2387dd42f6d5bd78fff9275cf3ae405706da9d75c1cee0d75063f85e4c1e0a6766baebc7dd42eea179310d9959aaf3af1fff06eb9295c16fd49d7b0139475ae3af1fff27835475e3ffe0bc30bc993c1ce1ae7fc70782959aaedaf1fff04a48283c151e098f0b9b9ab5e3eea0ce1222b5cb5e100242d707409176a85af78d73a6b82f0c2f26760329555d35ee70e2311306b5935e187e2311055f5e35e3f620ef107339155a91af50d7352b5c35e19c20d16a86bc5dd4fc8d60d78fff85cfc1abe08bf059f87d5c157e5356ababc7f9c8aad6757b1ab8357c117e0b3f06878359c1d325357b6ab9ff1ac6af0e99042a92c2c83c55d57aced83c7adaaf59db0f9f8212453e217933cad5155e18021fff0fc08210415c20e2704338279c142e76572ced82d9c3eea4c96bb2bc5e54890e0b67222b83384992d5a57b5fd9115ad4af177523135295e14ee1f7523135495e3eea0ab6b12bd189c88ae0abebe2bc7ffc1dfe0dff05bf9015c2e7d545784ca9b7ecf8954457a02b87df4182e093705278297c187e0bff26255015e3ffe456725cb832e410ce0a5706cf9911c1786420304249769c136d4b978fff9165c142e0d37072f827fc9dce17cb05638a004c0ce6b072db15165e3ffe5e970bf3830dc10be0aff05e18212412ee42533c3357a5e2f265767074c830043f621fff398b82b8417c217e105788389c3e4e0e6704f387dc4e92e1739264bc21241a4d7497adf58349c1c92589729a387d9ab12f0ea30bf29305c2f96179b06fd8201c158e3561140083034fcd60d4d06b185e54d3866855044982c64134d73178fff9439cb22e0bd70beb8263c173e0edf0fff9145c43ee4c9aa28bc7ffca68e0dbeac8bc30043f62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91f04cf8367c2f3e1f9f062f8297cbaae0a65356b826dc8e5e179339978c64cda5d472f9c6085dac1d3217cb38b59a3dae65f0e0b0729831cc1a7217af046893722da5f552f06da9541c88ad552faad987dd4136e0d392d3185ebad25f44cf06da984bc2e4e6b4eb097c7ec4dc5e0ef1073395d5adc5f1fff3a178289c1aae17d7061b834dcca1e) (ReplayFast.packedGroup 1 0xfff99abc12921f27044b85fdc131e178f05279413acd5f17b10fff9f2bc18a20e71071383c5c17ae0837049b9413af95f1fff3497832e42f4e0867052b8203c1c3e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 33, 44, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 33 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h33, h44, h65, h79, h85, h90, h113, h121, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103

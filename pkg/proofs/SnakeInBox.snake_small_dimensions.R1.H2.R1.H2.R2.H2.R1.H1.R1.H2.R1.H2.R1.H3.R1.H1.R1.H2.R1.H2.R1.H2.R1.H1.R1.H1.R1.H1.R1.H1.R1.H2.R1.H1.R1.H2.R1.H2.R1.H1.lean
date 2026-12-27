import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 26939175854089)))))) (.fork (.fork (.fork (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 14698143899)) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716168335497) (leaf 101716168319113)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049777679) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702591025317)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802102669463)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (leaf 121509793849485))) (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 44535523123217)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 136904298930377) (.fork (leaf 142662397308512430458568856) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 7181459523))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630434348) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238713)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4309353) (leaf 4243821))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (leaf 4456855))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424121) (leaf 4473273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (leaf 4407783))) (.fork (.fork (leaf 4456935) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750)))) (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 123159127523406) (leaf 131955220676686)))) (.fork (.fork (leaf 16309141582) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 131955757547606)) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f1845a8a3c62eca30f19960883c61c223f71856a8bdc6143237718f3a89dc613b20b589db8c300456e30c7119b8c5a9446e30d631eb8cb4c45ae30c7d1ab8c2e344ae30d031cb8c341c52e30b0718b8c5c1c42e31f071f38c29ac5ce3096b1b38c2dac4ce3176b1d38c316c54e30d5b1938c31ec44e309fb1e38c5a1c58e31f871a38c351c48e30beb1c38c256c50e31fbb1838c5e6c40e30abb1fd8c24ec5f6316fb1bd8c94444f6322311dd8cbf4457630a8119d8c27c447632eb11ed8c324c5b630ccd1ad8c7ab44b6309651cd8c2394536332c118d8c5f6443631f191f58c7b544d412eb18b528dac6194a26b18bec8eac619a62ab184cc8cac6716222b18f568f2c611ca2cb199608d2c63e3224b18f6a8ea82716316a51458c5eb461630aad1058ca2847e631e851798c2d946e631f231398c2b7476630c751598c28d466630e351198c37547a630d19046c4b4c6180235318bd6894c6182a3931850a8a4c675a23131863a884c644623e3184bd8b8c611d6175a9b18c5a944c631ea91d18c7c645463289106ce4c8c615ba0c749118c5a94786309911618c22941871343186ad890c616b6383185358a0c612d630318683880c61bf63fd194408340a5fa30c711be8c5a944fa3091b1de8c27ec57a31f0919e8ca20447a30ac91ee8c2b345ba30d031ae8c7ab44ba31f071ce8c5dac2df529d184388c7463ce221d184b88fb461ae22ed185b88db46189226d1863e8954275a30c011568c31c465a316a51168c5eb479a30c151668c285469a31e971268c31d471a33b511468c31ec61a31f091068c29ac7ea30ac917a8c2b346ea308fb0f5649d4666a228809da8c8d4412352b5185168324a66a309fb11a8c29ac7aa30d0704814b54615923551856687ab24aa30d031ca8c341c52a30b0718a8c5c1c42a31f071f28c29ac5ca3096b1b28c2dac4ca3176b1d28c31ac54a3091b1928c316c44a30d5b1e28c31ec58a309fb1a28c5a1c48a31f871c28c351c50a30beb1828c7eec40a30c071fc8c321c5f23179b1bc8c24ec4f2316fb1dc8c94445723261119c8c300447230c711ec8c5a945b2317ad1ac8c358c4b231fff1cc8ccc4453230d4518c8c2d1443231f451f48c225c5d2317af1b48c21bc4d2308131d48c5f6455231f691948c23a445230c411e48c5fb459231ea91a48c225449230d9d1c48cc244512317851d884c246180220918b528fc4615322f1184f28dc462e8227118556822d2762316a51588c36141985331185c68c04246230c711e88c358c5a230b451a88c7d142fb1251186008e4462d4a29118bd68c446179221118be48f8463f922e118f8c8d8461cca17d89308c300474230c711508c7ffc64230ce11108c2b8478231ee11608c5a9c682337411208c29d4702308ad1408c33541669301186008804618e23fe18bd68bf863ffe37e19ef089f86102a3be1850a8af863d2e33e1860f88f864b821f089ef0ca1845bc308691af0c30044bc30c711cf0c5a9453c317ad18f0c7ffc43c31f691f70c23a45dc317691b70c5fb44dc32d611d70c7c2455c30c411970c358445c31ea91e70c2a6459c309051a70c361449c33d611c70c38bc51c30a5f1870c5d3c41c30adf1fb0c24945ec30ab11bb0c208c4ec309f91db0c20c456c31f0b19b0c2ec446c30e330fd94f586159a31c096b0c20046ac317e712b0c5a5c72c30bd714b0c5e5c62c30d1710b0c5cc47cc30a851730c24946cc308231330c27e474c31f0b1530c222c64c30e331130c34cc78c31fb31630c24cc68c317b11230c368470c31fa10f804a186180230618638881862d4a3fa18fff8be86684237a186cb89e862eae3ba18f6b8ae86150233a184f888e8617ae3da18bcb8b6862e6235a18542896865e4239a18f8c8a686193231a18f6a8868655423ea184b28ba86155a36a18bec89a8613323aa184ac822d255430b911950ca28445431ead1e50c22d459430d351a50c3844494308751c50c25643fb128a186b18c286115a20a186668fc8666820c929790c5a946e4309631390c7a1476430d851590c399466430d171190c385c7a430c391690c24946a4308231290c290c724308311490c244462430bb11090c7ecc7c4316731710c38cc6c430ab31310c7dcc744309ab1510c7aac644309491110c5a8c7843082d1610c7b4c13c534218600890862d4a382195e08a0861cca3021861c880862fb23fc18f488bf06133237c1862089f0611523bc186b08226257830c0119e0c7c6447830c991ee0c23045b83096106204d7061c661f0a92e0c2b341a6939c1844c8a7063e82084898e0c3004438317ad1f60c7da45d8308e91b60c31044d8317ed1d60c204455830895045a4cb062d4a22c18bd68f30617222cc184728d306155a24c1864c8e306153228c184748c3062fda20c186548fd06133a2f418708822d26e830c0113a0c31c476830ae115a0c7b842ce933418b5288d06194a3d4184f28b50619a6354194a0895062ed23941847487c8a52831f1918a0c5f6442830e5904cc4f90618e22e418fff8d9062d4e264186cb87c2274830ca506494a90618fa324185fb889063fae20409e20c200458830bff1a20c79dc48831e9f0f804e106410228419bc08c10651020b029020c5eb47f0309bd17c0c7cf42fd9378184fd89e0617f63b8185358ae0616d63381847d88e0616363d8186238cc025b0308011ac0c21c44b0317ff1cc0c7edc53030d6f18c0c7c7c43030d3f16404fa061c1a2e8186868da0614a60c2c9340c2004750308711540c7ffc65030cb71140c7ebc7903081f1640c5bc469031f011240c25cc7103173305994a2062f5a3081845e8f00241030d071f80c7c1c5e030a6b1b80c5dac4e03091b1d80c7e1c560316fb1980c31c446030d631e80c26b45a030dad1a80c33344a030acd1c80c324c5203092d0f844c4062f5a210186358f8063ed62e0185358d80611d6260186838e8063ff62a0185818c8061206220184ae8f0061b7a17ec9600c2004680308711200c28cc70031e731400c7c04600309af1000c247c2de1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6b1a3cc7ab448f308e517b44e1e6180228798b528c1e61592207992248fee611f62fb9867d8dee615f627b996748eee614d62bb984b58cee616d623b98f428f6e61b0a2db98bc28d6e61cca25b985b28e6e618d629b98b438c6e63f0e21b986a38fae618362eb9844d8dae62d3626b984a38eae62f362ab995b48cae6180222b98bd68f2e61ac62cb985b68a9a269730c01125cc5a94717317ad145ccdd6461730ac9105cc2b347e732449179cc23ec6e730cfb139cc2bec76731efb159cc29ac6673096b119cc2dac7a7308eb169cc31ac6a730c5b129cc356c727309fb149cc5a1c62731f87109cc351c7c73089b171cc256c6c731fbb131cc251c7473179b151cc34ec647335d9111cce0e478730a9d161cce06468731719121cce1a41881383986008a0e62d4a30398bd6880e62fda3fd986ae8bf6616ba37d99d7489f663cea3bd985328af665bb233d98f488310247b30a43043c4f7663f661fb096ecc20444bd135d98600897662d4a39d98bd68a7661ac631d98f42887662f0a3ed987328bb6616ca36d9858c89b665eb23ad986698ab66192632d99fac88b662fda3cd985ae8b3663cea34d98f4889366188238d984088a3662fb230d9846c8266241b30ac304294fd664dd217ac97accdba42f593759863889d662d4a3b598bd68ad661ac633598f8488d6612363d59868d8b566163635598b8d895663e36395985358a56612d6315985b5885662ed63e5984758b9661b363659872d8996611f63a5985ad8a9663d0e325985a3889661ad63c5985fd8b16614b63459872389166773238598f428a1662f0a30598472881661cca3f998f568be66199a3799864989e666dd20cd29dccc5eb457330d6319cccd46447331ead1eccc33345b330c931acccaa646bd1259985218e666106229998fd88c6663f66219984398fa661c662e9986998da661a9626998fa58ea6613ea1ff4954cc5a94653317ad114cc357479330ca506694b26612c634998519892661666389987198a2662e6630998455882661b563f198f518bc662f0609e29b8cc7ecc4e330c731d8cc38cc56331733198cc28cc46330bb31e8ccf1045a330be106284d4662d4a25198bd68e46612ca29198bb28c466643221199c348f8662e322e19854e8d8662d7a17ec930cc30c41af13a19865c85be254330cb10bd84c8661802221986208f0662fb22c1984cc8d0661822241984548236270330c01140cc5eb460330a9d100cc32747fd3171917f4c5d04116937e9863889fa618f63be9853d8afa614d633e984b588fa611f63de9868d8b7a648921f089af4c5ef42fd925e986008e7a652d229e984248c7a63e82171890f4c20447dd308491774c2704116936e986ae87c8a4dd3089d04294eba62d4a2ae986b18cba613ca22e986698f3a6184a0c929674c300469d308fb1274c2bec71d30a6b1474c2dac61d30c6b1074c31ec7ed3179b17b4c32646ed31f1913b4ce1a476d308c106204ada66ad23369844c88da670d23d6986208b5a6102229c09ab4c30044ad329691cb4cf9a41881296986008c5a6102221698f60821227cd30c011734c22046cd31fa91334c284474d30e3104244a9a640d232698620889a670d23c69844c8b1a63d3a34698429891a65b920c929c34c300450d309211834c2c843ce9206986008fea63d522fa984088e7026f530c0113d4c35845b813ba986388aea6635233a98f8488ea648923da9847d8b6a615f635a98535896a616d639a986358a6a62f362bc098d4c246c43530b1b1f54c29ac5d530b6b1b54c366c4d530d6b15e04eaa618022aa986388caa62d4a22a986b18f2a668622ca99b248d2a6489224a99f248e2a66e8228a995648c2a64ea220a986818fca61a0e2f298b838dca614d6272985b58eca618d62b29848d8cca613b6232984fd8f4a62d0e2d298fc38d4a61a8e25298bcd8e4a61576292985c38c4a6779221298b568f8a6135a2e2984a68d8a6199a262984b28e8a611ca2a298f848c8a61926222986698f0a63e322c2985688d0a62da224298bfc8e0a64052282984ea8c0a6146a0c749014c5eb47f930add17e4c5fb46f931f2313e4c7a741cc53bc986388af261ac633c99ae488f263d5a3dc984a68edc25b931f2306694d726180225c98b528e72612ca29c984728c726193221c98f8c8fb2611822ec9861c8db2676e226c98f488eb2614ae0c409564c300465930c711164c5eb479930d631664c21a469933c491264c253471930b4d1464c295c61930c751064c59d47e9308a117a4c7b746e933b4913a4c31f41a053b4986008ad262f5a3349868388d26160e3d4985358b52612d6354986358952613f639498fdd8a526188231498bf688526112a0d349f24c31ec5c933831053d4d92611f626498b7d8e92614d62a498bb58c92613f622498f838ff42789327511c244b1262ce63449855987aaa48932d510b524e1261802284986388c1261a06204986838fe26160e2f898b838de263e0e278985358ee2612d62b8985b58ce262ed62389862d8f62618f62d8984fd8d6262d0e25898fc38e6261a8e298997e88c62617d6218984ad8fa262db62e898fdd8da26180e268986438ea262f362a89855d8ca26127622898b7d8f22619a22c898b688d22618ae248985408e22613e230889444c34cc2e1530898b52882262f5a3f0986b18bc262ffe370996f889c26135a3b098b568ac2612ca33098bb288c2611ca3d0986668b4261926350986298942619a639098f618a4262dba31098bf6884262e2a3e0984ea8b8262faa3609854a8982613423a09850c8a8262f2e320986ce888263cf23c0986468b02619863409870b890261a46380984188a0263e0a3009868b880263f623ff186588bfc63f6637f1871989fc63e163bf184658afc63d9633f184fc88fc6161a3df18492830b25be30b8d12f84d7c63e4a09e492f8c5a9473e317ad14f8c358c63e308e910f8c5da47de31f231778c5fb46de317151378cb3c475e30aad1578c333465e328a11178c324c79e30e6506694b3c62d4a34f185c8893c63d5a) (ReplayFast.packedGroup 6 0x2f35866e85fb26e6b1707068149cd61a0e0b029d9ac324c566b17ed199ac311c466b0b6b05fd4f4d61c220b34969ac30046a6b17ad129ac2f24726b32d5149ac5e6c626b0b6b109ac5c1c16053e3585818b8d66baa0d349b1ac20044c6b08711d1ac35d4546b3c55191ac3944446b09511e1ac2244586b1f011a1ac37842de124359f6a83002706b35f106494a0d6100230358438880d63ec23fd58470831425fab0c5306494df5618e227d58b528ef561ac62bd586a28cf56168a09e491eac33347bab0b0316eac7cd46bab23450583497562d4a39d58f928a7562e4631d58b7e8334a43ab16a90bf64fb5615322ed5864c8db56155238d4936ac2aa418813ad586818ab562dfa0c92996ac300445ab16a51e6ac5eb459ab17c91a6ac7f5c49ab08b90f8c4e35619d20c40946ac7d0c10a530d584b18835614663f5585998bd56472a3755871989d562e663b5586e18a55256ab0c7119aac366c46ab179b1eaac29ac5aab0b6b1aaac246c4aab0afb16f44e5561c52081894aac22ac62ab0dab10aac278c7cab1ed313ca4b95613f236558f7c899561b4a3a55865c8a956148616a2992ac22a4188122558b698b08278ab0d75162ac5c441ca1345586ca85d5248ab08011c2ac2eb450ab0b33182ac2fcc40ab0bcb1fcac7c045f2b08191bcac2ca41ad927958bc18368a772b0d6d15cac5ccc179533958421835b2472b0a331ecacb2645b2b0e331acac5b4c4b2b08ab04d14e65612d6084694cac358c632b1f8710cac351c4ec93e9584008ba56175a3695851989a5612163a958f858aa56139632958f8088a5619723c9586b68b2563e6234958fe187be2492b08011c4ac7c04512b0a33184ac24cc412b0e331f8ac34cc5e2b1fb31b8ac5ecc4e2b17b11d8ace4542d612b1585b582e1a662b0871118ac2ecc7a2b09731a8a4b4562fc216f09a8ac5bc44a2b17e106284e4561002291584388c4563f6221158bd88f85617a22e158fe88d85611622c80930ac348418813a158b528a8562f5a321586b1888563d0a3c1586c28b0562f0a341587328905616ca3815848c8a05663ca3015863d8805614f63fe58b3d8bf963cf637e5853589f9612d63be585b58af962ed633e5847d88f96108e3de584c38b7962e8e35e58f5689796199a39e586498a796774a0cd298f2c300443cb0d631f72c94145dcb3d651b72c29ac4dcb0ceb1d72c206c55cb08fb1972c7ab445cb0ccd1e72c28c459cb3b651a72c310449cb0e6b1c72c35ac51cb096b1872c2dac41cb1e871fb2c2d1c5ecb0c471bb2c9e944ecb0cd306494ed9646ca2b65871a8cd96146a0bc091b2c26442ce93d6586008b5961ac6356586358959618b6396586ad8a5962d0e31658fc3885961a8e3e6586208b9964f4a366586698999619263a6586668a9963d5a3265867d8899612d63c6585758b19618363465864389196128e386585188a19641b23065844a8819617823fa584c88be96182237a584cc820e24f4b17ad1dd2c5b743e452ba586008ce962d4a23a58bd68f6961ac62da585ff8d696738a25a585938e696112e29a58b778c696102621a59a188fa967c922ea598928da961b0a26a58bc28ea96524a2aa5863e8ca961a0622a595928f2961a0e2ca585838d2964a0a24a585358e29612d628a586358c29613f620a586038fc96190e2f2586208dc9611d227258bf68ec96198634049592c340c664b0d071192c5c1c7a4b0a6b1692c2dac6a4b0c6b1292c5e6c724b37a9044c4a496183223109892ce094424b23111f12c30045c4b17ad1b12c94144c4b0e191d12c340c544b0d071912c29ac444b0c6b1e12c27ec584b0c411a12c23a4484b1ea90bf64e0964ea2282586818c0961a0e20258b838ff1614d62fc585b58df1618d627c58bcd89712778b1f7904514af1614d633c584fd88f1611d217ec9ee2c7f0c1ad92dc58461898626b8b28890439497166f520a989ce2c3004538b0c7118e2c5a94438b17ad1f62c2ffc5d8b3aa91b62c7d9c4d8b0cd71d62c5afc558b37e91962c9014458b25051e62c8614598b2c451a62cf514498b0c411c62c23a4518b17ed1862c7aa4418b08951fa2ccd145e8b08e51ba2c7ab44e8b08fb1da2c29ac568b091b12a24cd162f7a394491a2c25ac3f753d4586388b51618d635459c22835aa4a8b35850f844e5161802294586388c516748a21458f848f91648922e45847d8d91614d6264586358f112748b0c011522c2c6c648b0b6b1122c35ac788b3f8506204b11618e2344584fd8911617f6384585358a11616d63045847d8811616362de89fc2c30045f0b0c711bc2c22544f0b35851dc2c7c24570b091b19c2c29ac470b0d9b1ec2c5eec5b0b2fe9054c4d6164892258584088e61619f6298584b58c6163f7608b490c2c30047d0b0c711742c5eb46d0b0d631342c2b34750b0ccd1542c7c24650b091b1142c346c790b0b1b1642c7c6c690b0a6b1242c25ac710b0b6b1442c23ac610b0d9b1042c201c7e0b08871782c2d1c6e0b0d6b1382c2fec760b0e471582c23a4660b0c411182c324c7a0b17ed1682c7aa46a0b17bd188249416180239058b508a4163e421e749882c3584420b0a991f02c5a945c0b17ad1b02c36144c0b17851d02c3994540b0c191902c330c440b0cd31e02c5b74580b17ed1a02c22541b39240586008e01618e228058b528c0162f5a200586b18ffe669722ff998bc8dfe6159a27f986668efe63e122bf9848d8cfe61a3623f9858d8f7e63e362df985358d7e612d625f985b58e7e611d629f986cd8c7e6117621f984038fbe6110e2ef98f438dbe6168e26f986b58ebe617f62af987238cbe6192622f993bc8f3e618822cf99bbc8d3e62fda24f986b08e3e6193228f9844c8c3e61cca20f986e08fde619a62f79856e837526ef308951b1849de62d4a3b799c348ade6193233798f4288de62f0a3d7987328b5e619a635798f91895e614aa3979863a8a5e6146a0dd498bcc300442f30c711f3cc5a945cf338791b3cc7c244cf3091b1d3cc2c6c54f30a6b193cc2dac44f30d9b1e3cc23ec58f3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ddd8bd68d7763ffe25dd8bf68e7763fda29dd9fce8c776152621dd85818fb761a0e2edd8f838db7614d626dd8bb58eb7612362add8b7d8cb76135a22dd86d68f376179a2cdd8ba68d3762d9a24dd9f208e376189228dd87168c37618be20dd852f8fd767e3a2f5d84388dd76175a275d84b18ed763ffe2b5d86468cd76722a235d8fd98f57610e62d5d87198d5761a66255d8f398e5763f16295d86258c5761396215d84d58f97610d62e5d85b98d9762de2265d8fea8e9761ada2a5d84f18c97617a2225d8fbe8f17618462c5d85ca8d176156a245d86da8e1762f22285d8f448c1762f4a205d8f528254a7f3b2d9d05814be763d1a379d841887ec24f3b0e331dcec5ccc573b0a3319cec79cc473b0bb31b1a4f6761c6608ca96cec31c46b3b0d6312cec341c733b0b0714cec7c1c633b0a6b10cec25ac7d3b176b174ec5fac6d3b091b134ec316c753b0d5b154ec7e1c653b095b114ec5bec793b0c93164ec26b4693b0dad124ec5d4c713b0a2d144ec24b4613b3e41104ec5e246e393f1d970e8bc7614c217f69b8ecec744e3b09991c8e4ec7618022b1d8bd68cc7611b2231d84ce8f4761b522d1d8bea8d47613aa251d859083102723b0c01148ec2e44623b0839108ec5f647c3b1f2106c84b8761802361d8bd6898766f523a1d85ea8a8762faa321d872a88876133a3c1d8b5082262583b0911041c4d0762d4a241d86b18e0764fda281d86838c0763e0e201d96768d5b27fdb1fdd17f6c28f41ad937ed8b9c85a924fdb16a51df6c5ce416052bed84388cfb61aea23ed87288f7b612a22ded84488b4526bdb080112f6c272c73db0bcb14f6c7f2c63db0e3310f6c5ccc7ddb0ab31776c7ecc6ddb0cb31376c5ec475db1f011576c7f0465db0d31198a48bb62d4a3ced84fe8d1b259db0c711a76c5a9449db0d071c76c7c1c51db0a6b1876c5dac41db091b1fb6c7e1c5edb093b1bb6c5bec4edb09ad1db6c36b456db30f519b6c5b3446db3e411eb6c7d2454d92d6d958a85c1a6adb0a6b12b6c5dac72db091b14b6c7e1c62db093b10b6c5bec7cdb0c931736c26b46cdb0dad1336c234c74db30f51536c5ce413c9326d846e889b613aa3c6d85ea8b1b619820c949a36c5ce41a05246d8bd68e1b61ac6286d85318c1b61cc6206d86918feb616862fad8ba18ecd26f5b0911072849eb63dba17ec9dd6c5a94575b17ad19d6c358c475b17391ed6c8f545b5b22ad1ad6c5fb44b5b09fd1cd6c340c535b0d0718d6c7c1c435b0a6b1f56c5dac5d5b0d5b1b56c7e1c4d5b16fb1d56c20e4555b0c931956c234c135922ad8b8a8f2b616062cad9aea85cd2695b08011256c2ccc715b0bf31456c2f2c615b282d1056cc9d47e5b08191796c7fa46e5b0a29109649cb610023b2d8f398acb612e6332d9be688cb67b9a3d2d87198b4b62e66352d8bee894b61452392d84f98a4b61666312d8ff4884b61ad21f009f16c2ecc5c5b09731b16c252c4c5b21cd1d16c7c44545b0bb31916c382c445b0a8b1e16c252c585b0dab1a16ccc54485b26b51c16c2c945199282d85d68c0b617e6202d85e58ff3664ea2fcd9caa835b26f9b0bad13e6c25cc779b3dcd15e6c5ccc679b0e2911e6c2f2c1ad93dcd8f398b73612e635cd8719897362e6639cd84f98a736179631cd993a82062439b08711f66c2ffc5d9b17ff1b66c7ffc4d9b33151d66c5bc4559b0c911966c5f846e1922cd85358f3363f0e2ccd85fe8324a699b091105ec49336451a0d629c66c2284119128cd84388c33612c620cd85ff8fd362ffe2f4d8fff8dd3618ca274d84e28ed363d8a2b4d84f18cd362de2234d8f888f53618a22d4d87288d5361732254d85ba8e53611fa1ed894a6c31246629314d8b52885362f8e3e4d86e28a0325c9b2d15062c4d93618e2264d8b528e936145a2a4d86528c9364892224d841c8f13613221f089626c2004689b0861167a491361802384d8bd68a136199a304d8581881361a0e3f8d85838be3614d6378d84b589e3613f63b8d85f58ae363f76338d84a388e36531a3d8d8bf68b6362dd2358d8620896361582398d86e0822d2531b16a518c6c5eb4431b0b911f46c7aa45d1b1e9d1b46c26744d1b0ca91d46c214c551b08b51946c30941c21228d84d68f2361b5a2c8d87168d236145a248d86668e2365dea0c929446c2ffc611b17ff1046c7ffc7e1b0db31786c392c6e1b0b7504a849c3616d63b0d858d8ac3615f63d809986c358c461b0d071e86c5c1c5a1b1f071a86c82044a1b0a6b1c86c2dac521b176b1886c279c421b1f871f06c2e1c5c1b16fb1b06c398c4c1b0a631d06c26b4541b0dad1906c2d4c441b0b9306494f0367bea16a49606c5c1c681b20811206c2dac701b0b871afa4a0361802300d8638880362d4a3ff585ff8bfd619c237f58b7089fd63ece3bf58be38afd63e7233f5858188fd662ea1f589efac7ce416052df599ba85bea6beb17ad12fac358c73eb168314fac398c1bfd31f58bd6887d61ac63ef584be8300a5deb0c711b7ac7e1c4deb0e471d7ac29ac55eb08eb197ac23ec45eb1f1b1eba4f3d6159a1f08967ac2e843e0134f58fa4893d611a638f59f208a3d62d9a0c92987ac31c441eb0d631fbac7e4c5eeb1f891bbac324c4eeb092d1f204edd66faa2b75849d8cdd62ed623758f8382c0a7aeb1f0916bac2b341b5935758fc3895d614d60d069cbac5d6452eb0b0318bac256c42eb096b05834f9d61b5a2e75867d8d9d612d626758fdd87cd274eb0b6b1b9a4a9d616d60aba993ac2eb444eb17dd1e3ac30f41ad92c7584008d1d610e2247584b18e1d63ffe287584e58c1d61796207587198fed62e662fb58b458ded62e9627b586d58eed64d6a2bb584268ced6149a23b584078f6d617ea2db58ffa8d6d61c7a25b5861e8e6d612820b1494dacee541b5531b58f85886d61c660b0a9f5ac2eb45d6b0bdd1b5ac20f41ad926b5912a8258a756b0a6b0fc34aad614d632b584fd85fb2456b08011e5ac2eb4596b0bdd1a5ac20f4496b17a11c5ac3184516b0d6d185ac7c04416b1fcb1f9ac2acc1965) (ReplayFast.packedGroup 6 0x1f0711a9c2dac7aa7098116a9c29ac6aa7176b12a9c7cec72a70abb14a9c2fec62a71f8710a9c5bec7ca717ed1729c324c6ca709ad1329c5c5474a70a2d1529c395413a9325384748894e13fa3c5394298b14e3e3234538bcd8914e16d638538b838280a50a70e591829c280c40a717d91fc9c341c5f270a6b06ad4de4e175a279385428ee4e1b1a2b9394c98ce4e75c6239399498f64e11aa2d93868e891f26b27169512c9c7c343ea9399384428bc4a53270bad18c9c3634432732131f49c35b45d271e951b49c7d544d270d8b1d49c9e7417152a9384e18278a652709ab1149c36ac79270bab1649c38cc692717331249c2acc71270db31449c2ccc61270d731b1a4824e12460c929f89c7b142de12f1390098dc4e2e1a27138f7a8e08a762708011589c2eb466270b331189c2fcc7a270b8b1689c7fa46a2708191289cf84c72270d6d1489c91546227171d1089c388416a93e1384008b84e3d2a361386b48984e16aa3a1386a087c0254273fed05d64c84e1396221385e58f04e3f962c1387198d04e2e66241385598e04e1b66281384b98c04e196636349009c7ffc7fc727e317f1ca78c15bd37e38fc18368a4fc71fbd12f14ef8e2e3a0d6c95f1c200467c70bad11f1c29a47bc70c6916f1c35b46bc70b290f804978e3dea39e385c68de0a53c71fff18f1c8d8c43c732751f71c272c5dc70e331b71c297c4dc71fb31a314eb8e11562ae393ce82aaa65c71fff1171c297c79c734631671c59cc69c720e31271c2acc71c71ed31471c5e0c61c71eab06d14838e12c63f638fd98bd8e2ce63763871989d8e15663b6384d58ad8e3d563363935a8f88a46c70bad1eb1c7ffc5ac70a5f1ab1cd18c4ac71fb31cb1c29cc52c7167318b1c38cc42c708b31f31c2acc5cc709cb1b31c26ac4cc717f31d31c7aac54c726b51931c7fa444c709a31e31c368c58c70a5d19ca4d18e722a24638b9885ec270c708b31431c5fcc3fd13063935a8268a40c70bad1fd1c22ac5f4716ab1bd1c38cc4f4708b31dd1c272c574717f317e64ce8e194a16a491d1c2eb47b47096316d1c27cc6b4717f312d1c38cc734708b314d1c272c634709ab10d1c5aac7d470d6d1751c9ad46d4709e31351c2e0c1b453aa384818aa8e1a0e32a3853588a8e13f620409e51c371413c92ca3917685fb2694717ad1251c7af47147173d0bf64a28e2d4a30a394408828e11723f2384fd8bc8e17f63723853589c8e16d63b23851d8ac8e11f63323858d88c8e188e3d2390218b48e135a352386d68948e61ea392394218279252470bfd04814c48e2ffa09029091c29ac12353e2384f18b88e1b8609a29b11c21c44c47272d1d11cd2b4544716f11911c5ccc44470bd11e11c7b14584717e11a11c5dcc3d11242384b58251a70470c711411c5a9460470d631011c7ffc7f87378317e1c37746f870c7d13e1c26f47787204115e1c7ef4678717f711e1c27ec7b870bfb16e1c5fec6b870adf12e1c34e473870a6b14e1c2dac6387176b10e1c32147d870adb1761c5f6c6d870a3b1361c23ec758708871561c2c6c65870c471161c336c798737ed1661c810c698709ad1261c36b471870bcd1461cc3d46187174d1061ca10c7e8709e517a1cd90c6e870c9313a1c24b476870a2d15a1cf90466870c5f11a1c297c7a87088916a1c36246a8708c312a1c2234728722bd14a1c5a146287174f10a1c290c7c8708311721ca9f43f6136438fff8990e15263a438b668a90e7c82324386248890e1c5a3c43862f8b10e14be344384468910e5eba38439d3e8e45250870c711821cd3d41ac520438b528fe0e19922f8385648f9026f0716a513c1c7ffc7707388315c1c24146707341d11c1c33247b070ac916c1c2b946b073e4112c1c246c73070b1b14c1c221463070a8510c1c2c147d071f051741c29ac6d070b6b1341c5fdc75070adf1541c38bc6507174f1141c366c790708bb1641c361c69070d6b1241c8cf448d938839d818a20e2d4a308386648820e15923f0385728bc0e7c823703848d89c0e14d627349d81c5a94560717ad1981c7ffc4607341d1e81c7d945a070e651a81c2d944a0721351c81ca4d452070b6b1881c35ac420708db1f01c7b6c5c071fdb1b01c2cec4c071f3b1d01c2aec54070bfb1901c2a1c44070b871e01cb77458070b9d1a01c2db44807243d1c01c317c50073e3d1801c8cf4400717f71ffec8bf45ffb0adf1bfec2e144ffb0b031dfec300457fb17ad19fec358c47fb0d071efec7c1c5bfb0a6b1afec5dac4bfb1f871cfec5bec53fb09ad18fec36b443fb26fd1f7ec2e4c5dfb08631b7ec2b7444d926fd86b18ebf619262afd8b618cbf616a60862917ec328c79fb0c01167ec5eb469fb38fd127ecc9b41a0538fd8fff8a3f61a0e30fd8583883f63e0e3f7d85358bdf612d6377d8bb589df612363b7d8bbd8adf62df6337d84d688df61b5a3d7d85e68b5f62e9a357d9c3e895f61526397d8b668a5f67c82317d84c6885f618923e7d852f8b9f65eba367d9c8a899f6187a3a7d84218a9f63f66327d8b39889f61c663c7d85598b1f61356347d8f55891f64d6a0da29c3ec31c450fb16a5183ec2eb440fb1fff1fdec230c5f7b0dcd1bdec26344f7b08891ddec3624577b0a5f19dec8af4477b1f791edec5a145b7b174f1adec20c44b7b0a431cdec7ec4537b1fb318dec21cc437b0e331f5ec34cc5d7b090b1b5ec272c4d7b170b1d5ec2ae4557b0d6d195ec34a43f7122bd84388f2f63ffe2cbd87178d2f63d7224bd8fc28e2f6196228bd8bbc8c2f62f6220bd84148fcf63f662f3d9ee68dcf61c66273d8b788ecf63ee62b3d84488ccf6124a0948919ec30047a7b17ad169ecdea46a7b17d5129ec2f54727b1edd149ec3154627b0899109ec370418813e3d86008b8f63ffe363d869c898f62fee3a3d84748a8f66f52323d8bea888f611323c3d85ea8b0f61b82343d862a83102487b0d631c1ec7bf4507b0d03181ec341c407b1f071feec29ac5fbb176b1beec246c4fbb1f871deec5bec57bb09ad19eec36b447bb0e2d1eeec28b471e9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ccb1c054ee6e711617f695cdc5bd467372081068148e6e2ffe3d9b8fff8b66e10fe359b8b3f8966e18ce399b85338a66e1cae319b84ab8866e3f6e3e9b86b78ba6e3e3e369b869f89a6e1abe3a9b95558aa6e7016329b8bff88a6e141e3c9b869c8b26e4d56349b86838926e2e0e389b85358a26e16d6309b86358826e12363f1b862d8bc6e1ab6371b8fc389c6e15763b1b85c38ac6e7756331b84bf88c6e190a3d1b9a8d8b46e1342272a9a8dc21c44a370c711c8dc5a9452370963188dc358c423717ff1f0dc2bd45c37272b1b0dc27f44c373a6b1d0dc324c54370c53190dcadac44370dc51e0dc7f1458370acf1a0dc7c2448370c491c0dc9bac50373275180dc272c40370bcb1ff5c5f2c5fd70e331bf5c5ccc4fd708b31df5c7ecc57d70b0b19f5c322c47d709731ef5c36ac5bd70d0b1af5c5bc44bd726b51cf5c278c53d70dd118f5c319443d71f831f75c26c45dd717b91b75c23e4157126eb86008ebae2f5a2aeb94758cbae532a22eb856e8f3ae2dba2ceb84ea8d3ae187224eb8f8a8e3ae12420c409475c31c461d717ff1075c5d247ed70c3917b5c5f7c6ed7086913b5c5a3476d723a30ff44adae2ffe336b86c788dae13323d6b9a568b5ae2e66356b8545895ae1b56396b841c8a5ae2fb2316b935a885ae12223e6b8f748b9ae18ca366b998a899ae124a172e9d35c31c454d716a51935c5ffc44d708251e35c309458d70d8f1a35c266448d71f091c35cd2b450d70c491835c5ccc40d72c1d198a4feae2f5a2fab86968deae532a27ab8b6e888c277570d6315d5c398c67570a6311d5c5e4c41253dab84428b6ae762635ab8b99896ae176639ab84b98afb2535716a518d5c5ffc43570e291f55c34a45d570d8f1b55c3714159d26ab857a88bb275570c4706494aaae4a5632ab9b6988aae18023cab86838b2ae160e34ab8b83892ae14d638ab84b58a2ae16d630ab8635882ae2d363f2b855d8bcae7656372b846089cae15ea232a9d95c5a94565717a91995c37141751232b86008f4ae2faa2d2b85ea8d4ae3e2a343c9295c5eb472570af51495cc404625729351095cbf2c7c5737a91715c32646c570abb1315c337474e93a2b8bff8a8ae1272322b99298363a445717ed1e15c9c0c13f52c2b8bd68d0ae1ac6242b96798e0ae1cc6282b85318c0ae2f26202b8fae8ff2e1246218a97e5cdea46f97230b15e049f2e2dea3bcb909a8af2e16d633cb85fd8eeb2479709391ee5cc94c2f8d2dcb85d68d72e3f6625cb84398e72e18e629cb87198c72e1a6621cb8b998fb2e13962ecb8b858db2e7c5a26cb86b68eb2e629a2acb84218cb2e104e22cb8418821e279970c011665c31c4699717ad1265c7ffc71970d511465c2b44619716d11065c7d1c7e9717e717a5c7c5c6e97169713a5c365c76970c5715a5c5d5c66971ed711a5c275c7a9709f116a5c5bd46a97293512a5cdf4c7297213514a5c2dac62970bdb10a5c2aec7c970bfb1725c2a1c6c970b871325cca2c74972e8b1525c5fb464970b9d1e254892e11d20c989e25c5e5c58970c8d1a25cc12c48970bd71c25c398c50970a790b614c12e175a204b85428fe2e68c62f8b8fd98de2e2ce6278b87198ee2e15662b8b84e58ce2e1356238b8f558f62e1ada2d8b935a8d62e1086258b8b518e62e3d86298b84118c62e100a0d1690c5c324c7d17357506814ba2e1952368b8b5489a2e144a3a8b85818aa2e42ea0c3a9945c5eb4451709a11e45c3264591717d51a45c2f544917099d13d64e22e3ffe288b90458c22e19be28d29045c5bd47e17340b1785c9cd46e170a6b1385c31ac761729351585c32646617390b1185c30047a170bd51685c5f546a1716a11285c7c541881390b989a82aea52170c011885c24e44217084f1f05cf0345c1708a91b05c341c4c1717071d05c29ac54170b6b1905c31ac4417179b1e05c310458171f69064c4d02e6f52240b9381831aa70170c711405c5eb460170d631005c5ffc7fe71fff17f9cc3cc6fe7168313f9c260c77e716e715f9c275c67e70be311f9c79fc7be70cdf16f9c5bd46be728f312f9cdea473e70d6114f9c31ac63e70a6b10f9c206c7de70adb1779c20ec6de708fb1379c341c75e70dad1579cf03465e71f891179c289479e70c3105bc4b3ce626a0b869a79c35d449e726931c79cc84c5ce528f3949a82a6261e717ff1079c7ffc7ee73bd317b9ca9cc6ee70a6713b9c255c76e7367306af4adce2f5a33738fc388dce188e3d7385358b5ce16d635738683895ce17f63973979a8340a52e70a8d18b9c2c1454312173848a823527ce70d5305314b9ce7d6a37929b39c2bd44ce731011d39ca4d44b892a7386008c9ce18e222738bd68f1ce3ffe2c7392598d1ce1b02247386708e1ce3dc228738b538c1ce1902207386f88fece2dea2fb3949a8dece426a27b39be98eece3e322bb385b58cece143623b3846d8f6ce3db62db385fd8d6ce150e25b385818e6ce160e29b399868c6ce12d621b386518face18762eb385128dace455a26b386188eace2fda2ab384618cace16f222b3857487ae2796726931659c35d46967169506aa492ce180238b386388a2ce51a630b38b7a882ce426a3f3385b58bcce708237338f6d89cce150e3b3385c38acce19a233338b6888cce15023d3384f88b4ce6fa635338581894ce1ac6393385c88a4ce1a0e31338583884ce3e0e3e3385358b8ce12d636338bb5898ce13763a338fc38a8ce17d63233861d888ce2df63c3386498b0ce1c2234338512890ce135a383385168a0ce16a6303385bc880ce186a3fd385318bf4e455a08c29be9c33344fa72df506d64ef4e2d4a2bd384128cf4e64a623d38bff8f74e3ffe2dd39d698d74e14ce25d384ab8e74e1abe29d390e98c74e604a0a0290e9c358c7da722cd1769c341c6da70af5058149b4e64263eb49d69c300455a70c711969c7ffc45a738d31e69c338459a716e11a69c5a9c49a716f51cba4e34e61a628d38f7a8d07261a70c011069c5eb47ea70d6317a9c5bd46ea73c0d13a9c84d476a7384115a9c341c66a7) (ReplayFast.packedGroup 6 0x257b1c4bcdb1c512f16a5184bc2e34412f27bb1f8bc5efc5e2f0ddf1b8bc203c4e2f0a611d8bc2a14562f2217198bcf11c462f0dc51e8bc233c5a2f0a431a8bc20c44a2f1fb11c8bc861c3fe9291784588b002622f0801108bc272c7c2f1fcb170bc38cc6c2f0ab3130bc7ecc742f0cb3150bc5ec4642f08b10f804885e1ac63c178f7e8b05e1a06341786838905e14d638178fc38a05e1a8e301786498805e145a3fe786698bf9e4baa37e78f6189f9e165e3be798b98af9e196233e78fd988f9e7b3a090c9ef3c5eb45bcf0d631af3c7ffc4bcf21c71cf3c2d7c53cf08df18f3c2a9c43cf09971f73c32dc5dcf1faf1b73c207c4dcf23671d73c317c55cf1efd1973c23d445cf0d031e73c341c59cf1f071a73c29ac49cf176b1c73c246c51cf09bb1873c31ec41cf1f871fb3c351c5ecf16fb1bb3c20d44ecf333b1db3c324c56cf0a2d19b3cc8c419a5236792b38f59e1a722d6785308d59e110a201292b3c21c472cf16a514b3c2eb462cf096310b3c7ffc7ccf17f71733ce71c6ccf2dc71333c2e3474cf0adf1533c297c64cf0a851133ca29c78cf32e31633cd18c68cf1fb31233c21cc70cf0c731433c59cc60cf0e331033c34cc7f4f173317d3c2acc6f4f1e7313d3c242c774f09cb15d3c26ac674f170b11d3c7eac7b4f0a8b16d3c7aac6b4f0d6d12d3c9ad4734f084314d3c3874634f081d10d3c31947d4f16a31753c394c6d4f08231353c278c754f0e2f1553c2ae4654f0d931153c2ba4794f0bb91653c7d34694f31a91253c5d3c714f23c70b784a29e100230a78b528829e175a3f2784b18bc9e17fe37278fff89c9e3f423b2786d08ac9e3e023327851988c9e16663d278f998b49e61aa352787198949e2e66392784598a49e1616312786458849e18563e2784558b89e2f56362786d58989e1a163a27869e8a89e4d6a322784218889e1c3a3c27840e8b09e18ca34278b518909e1ca6382784118a09e13c6302787178809e15723fc786c98bf1e15d237c785dc89f1e3e9a3bc798d48af1e2e9e33c7934088f1e178a3dc786248f9025b8f1fff1ae3c39844b8f3947052f4e71e3ffe29c7849c8c71e64a6168e90e3c5bd47d8f257b1763cb31c6d8f0d631363c31ac758f0d6b1563c29ac658f0b6b1163c341c798f0c471d6a4b31e18e234c786b18931e6c0e38c78f7e8a31e1a0630c786838831e3e0e3f4785358bd1e2ed63747848d89d1e1ab63b478fc38ad1e2df63347864988d1e145a3d4792248b51e7f561f089aa3c29841bed2547858e82062728f0bad14a3c35d45d75314785d68851e1aea3e4799098b91e4d26364786b68991e542621729d23c290c548f08311923c7ec4448f35c50bdc4f11e18e22c478bd68d11e1ac6244791768e11e13fa284786838c11e14d620478bf58fe1e18b62f8786ad8de1e3f0e278786a38ee1e13322b8786498ce1e107223879c8e8f61e2fb22d878ba48d61e2dba0cd292c3c290c730f083114c3c2034630f1fb110c3c7d2c7d0f0d3304394ba1e1002368785d689a1e16023a8784738aa1e3dce3287844288a1e506a3c8786d98b21e1766348787198921e2e66388784e58a21e1356308785558821e1ada3f07993a8bc1e4d6a370784218368a4e0f16b71d83c2214560f17e91983c27cc460f17f31e83c38cc5a0f08b31a83c79cc4a0f0a731c83c5ec4520f1fb11883c5cc4420f0bd10b784f81e162a2e07846682fd26c0f22ed1303c358c740f0d071503c2c1c640f0a6b1103c25ac780f17eb1603c246c680f0c5b1203c356c700f09bb1403c7e1c600f0d471003c30ec7ff71fbb17fdc30d46ff70c9313fdc5bf477f733fb15fdcbdec51f533fb863888fee2d4a3dfb8bd68b7ee3f8a35fb8f84897ee125a39fb86698a7ee2dba32fa98fdc7ecc43f716731f7dc38cc5df70ab31b7dc272c4df709ab1d7dc7aac55f7327518314cbee180222fb8bec8f3ee18722cfb8b488d3ee1ab224fb86208e3ee3e2a1734947dc31c461f70999107dc28947ef71ef11c8e4bdee18e2377b8b5289dee2f5a3b7b85e28adee1b8a337b8f8488dee13323d7b84968b5ee19a6357b8b6e85f624af70c011cbdc5a9452f70d6318bdc2e4442f708251f3dc7e4c5cf70c251b3dc2c0c4cf70d071d3dc2c1c54f71f07193dc29ac44f7096b1e3dc5dac58f7091b1a3dc26ec48f70beb1c3dc7eec50f716fb183dcccec40f70c351fddc8f545f770d351bddc5b041c2127bb86008eeee2f5a2bbb9b398ceee578223bb9bd48f6ee2dd22dbb866e8d6ee3dba25bb86208e6ee1a0629bb86e08c6ee2e0e21bb953a837527d7732bb06aa4baee642636bb934989aee79663abb8b4a8aaee1ada32bb850e87d52457722ed1e5dc27f4597708e91a5dc341c497734311c5dca50451770a6b062d4c2ee100220bb84388fcee19222f3b8b6c8dcee18a2273b8f6c8ecee18d22b3b85928b0d266770c71119dc5a947a770d63169dc7e4c6a770c25129dc7ab472770e2d0f844a4ee1ac6313b8649884ee145a3e3b84918a6525c771fff1b1dc8e6c4c773c3b1d1dce0ec54770d67191dc5d5c4477325b05af4f0ee3ffe2c3b8fd38d0ee18ae243b992d8397a70770c01141dc31c460771fff101dcaf6c7fb70ce117edc2b846fb716e113edc7b8477b727cb0b534af6e55b633db9aed88f6e2fce3ddb8f8b8b76e3dae3cda9aedc7ffc4bb729db1cedcc96c196d29db8fff8c76e4db621db9e6d8fb6e11be2edb8b7a8db6e41020b02936dc7ffc75b7325b0fd74ab6e3ffe32db8b4b88b6e64b6081e9e6dc300459b70c711a6dc7ffc49b7225b1c6dca96c51b70d51186dc2b4441b716d11fadc7d1c5eb70d971badc5bd44eb72c2b1dadc84d456b70bd719adc2dac46b70bdb1eadc5e5c5ab7088d18254d56e1ac6255b8f7e8e56e1a06295b86838c56e3e0e215b85358f96e2ed62e5b8fc38d96e2df6265b86498e96e145a09ac952dca34c64b709fd15cd4896e13423c5b97cd8b16e14c2345b8fff8916e7736385b8b7a8a16e761a305b85b58816e1ad63f9b855d89caa5f370a611bcdc305c4f37)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x261f8fa98340a743f0801150fc3004643f0c71110fc258c783f0d63160fc3384683f1ee1120fc279c703f0da7140fc8f54603f22ad100fc7e847fdf0da117f7c2a146fdf2b7313f7c7c0477df0c9315f7c28cc67df0b3311f7c314c7bdf0e3316f7c5ccc6bdf08ab12f7c36ac73df26b514f7c278c63df178310f7c5a8c7ddf08231777c5da4144d36ef860089bbe18e23aef8b528abbe2f5a32ef86b188bbe118a3cef8bb28b3be14ca34ef9107893be6ade38ef96b78a3be19c230ef8f70883be47aa3f6f91568bdbe2fda376f84fd89dbe17f63b6f85358adbe16d6336f868388dbe188e3d6f96668340a5adf257b18374d5be1002256f85d68e5be12c6296f85ff8c5be3e06216f84418f9be3f5a2e6f86368d9be14c2266f85c68e9be3f422a6f86d08c9be13fe226f8f808f1be150a2c6f85198d1be1c66246f86158e1be1156286f869e87a8a60df27af0581481be18023faf86ea8bebe1caa37af85508e3324f5f17ad1dd7c358c575f0d0719d7c5c1c475f0a6b1ed7c2dac5b5f0c6b1ad7c27ec4b5f1f871cd7c2aec535f17ed18d7c324c435f1fed1f57c314c795d2eaf86388dabe2f5a26af854c8eabe5d162aaf84ce8cabe3f1222af85c4822d2795f0b8d1657c5c54695f0dd51257ce8bc715f30af1457c29843e1d30af8530882be10023f2f84b18bcbe17fe372f8ffb89cbe3f423b2f86d08acbe150a332f8f8088cbe61aa3d2f85198b4be1666352f8719894be2e66392f86158a4be1156312f86d5884be1a7a3e2f935a8b8be13c6362f8be1898be2f0616a29d17c3004545f2bc11917cd9cc445f1ea91e17c5a8418812c2f8bd68d0be1a0e242f85838e0be14d6282f84b58c0be13b6202f84fd8ff3e180e2fcf98258df3e2fda27cf8be18ef3e2e2a2bcf8b518cf3e1b0623cf85218f73e1b3a2dcf8b548385a6b9f0d7512e7cc84c739f2a131ed54a73e2e2a09d498e7c933c439f32cf1f67cdb3c5d9f1ef51d674db3e2e0626cf84df8833a759f1fff1567cf33c4d1d32cf858f88b3e173e20ce9e67cdb6c599f1f3f1a67c7dfc6a9d24cf8fff8e33e3f5e28cf8fb78c33e13de2eda9067c30047e9f17ad17a7c7ffc6e9f354f13a7c2054769f0c1515a7c307c669f16f511a7c84d47a9f0b6b16a7c2aec13a9354f8f7a8953e2f5a394f86b18a53e3ffe314f9f478853e6b1e3e4f8f418b93e1306364f84898993e19be3a4f9c878a93e491e324f86428893e16063c4f86388b13e1a0e344f8f838913e14d6384f8bb58a13e1236304f84ed8813e2df63f8f86d68be3e135a378f8fc489e3e3e123b8f85a48ae3e1c7e338f840288e3e68c63d8f8b578b63e104631fa9ac7c31c44b1f17ad1cc7c358c531f218f18c7ca23c6db5218f8fff89a3a7d1f1fff1747cca3c6d1f3a8f1347c5d7c68393a8f9b6d8aa3e191a083e9947c358c451f1fff1e47c244c591f0cdf1a47c2634491f2c0d05814e23e1aea2e929447c25f4611f0d7d1047cc7d47e1f0d071787c7c1c6e1f0a6b1387c5dac761f091b1587c356c661f16fb1187c36b47a1f09ad1687c7e246a1f1f091287c5d241071390f9c4585c3a521f0c711887c358c421f17ff1f07c7ffc5c1f094d1b07c35344c1f0b3f1d07c257c541f16f51907cb7d43d59220f86388f03e2f5a2c0f86b18d03e2ffe240f8fff8e03e3eda280f84768c03e19da200f85768ffde173a2ff785b68dfde73ee27f784a68efde1a9a2bf7859f8cfde12be23f78b7a8f7de3d5a2df78b7d8d7de2ed625f78f8388bb273ef17ff14fbc7ffc63ef2e3b10fbc5c347def3e37177bc21fc6def167f137bc319c75ef0a67157bc395c65ef0957117bc7edc79ef0d6f167bc7c7c69ef0d3f127bc357c71ef20f7147bc34e461ef3a2b0507483de175a3f778bff8bdde6a6e377798db89dde7b6e3b77857a8adde526a33779b6388dde2fbe3d7793dd8b5de141e35778442895de68c639778fd98a5de14e631778719885de11663e7784e58b9de2fe6367786b6899de53563a778bf48a9de10d23277963b889de14d63c77868388bb258ef0c711a3bc358c48ef0d5b1c3bc7dec50ef0e07183bc7e1c40ef0d471fdbc324c5f6f16fd1bdbc248c4f6f0cd31ddbc2774576f1f9519dbc2cb4476f1749061c4f6de15ea2db784fe8d6de1a0625b78b838e6de16d629b786bd85e32636f16a510dbc358c7d6f17ff175bc20946d6f1793135bc5f14756f0acf155bc2bd4656f2cf3115bca4d4796f0b03165bc341c696f0a6b125bc31ac716f091b145bc316c616f0d5b105bc9eec7e6f0999179bc283c6e6f1705139bcccdc766f097f159bc27f474d533378bd688cde18c63d378b6e8b4de3eba17d89a9bc2bd44a6f29351c9bc5ffc526f0a61189bc283c426f310113dd4f8de18022e3786388d8de3ffe2637992b8e8de2ec22a3786708c8de3dc2223784638f0de2d8e2c3786938d0de114e24378b538e0de3f4e283786b38c0de15ce20378b7a8ff5e526a2fd791ea8df5e62ae27d78f538ef5e5bae2bd792eb8cf5e134223d785308f75e44960dc696ebc34e46baf23cb06e34975e175a39d794ab8a75e171a31d784f38875e1b4e3ed785428bb5e68c636d78fd989b5e10e63ad78b398ab5e1c6632d7869988b5e15663cd78ff98b35e121634d784e58935e135638d784058a35e2e1630d78f558835e1ada3f57935a8bd5e108637578b5189d5e1b463b5784118ad5e1c3a3357840e88d5e15723d5796e58b55e177235578f4c8955e104e3957842c8c53252af394706d34c55e1ac621578f7e8f95e1a062e5786838d95e14d62657863d8e95e3f0e2a5795a88dd0264af0c01112bc31c478af1fff162bcba5c68af0d51122bc2b4470af16d1142bc7d1c60af17e7102bc7c5c7f2f169717cbc365c6f2f0c5713cbc5d5c772f1ed715cbc5bd4672f293511cbc865c7b2f0b8d16cbc2f5c6b2f179712cbc8bb4732f304b14cbc341c632f0a6b04ed4865e14c23e97915d8305a5d2f08711b4bc258c4d2f1fff1d4bcf79c552f084d194bc3134452f0a4d1e4bc397c592f16f51a4bca4d4492f) (ReplayFast.packedGroup 6 0x7bc18f8096f0615266bc1841192f06196273c1849994f06166663c18f9990f061a667dc18b999770611666dc18445937061b5675c186859570613c665c1865c917061a4a16f8bce0c2004b38341c134e0c2abc93831fa138e0c3684a3830a3f30e0d0d043e0141c184009fb063f425ec186d09bb063e024ec185199db061c6656c18fd999b06dd0246c185219eb0610025ac184389ab06175a4ac184b19cb0617fe52c18bff98b063ffe42c18fd09f3061b425cc184189b3063e024cc185199d306166654c18719993062e6644c185859e3062e9658c185659a306185648c184559c3061b5650c1935a983062d4640c186d19fd063f3a5f41869e9bd06143a4f41870e9dd06181a5741843c99d06132647418b4482332f68308012da0c209cd6830a2725a0c7e84e6830da129a0c7c04c6830da721a0c28ccfa8308312ea0c32c466c16d418b8a9350619520d9cbaa0c2004aa830bad32a0c258c8a830bff3ca0c7ffcb2831fa134a0c368492831f0138a0c28cca283093330a0c2ccc82831f333f20c38ccbc830d333720c5ccc9c8308b33b20c7eccac830b0b3320c322c8c830c2b3d20c22acb48317ab3520c23cc94830a4b3920c2caca48309733120c212c84830dab3e20c342cb8831fd53620dba04988378413a20c7c0ca88308833220c7eb488830c6d14375e1064e066840ac20c208c54a9684184b1921061ac67041848d9410613f660418fc39010619267f81862997e0613c66f81b74093e064d6a7781a34095e061c72678184d291e06174a7b81842896e063f226b81843892e06175a73818bd694e0617fe63818bc190e062d467d8186d1976063d866d818fce936061a7a7581867e956063fda6581840e916062fda798186c9966062dfa69818fa692606532a71818b7894606179a618185169060612927e8184da97a061662092eb740c24fc9d031eaf3b40c5f3cad030cb13340c20c417614681935a9ea062f065a8184389aa0618e24a8185d69ca062f5a528185ff98a062d46428186d19f2063d865c818fce9b2061a7a4c818ff69d2061c3a54818bf6992062dfa448194ca9e206125a58818f849a206111248818b789c206fe0250818b6298206149e4081841187d3afe030c652f80c2494de030ab92780c2ee4149d7701840095c062d4a670185d691c0675fe7b01853096c06101e6b01858792c061cc27301b90094c06171a63018f8790c063fee7d018fd0974061b426d0186e1934062da675018f8095406472a6501851991406126679018f9996406196669018719924061a6671018459944061566610184559040611167e018685978063f966e018b51938061486760184219580615ee6601865c918061ada7a018b429680618ba6a018b7b928061a4a0af8b900c2004a40316a53100c2eb484030b8d3e00c7c3cb8031ff73600c7e8498030da13a00c82bca8031f013200c210c88030a333c00c2cccb0031f333400cc35490030e333800c5ccca00308b33000c387480030b0b1fffc22ac5fff0dab1bffc342c4fff26b51dffc5a8c57ff082319ffc2ae447ff16f71effc5a145bff0af71affc20c43f7125ff84388e7fe12c629ff91bf8c7fe188a21ff86938fbfe166e2eff86d78dbfe526a26ff957f8ebfe14c21ef6957fcc40465ff0a99117fc326479ff244d167fc2c0c69ff0d07127fcc3fc71ff0a6b147fc246c4d3d30ff8b52883fe2f5a3f7f86838bdfe160e377f999f89dfe14d63b7f84b58adfe14ca337f91078b2fa46ff207f1adf4f5fe19c22d7f8f7088f526aff0c0112bfc31c472ff16a514bfc5eb462ff0dc710bfc33dc7cff1fd7173fc95ec6cff09e5133fc214c74ff08a5153fc7c2464ff0a11113fc212478ff08d9163fc22d468ff09c1123fc7a7470ff16790bd44a1fe556a0d06983fc7da464a9207f8fd38fefe176e2fbf858f8defe526a27bf85308eefe677e080e95dfcdc0c4d3d33bf8bd688efe62023dbf9d8f8b6fe4f76222a9adfc30044b7f17ad1cdfcfafc537f2abf18dfc2f24437f0a611c9a4fafe18022ebf8bd68dafe102a26bf860a8cc7a757f0ccd1f1a4aafe526a32bf87308e2fa457f16a51e5fca67c1ac52cbf84fd8d2fe3f7624bf975785fb2717f17ad145fcdbbc617f263f105fc2b9c7e7f3c2b179fc29846e7f0b0f139fcc404767f3b1f159fc9eec2fd9333f8b5288cfe1ac63d3f86838b4fe3e0e353f8535894fe2ed6393f8fc38a4fe1276313f8649884fe13ca3e3f85528b8fe3ea6363f84698bf424c7f0b8d1d1fc8a7c547f223f191fc29841b8d223f86388f0fe2d4a2c3f8bd68d0fe1ac6243f9e158e0fe6e06283f934f8c0fe69be203f8bf68ff7e2e2a2fdf85818df7e1a0e27df85838ef7e2e0e2bdf8f838cf7e14d623df84b58f77e16d62ddf8bb58d77e137625df8fc38e77e3f7629df855d8c77e127621df8b7d8fb7e1baa2edf84f28db7e45be26df86668eb7e159a2adf86498cb7e154a1f08916fc34d479bf1ead166fc2ed4186934df84008937e12c638df85ff8a37e173a30df85308837e3fee3f5f8f878bd7e74be375f8fd089d7e1b423b5f85428ad7e1526335f8f8088d7e61aa3d5f85198b57e1666355f87198957e2e66395f86158a57e1156315f86d58857e1a7a3e5f935a8b97e13c6365f84218997e1b8616a29d2fc200454bf16a5192fc358c44bf0bff1e2fc7fdc58bf1f0f1a2fc7e8448bf0da11c2fc2a1450bf1f01182fcc35440bf0a331fcfc2ccc5f3f0e331bcfc5ccc4f3f0c2b1dcfc22ac573f0dab19cfc34f4473f26b51ecfc210c5b3f16a31acfc208c4b3f16f71ccfc8bb4533f0d0718cfc7c1c433f0a6b1f4fc5dac5d3f1f871b4fc24ec7069269f86388ea7e2d4a2a9f86648ca7e15921f08914fc5a94793f17ad164fcc404693f0c99124fc2a64713f3a1f144fc9134613f27bb104fcec7c7e3f17ed178fcf47c6e3f0cc9138fc32b458893b1f9d178ac7e2e2a331f98dd82c0a463f2a750b834f47e2d4a2d1f8bd68d47e1ac6251f95b98e47e2fda291f86498c47e13f6211f85358f87e14762e1f86838d87e13ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71d185ed94746150e61d18461907462f2e7ed184c697b4668c66ed186bc93b463f6676d18b3995b461c2e66d1871991b4615667ad1852196b4613966ad184d592b463d5672d1935a94b46b9c262d18b5190b463d867cd1841197346180a0d16b668c358c99a353913a68c5bf4a9a3092325c8593461ac644d1b0689e346192658d18b7e9a3461a0648d186839c34614d650d184ed8f56ac1a308472068c25acfea30ddb1ead57d462d4a6f518bd693d461ac6775186f195d4615266751866691d466fa67b51858196d4612ca6b518bb292d4611ca7351868394d46160e63518b8390d463e0e7d5185359754612d66d5185b5935462ed6755184ed95546137665518fbd9154613f679518b4d965463f76695184a3925461576715185c3945462df661518429905462d5a7e5186c1979468f226e518bf693946173a76518f9695946175a66518bd69194617fe7a518fff969463f2a6a518bcb9294613aa725186469494660966251870a9094617ae7c5185a19714614c66c51870b931462dba74518f82951463e3264519a3191146105278518fd4961463f66685184399214614e6705186cc941461c66605186999014611667f9184e597e4610566f91871593e461456779186b695e462efa6791859e87c728f2317ad3dc8c5a74b72329cf35c8cb37c1a694b9186819ce465ada0a62a9c8c324cc72327030fc350e461bfa7d9185168eaa2bb230d6336c8ca56c16054d9186009d64618e255918b5299646a922459184829e64611ca59918bc29a6463d0a499186c29c6466db651918670986463dc2419186939fa46114e5e918fd39ba4615ce4e9184f39da46144e5691841399a467cea46918ba69ea46131a5a9185219aa4610624a9192cc9ca463f625291841198a463f6642918b399f2461c665c9185599b24613564c918f559d2464d6a16a2aa48c3004c92317ad2248cb4d4f12348912c48c2054d1230c1511a752246ce227091909a9424616d6609185fd902466db67f11860097c4618e26f11867093c4615c277118b7095c463dc23bacb388c30048e230c713d88c5a94b62317ad3588c358c962309653988caefca6230ce13188c2b84862316e13e88c7b84ba2323d53688c8ab49a232f6f3a88c23a4aa2322ed3288c341c8a230a6b3c88c356c17b15911989a827aad2230a651107524461002711185d69444613426111a808904461bca7e1185f2978462fca6e118ff293846114e76118b4b95846116e6611949a91846577e7a119b6d968462e1a6a119aa39284662027211b108948467b7e17acb108c5a94842317853e08c7a14b8230d853608c7e7c98230c2f3a08c353ca8230a1f3208c290c882308313c08c208cb0230cb13408c203490230d0d3808cf6742e9550118600980462d4a4011a4309ff863f025fe184209bf863e2e4fe1862b9df863dae57e1949a99f86f1c247e18b869ef86bbc25be185f49af86dbc24be184829cf862f0a53e186c298f8617ae43e1870b9f7861cc246c0aef0c2984182d6de1854c93786193275e1841495786100265e18bd6917863f4279e186d0967863e0269e185c692786146671e1859994786196661e185eb907862f2e7ee1871997b862e666ee1855993b86150a76e1858595b86115666e186d591b863f967ae1935a96b86b9c26ae1911592b862d5272e1865494b861c2e62e1850b90b86198a7ce1852188b2ab9c30bad3670c2e7499c30ae93a70c35b4a9c30d173270c210c89c308230b515e3862d4a58e1b5b09a38611ca48e185309c386182e50e1854c98386160640e186839fd862e0e5f6185359bd8616d64f6184fd9dd861576328aabb0c5eb4cec31edd23b0c3374f6c30bd52db0c8c7c1a056b61840092d862d4a736185d694d862f5a636184b190d861ac67d619be997586426a6d6185b5935861576756185fd9558614c265618730915863f42796186d096586182e69618f80925864e6a716185ea945862faa616185199058616667e6186599798614d66e618b8a939861c6676618b9995986156666618fc3919862fda7a618fd9969861b566a618fe5929861926726185ce949863dba62618629909861ada7c61864c971862f2e6c6184f193186120a74618bc2951863d0a646186c291186191a7861872196186dd026861bd608385a90c345213830d3e84a0c36fa12ad05818610e2406184b19fe863ffe5fa1872687f52df430c8d06d353e86f74277a1aad095e861a4e67a18fd391e8614c24da0bdd0c3004b74317ad35d0c205497430ca739d0c5f54a74308bb31d0c2aec87430a6b3ed0c2dacbb43091b36d0c9a7c76194da1b2d09d6861b8e55a195df8db6acb4316a522d0dd284f3430cc92cd0c2b24d34308e524d0cb4d4e3430c7128d0ca4d4c3430c9920d0d7a84fd4337030f8457a8618026ea1863893a862f5a76a186b195a8619c266a18f7091a8615ce7aa191ea96a86455a6aa195b992a86192672a1a65094a8613ce62a195e290a861ac67ca18683972861b0e6ca19f398340a99430ca31d0f5d286180254a18638992862d4a44a18bd69e286426a58a1949a9a28616d648a18f4d9c286157650a185fd98286a64240a19b6d9fc8619c25f218f709bc8619024f2191569dc8617aa57218bf699c863dba4721864c9ec8611325b2185b29ac861b0a4b2194069cc861b321fa8a990c3004c64317ad2190c2f24fa4317c9044c574861b466d2185d69348612c675218bc195486108665219549835b28a4316a53c90c5c34b24325ff3490c241492430e653890ddc04a2430be93090c3614824317853f10c7a14bc435c213710c39849c4308713b10d4884ac430a713310c35c48c430e4f3d10c7f3cb4431fa13510c368494432c013910df50418dd5221b81098886173e422185a79f0868d82085eae10c21c4d84316712610c2dc4e8430b2f2a10c233cc8431fa12210c3684f0432c012c10c38ccd0430ddf2410c7eccad01702184009408612c66021bda090086f3827fc186e797f06186e6fc1852793f062f9e77c18fd095f061b4267c1baa091f063e9e) (ReplayFast.packedGroup 6 0x68c9b2a492326192670c98666943264af660c98f569032610a67f49856197d26d6926f49871693d263e127749b3a495d261b0a27bab3a4c33dc8e93357f3da4c2844b6930c79046c5ad2618024b4986389cd26186a53498f9698d26757e43498ba49f52616925d498f6a9b5263e2a4d49866a9d5261882554984f487a82ca930d6322a4c378cf29316fd2ca4d0524d2930c3524a4de124e293080f28a4c37dcc2931ef73b245052618e27e498516979263f2a6e49922493926789a1e74bb24c5a94ac9378493324c2c3c8c930cf73d24c7fdcb4930ca53524d6e24949334633924ccfeca4931ec33124c5c8c84931fb33e24c2794b89316f73624c38cc98931f853a24c32c4a893090b3224c7c2c889309b91d0c5e1262d4a584993dd9a1266f524849873298122e09316732824cd1242d4560498600901261ac67f899e2397e2611d26f89adc493e2618727789844c95e2616a66789845491e265fa27b898b4883102b7130c7135c4c5a9497130ca539c4cf11ca71352893e8458e26ba4209a2a1c4c28443e697d898fcf976264b0e0d4eb6c4c7ecc9b133d9d06865d6263ce6558984b9996261ae6458987199e6262e66598985599a6261156498985e59c626175651899f5a891f2c3131769064c506261bfa7e89851697a261a066e89863a93a261a0e76898535831eaad130cb13344c7ecc8d1335c10b7c5ea2618025a89a5849aa262d224a8984649ca2619420c38a944c22b4c513092d2144c7cd4f9130a110f845722670c616aab644cc4d41af54c8984559d2262d5654898719992261166448984e59e2262f1658899f5a87d52d1130aa52584522261bfa708985169f422a1131fb33044c29cc81130e333f84c22ccbe130a333784c272c9e1317f33b84ca84cae1308193384caf8c3fd14709869c8b4d2f61332132d84ce51cd6132a131c4752c2618e273099b8194c263e12630996fa89122861331fb18b95f4261a065d0992ba8a652da130d29040c5342643d20c00ba84c3004aa1317ad3284c20548a130a151d5f5e4261802590986389a4262d4a490986b19c42617225109bf5898426d7e2410986f19f826199a5e099be99b82616064e0986649d826159256098bb2998261a0e460985839e8262e0e5a098f839a82614d64a0984b59c82616d652098bb5988261236420984dd9f0263ef65c0984fd9b0263f764c0984a39d02613d65409855d990262df6440984299e0262d5a5809b7f89a0263e12480984209c0261502500984c09802616c24009bbf89ffc617aa5ff18fca87cb2dfe30c0127f8cf5fc18e177f1860095fc618e267f18bd691fc63e127bf1a3c896fc63f0217ecb5f8c5a9497e3717139f8c2414a7e308e531f8c399487e321353ef8c2dacbbe309eb36f8c2f6c9be30abb3af8c2fecabe30a8732f8c2e1c8be354f13cf8d2bc4b3e346f134f8db3c493e317ad38f8c2bb4a3e3355b30f8d5bc483e36ef13f78c7e9cbde30ae72d785bbc66db64ef1862b9dbc63dae58f0ab78c229ccde316971b6d51bc61a4e7af18f8b8933ab5e36cf13578cd56ca5e14af1860b9cbc61b8e36daa978c5eb4c5e36cf12178c2bb4f9e37f112e78d63c46db56cf1a1d8933c63d8e74f18ff38db6aa9e30c013278c5eb489e308153c78c305413a958f186009a3c618e248f18bd69c3c6108250f18568983c62da240f185409fdc613025f71bed89bdc616da4f718bcb9ddc6788e577186b199dc6781a477186839edc63e0e5b7185359adc62ed64b718fc39cdc62df65371864998dc6135a437185a99f5c6b2e25d7185eb9b5c6111a4d7185c89d5c616c255719a31995c6aec2457198fd9e5c61c0a63b0acb8c5a94d2e30b8524b8c5b0c10c571718600945c62f5a6171ac48905c6dce27e718f63979c63fce55a0b738d64449ce343b13b38db344ace34c713338dc2448ce30c013d38c31c4b4e316a53538c2e4494e309653938caefca4e30ae13138c5b8484e30c813e38c7a04b8e30b613638d5d84aa214c7186009d1c618e254718568991c62da244718f8b9e1c62d2e5871862b9a1c63dae487185409c1c613025071860b981c617ae407186429fec62f5a5fb185c89bec6426a4fb185b59dec617b657b1855d99ec616c247b18bcb9eec6131a5bb185ea9aec6aec24bb19a319cec615ba53b1be688c7eac7630823068b50ec6626a7db18600976c62f5a6db185c8936c63e7675b1855d956c617f665b19b81916c62fda79b18b8a966c6539e69b18bea926c6164271b1a618946c616c261b18640906c61502269ebf58c3004bd630c713758c2fa49d634d913b58c7e04ad6308413358c33448d630ad13d58c5b44b5630a093558c7c5c956316973958c315ca5631ed73158c2a04856309813e58c27c4b9631ff13658ca4d4996317ad3a58c358ca96309553258d7d4489634fd13c58dd0c4b1636d313458dccc4916317ed3858c2c0ca1630d073058c5c1c81630a6b3f98c2dacbe63173b3798c7e1c9e630abb3b98c2e1cae630c933398ca73c8e630a633d98c2d4cb6630d533598c395496630cb51d545ccc61ac6533184fd98cc617f6433185359f4c616d65d31a1508eaaada6317ad2698c358cea632f6f2a98c5a94ca630d632298c2e44f2630b032c98c341cd2630b072498c5c1ce2630a6b2898c25acc2630b6b2098c5cecfc6309bb2f18c7e1cdc630beb2718c5b6cec630c072b18c321ccc630abb2318c324cf46329cf2d18d30c4d46317652518df0c4e4630e112918c8ab4c4630c352118c32d487217c31b6a0970c619526c318f3c8330a98635d91072a5d0c62d4a54318bd6990c62f0a443186c29e0c6426a583185b59a0c61576483185fd9c0c6140e50318543980c62fda403186619ff462e2a5fd186ce9bf461a3217d4a7e8c5a94efa317ad2be8c2e74cfa30b6d23e8d3744f7a309052de8c5e14d7a31e8525e8c3614e7a30bd729e8c345cc7a30e1721e8c5e5cfba3098d2ee8cd18cdba30a432948537462d4a75d1b6689574617ae65d1854291746c9a279d1853296746426a69d185b5927463db6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3323acc2accf6b3090b2dacc272cd6b309ab25acc5c2ce6b31eab29acc2ae4c6b30d6d21acc9ad4fab37c192eacc370cdab309e326acc2e0ceab30da32aacc30f4cab30e1d16ff515662d4a79598ffb9656613fa69599176925662e4a71598f74945661a0e61598f839056614d67e598bb59796618b66e5986ad93966127676598bec9596613326659a62c919663e9e7a5984189696614866a598fd8929663f6672598b39949661c66625985599096613967c5984d5971663d566c59993a891f298b316a53a2cc5a14794554598438991662d4a445984b19e166188a585985229a1661c8a485986379c1662fde5059a8cc981663f9e40599d239fe661c9e5f998b429be662d4a4f9991769de662e4a57998f8399e66441e47998bb59ee66127609e4adccc21c4d73316a525ccc258ce733310129cccdea4c73327bb21ccc2414fb330e652eccc2d94db330d8526ccc7a14eb3353e92accd5fa4cb334c1922ccdfa64f3330a452cccc3914d3330c6f24ccc7f3ce33317ef28cccc5ccc3330cb120ccc208ccd117e9986b197a66a6326e99b44c93a66dd027699863995a662e66669985d991a6613fa7a99917696a6611d26a999a1892a661a0e7299858394a6618726299853590a6612d67c9984889726612366c9984dd932663f0e74998fdd9526618a26499861a9126613c2789991ea96266f0920c92b44cc2eb491334519384cc7d3ca1330a43304cc20c481331fb13f8cc7eccbe331673378cc38cc9e330ab33b8cc352cae3309cb338cc26ac8e331eab3d8cc27d4b6330d6d358cc9ad496330da3398cc28744b0d531985d698c6612c643198f819f46615065d19851f9b4661b9e4d19bcf49d46668c655198418994663d4a2246a28cc2eb4f23309632c8ccd18cd2331fb3248cc21cce2331673288cc38ccc2330d33208cc2accfc33090b2f0cc272cdc3309ab270cc5c2cec331eab2b0cc35b4cc3326b5230cdf064f43308232d0cc370cd4330ab9250cc293ce43309e3290cc290cc4330831210cc5b142f717c1985d69706613466c19860e85a8a98330d633a0cc7bf4a8330d03320ccd92488330d073c0cc2c1cb0331707340cc29ac9033096b380cc2daca0331f87300cc321c803309473ff4c2aecbfd30ac337f4d6fa49fd30c933bf4c333410a557e9840099fa6175a47e985f29efa63fca7d88adf4c28b4d7d31f9525f4d0624e7d329790f5654fa610e263e984b190fa6109a7de98526977a61bbe6de98bdf937a6165e75e98467957a662e665e98418917a614863916bcf4c2eb4b3d3096334f4c220c93d30a8338f4c28fca3d30aaf30f4d5a2468c541e9935a9fba61c6609aaaf74c3004ddd30c712774c5a94edd30bad2b74c258ccdd30d632374c2b44f5d316d12d74c7c5cd5d316972574c315ce5d31ed72974c5e5cc5d30bd72174c2a14f9d334632e74c7eccd9d316732674c38cce9d30ab32a74c272cc9d309ab2274c7aacf1d30d6d2c74c9ad4d1d308432474c5a8ce1d30da32874c7b0cc1d308232074c370cfed30c3d2fb4c345cded309e327b4c305ceed31e852bb4c2ba4ced30a9323b4c3014f6d309db2db4c376cd6d30a6b25b4c25ace6d30d0729b4c211c75a96369860090da618e27d698b52975a6175a6d698bd6935a612727569869c955a610ca656984d2915a6174a79698fd2965a6eb526969b3d4925a69b5271698568945a62da261698f8b905a62d2e7e69862b979a63dae6e698bcb939a6182e7669850b959a617ae66699a31919a6781a7a698fd9969a62ce66a698683929a6160e72698719949a6156662698535909a612d67c6984e5971a63d566c6984ed931a613f674698603951a6ff5264698bf6911a6173a7869ae70961a61ada68698421921a62d4670698411941a61a2e60698b92901a63d0a17f8bfd4c2eb4bf531fed37d4db5049f530d6d3bd4c360caf5317c30b5159ea6180247a986389eea62d4a5ba98bd69aea619c24ba98f709cea62f8e53a9940698ea6455a43a99e069f6a616ca5da985329b6a65bae287ea6d4d1724915175a98600956a62d4a65a98bd6916a612c679a986b1966a61bca69a9840a926a6142a71a986d7946a6163e61a985cf906a6ea127ea9842f97aa6151e6ea9870f93aa6781a76a99a3195aa61a0e66a9858391aa63f667aa98b3996aa614d66aa984b592aa61c6672a9855994aa63f0e62a98fdd90aa613567ca98f55972a619266ca9869a932a618a674a985fe952a6194a64a98456912a613c678a9be84962a62f0668a98f6185a8a91530c713854c5a94a15317ad3054c358c815329353f94caefcbe5363913794de0a49e530c933b94c314cae530b033394c341c8e530b073d94c5c1cb6531f073594c29ac9653096b3994c2daca653176b3194c31ac8653091b3e94c326cba53173b3694c26ec9a5309fb3a94c5a1caa531fbb3294c2aec8a5316fb3c94c5fb4b2531fed3494c5c54925346293894cdea4a25330ff3094c375482530e653f14c7a14bc5322df3714c7c8c9c530acd3b14c22b4ac5348893314c81bc3e11462985d69e8a612c65a2984079a8a6161e4a298ffb9c8a63e1e522986fb988a63dee42299a319f0a63f665c298b399b0a61c664c2985599d0a61396542984d5990a63d5644299717835b2f0530c712c14c5eb4d0530ccd2414c2c0ce0530d072814c2c1cc05317072014c7c1cff930a6b2fe4c25acdf930b6b27e4c5dacef930c6b2be4c246ccf9309bb23e4c27ecf7931fbb2de4c2aecd79316fb25e4c5fb4e7931ead29e4c5c54c79308b521e4c34d4fb9322df2ee4c30d4db930dd526e4c38b4eb9337a92ae4c7c24cb930a11067b5172618e279c98b52967262f5a69c986b19272619da71c985b69472645da61c9949a90726577e7ec9868397b26160e6ec98b8393b263e0e76c9853595b2612d666c985b591b262ed67ac9863596b262dd66ac9848d92b261ab672c984dd94b2618f662c98fbd90b263f0e7cc986a39732611366cc98b4d9332612b674c98fdd95326190e64c984a3913263fb678c9849d963262df6) (ReplayFast.packedGroup 6 0x178330a2c35b4828b09cb3f22c2f2cbc8b0e333722c5ccc9c8b0c8b3b22c2b2cac8b08ab3322c36ac8c8b08cd3d22c9ad4b48b09e33522c5a24948b09a33922c394c18c95245a622989162fe6424591d19f11611665c458b699b1162d560da2a622c2004e88b1fe92a22c2064c88b40452222c38ccf08b0a332c22c5bccd08b09cb2422d0414e08b2be32822c2da4c08b0c210bd85011610027f85843897e162ffe6f858fff93e161b667785856595e161156678586d191e164d6a7b858f6996e161b566b85846692e162e667385854494e1648aa6385841083142870b0bad3ec2d4614bb0b5b0536c2c9ad49b0b16d33ac2c26acab0b0dab32c2c8e8c8b0b0e333cc2c5cccb30b081934c2c5d2c930b0bcb38c2cef8c17e95185840098616175a418584b19fa1610865e8585219ba162f064e8586b69da161396568585e599a163f96468587199ea162e665a8585599aa161b664a8586799ca1613e65285864598a162e96428584559f2161b565c8586599b2163fd24c85840c9d2164d6a548584f1992168a0a448584d19e2161ca6588585009a2161042488586329c2162e5250858bcc83142c10b08712042c258cfe0b084d2f82c3134de0b0a4d2782c2e9cee0b173f2b82c7afcce0b16712382c2dc4f60b1f633b0256c16175a6b0586d192c1611567305865594c162d566305871990c161a667d0584599741613966d058fa5934162fe6750586b69541617ea65058b8e820628a0b08013c82d2414b20b1f013482c39042fe9490584009c416175a510586a0984162e3a28b4a082c2eb4fc0b0a332f02c272cdc0b433906b65381614867e38bb02c2eb4ac0b6ef93302c210c8c0b0a433d02dc7e4b40b0d6d3502cc9d4940b54053902c25a4a40b1fe93102c27cc840b17f33e02c38ccb80b08b33602cfa54980b0a733a02c7f443f615405a5fc990161c66440584659e016800a0ddeac02de424d00b20412402c2fece00b37812802c2dacc00b0b1b134f50016175a7ff98be197fe6121a6ff9845893fe6141a77f9960095fe61cba67f98fe891fe63fd27bf98fd896fe62fe66bf98459829ca97f3080139fcc2eb4a7f31fb331fcc27cc87f317b13efcc7ec4bbf31fe936fcc7f449bf30a5d3afcc3974abf30d6932fcc7c048bf309333cfcc34ccb3f317b334fcc332c93f30a0d0b585c7e6139651f98719987e63f6641f98fd89fbe63fa25ef9988b8377addf31fff277cd0be4edf30c3d2b7ccc9d4cdf30e3d237cc272cf5f30e332d7cc7eccd5f3168b257cc5d2ce5f31fb1297cc2fd4c5f31fd1058a50be6e6f27cf98597973e6a9f26cf98fe1933e612d274f9ae449f8e2a9f36d39327cdf8e489f350f93c7cc38ccb1f31fb3347cc27cc91f317b1387cc33e43fd150f985d6983e6146640f984e59fde61ada5f79a19c9bde61be64f798bf99dde61a665779845999de63e96477985399ede63fea5b798bd89ade63fa24b798f988b002e6f31f7929bcd05e4c6f3527921bcc2064faf309f32ebcc37ccdaf317f326bcc38cceaf30d332abcc22cccaf3172b22bcc7d2cf2f30a732cbcc5aacd2f31ff524bcc5ec4e2f37e3928bcc7f44c2f329170711505e6175a7e79bd3c979e61c666e798465939e61bbe76798be1959e6141a6679bf1c919e61cba5c88bd3cc2eb4b4f309f3353cc22ac94f31fe9393cc2974fc71527985d6989e6ff724279ac3c9f1e61ada5c798b8e9b1e617ea4c798ba59d1e63e9654798719991e61a6644798b959e1e619564078ac3cc272cd0f30dcb243cc38cce0f30d33283cc22acc0f31f2b203cc388cfc717fb985d697ee68f726fb986b693ee6139677b9988b95ee61c6667b98fe88f7628f730bad3ddcc5c74b7730b2935dcc2fd49773174b39dcc7d2ca7730e3331dcc34cc87732c013edcc21ccbb7308b10bd85b6e62d4a4db985d69d6e6a8b255b9a71c996e63f3e45b98f879e6e6127e59b984ff9a6e668c649b98fd99c6e610e651b98639986e614e641b987199fae61a665eb98b999bae611664eb985199dae63ce656b9848599ae6139646b98b599eae62e165ab98fa59aae62d964ab985459cae62fe652b986b698ae6fa7242b9b45c9f2e63d5e5cb9855c9b2e6a9724cb9840c9d2e61a5258b8aa5cc5a94c9730bad225cc3874f17335ff2c5cd4b642f9d68b98400922e610e270b985d6942e612c660b98bff902e63ffe7f39a19c97ce61c3a6f39850e93ce62fd27739873495ce63e0267398fe891ce616827b39860696ce615126b398b7892ce6119a7339849294ce62d26633984c9831928673513904005f4e6175a5d39860e8951ada730801269cc2eb4ea7308ab2a9cc5aacca730e33229cc22ccf2730a332c9cc272cd27317f3249cc35b4e2733275289cc7fa4c2730819209cc39a46bc57e398b51978e63d466e39963a8c9d29c7316a53b1cc2eb4ac730963331cda0e48c73096d3d1cc7c0cb4730883351cc2a0c94730a3f391ccd18ca4731673311cc2acc84731eab3e1cc5a8cb8730da5361cc5e94987379e93a1cce91ca87352d906e7590e62ffe44398fff9e0e617a258398fe88f81ad0730801241cc2eb4e07353d9281cc5f94c0731fe5201cc287cffb357e92fecdaf64dfb31fb327ecc38ccefb308cb2becd6f64cfb30c2f23ecc32c4f7b30823068656f66a5b216a4b5ecc5a9497b3317339ecd4b64185d53d9840098f6610e243d9ad6c9f766d3b25dd986979b7663fee4dd9a16c9d7662f6255d98fd8997663e6245d985989e76617a259d98fe88b202d3b30bad24eccd18ce3b31fb328ecc59ccc3b30e3320ecc2accfdb309cb2f6cc26acddb31eab276cc35b4edb326b52b6cdf064cdb30823236cc5bdcf5b332752e9056b662d4a6ad98fbc92b668ab272d9a06c94b662d0a58d8b16ccd18c85b31fb33e6cc59ccb9b331fb366cc38cc99b30ab33a6cc272ca9b309ab326cc7aac89b332753c6cc9ad4ba4158d98b529a36645da48d98b929c366df3250d98f8398366118a4798a06ccd18cfeb30bad2facc258cdeb31fb327acc21cceeb316732bacc38ccceb3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb073a2ac7c1ca8ab0a6b322ac25ac88ab176b3c2ac26ecb0ab09fb342ac7e1c90ab1fbb382ac251ca0ab093b302ac5bec80ab57453fcac5c54bf2b16a537cac358c9f2b42d93bcacd18caf2b1fb133cac20c48f2b1f4f3dcadbd14b72b0c9335cad0314972b70c539cac2794a72b1ead31cad2c24872b0dc53ecac5d34bb2b0c4936cacd88c3d1d4d9586009d6562d4a55958bd6996561ac6459585d79e6561a3e5995864f9a656f21249958b869c656afd251958581986561a0e419585839fa562e0e5e958f839ba5614d64e9584b59da5616d656958bb599a5618d64695848d9ea5619365a95862d9aa561ab64a958b9d9ca561376529584fd98a563f0e42958fdd9f256128e5c95855d9b25612764c958b7d9d256ae8a549585b6992562e2a4495b7a29e25619265895a0629a256e18a489584f29c2569612509586e2982561332409585fe9fc56f5125f159b269bc5618824f15861a9dc5640de57158ba088ab2ce2b16a5238ac2594f62b17652d8adaf94d62b77e5258add794e62b63e5298ac31c4c62b17ad218ac358cfa2b71152e8ac2534da2b0d4d268ac2d34ea2b16ad2a8ad1b94ca2b08fb228ac5becf22b0a6b2c8ac5dacd22b09fb248ac7c1c594571158638944561ac66115bc84904562e8a7e15840997856131a4e14b70ac5d0418814e1584009d85610e25615a16c998563f6246158bd89e8563da25a158fe89a85617a24a1584189c8561262521584a798856c02a421584b59f0561bb65c1585839b056781a4c1586479d0564e5a54159af6990562de24415993a9e0561662581586989a056105e48158f809c056100a50158f6188e52c02b17ad200ac5b6cffcb0c872ff2c79e4dfcb0d7927f2c7a74118577e586b195f962e2667e58f8991f9663ea7be5934f96f9642460d06b5f2c5c34e7c94be5b16c820fae7cb75e529f2df794c7cb0baf21f2c347c577d7de5a6f297796577e6de5b16c829ba9bcb62d905ef5d79613ee55e586078aefacbcb0c0122f2c5eb4f3cb0d072cf2c5c1cd3cb0a6b24f2c2dace3cb0c6b28f2c27ecc3cb179b20f2cdea4fdcb17ed2f72caf04ddcb0a992772c2e74edcb0ae92b72c5ba4cdcb26d5344c51b962e2a3e34bd72c5eb4b5cb0d633572c2ffc95cb0ded3972c2fb4a5cb16833172c7a0c85cb09833e72c344cb9cb0b133672c5b9c99cb09d73a72c27bca9cb09bf3272c304c89cb16ff3c72cdfb4b1cb2bbf3472da19491cb09053872dfd94a1cb0dff3072c2e3481cb2cf304315fd9610025f6584389bd962d4a4f65ad329dd96131a5765b6b299d962e1e4765a16c9ed963f625b658bd89ad963fa24b6585e89cd961062536585e798d962d0a43658b579f59616625d658f988b202dacb16a526b2c3614eacb0bcf2ab2c2c0ccacb0d0722b2c5c1cf2cb1f072cb2c29acd2cb0b6b24b2c5dace2cb0c6b28b2c2aecc2cb16fb20b2cdea4fccb0dad2f32c5f54dccb174d2732c3854eccb098d2b32c20c4cccb0a432332c7ec4f4cb21870606569962d4a6a658b86929961c7e72659a31949963f6662658b399099685b27c6587199719615666c658b8793196135674658f55951961b0a64658f42911964d6a786585e796196b08216aeb432c300490cb0bad3832d6094a0cb170d3032c2e3480cb0e3f3fd2c37fcbf4b0a8537d2cd18c9f4b1fb33bd2c21ccaf4b0c7333d2c59cc8f4b42d93dd2c38ccb74b0d3335d2c5ccc974b0ab339d2c5c3ca74b1e7331d2c7dcc874b1ff33ed2c242cbb4b09ab36d2c2dcc9b4b080b3ad2c5c2cab4b0e2b32d2c2ecc8b4b0a8b3cd2c252cb34b1eab34d2c9ad4934b78a538d2c3894a34b0c6530d2d3294834b084f3f52cf034bd4b0d073752c5c1c9d4b0a6b3b52c2dacad4b0c6b3352c5e6c8d4b37a93d52caf04b54b0a993552c7ca4954b08a93952c2f3ca54b0c413152c290c854b0ce93e52c5a8cb94b0da33652c7e748a314ca58b529d296198a54a5865c992962e4a44a5a8cc85abaf14b27032c52c21c4d14b0c712452c31ace14b091b2852c316cc14b0d5b2052c7decfe4b37a92f92dc494de4b16f12792c3124ee4b17312b92c7c24ce4b79252392c2664f64b5d252d92c277cd64b1f2d2592c7f34e64b08912992ceea4c64b09492192c5da4fa4b09250b575749617fe6d258bff934963ffe7525865a954962ffa652585ba914966f5a0838bc92c5a94b24b3c0d3492c7f14924b47990f835c4962d4a512585e898496a44a412584279f896781a5e258b839b8963e0e4e2585b59d8962ed656258bcd9989612764625854c9e89613ca5a2584149a8963e524a2584629c89647b20bcea912c2eb4c44b0bff2112c7ffcf84b3e2d2e12c5f84d84b1ec52612c7a64e84b1f992a12c7a24c84b0c592212c7d34f04b091d05be5609618e26825924792096150a7025bce294096781a6025b762900962e1e7fc5aee297f16135a6fc586d693f16159a77c5b5e295f163e1267c58fa491f16ed8a7bc5851d96f169b8a0e3ab5e2c246c978b0b1b39e2c29aca78b0b6b31e2c366c878b08bb3ee2c35ac5f955dc5847d9b71615f64dc585359d71616d655c58635997162f3645c5855d8bf2af38b0c712ce2c341cd38b1f0724e2c29ace38b176b28e2c246cc38b093b20e2c5becfd8b76c52f62d931413596ec5842793b16ad8a27d2bb62de3142d4956c5863899b162d4a46c58ba69eb16159a5ac584c69ab166c464ac5a16c9cb16189252c58bd898b163e1242c584989f31616625cc5868d9b3162d5e4cc584b59d3162e4a54c586ed82012c98b0dad2262c7d2479e978c598e782792b18b17ad3462c2e74918b0b6d2dcc5c316115a50c5851698316186a0d34a062c5a94fe8b0d632fa2c234cd1116f458b5293d162f8a774586668a352ae8b17ad33a2c5fb48e8b0b9d271c5ed162e2a17ecada2c5a94d68b17393c8452d1610e2734584b194d162ffe63458fff90d161ca27d4584a89751615126d458b7893516119a7545872498ce2aa8b087132a2c2eb48a8b09633ca2c5ffcb28b1fff34a2d0e14928b524538a2c210ca28b) (ReplayFast.packedGroup 6 0x4f8d85429de36a332578d9d2399e363f9e478d87279ee36db1a5b8db1c89ae369b1a4b8da0629ce367856538d864998e362fda438d85819f636de8a5d8d921182c1adb1b0b9d36dc536362d4a758d86b19563656ea658db1c89163613ca798da62c966364af6698d8447926361926718d9a56946362e66618d86059063612567e8d85fe97a362f5a6e8d85ff93a363ffe768d868195a361a0e668d858391a363e0e7a8d853596a3612d66a8d8bb592a361236728d862d94a361ab6628d84dd90a3613f67c8d8fdd972362df66c8d84cc932362fda748d8ff6952362e2a648d85be9123618b2788d84f0962362e6a688d9b26830d2911b08013846c21c4a11b0bad3046c258c811b0bff3f86c5ffcbe1b1fff3786dddd49e1b096d3b86c7c0cae1b08833386c320c8e1b0a833d86c238cb61b0b773586c37bc961b0b9f3986c36fca61b1f7f3186c7eb4861b0c6d3e86c2d8cba1b79093686c25549a1b68353a86c5c34aa1b0b0f3286c28fc8a1b63693c86c2a14b21b34633486c7ecc921b08733886c31cca21b0a733086c59cc821b0e333f06c34ccbc1b17333706c22cc9c1b0ab33b06c28ccac1b1e733306c5bcc8c1b1ff33d06c282cb41b080b3506c7a2c941b1f4b3906c5b2ca41b0e2b3106c2ecc841b094b3e06c5fccb81b1eab3606d90e4981b1ff53a06c2df4a81b16a33206c2034881b08cd3c06c3694b01b17a53406c2c54901b0a893806d4664a01b0a013006c3504801b0c513ffac2544bfeb0a5937fac5fa49feb0b753bfac5a64afeb0b6933fac2b64617547f5845287c22f7eb0823218456fd618026bf5b2fa92fd62d5273f5858194fd6160e63f58b8390fd612d67df585b5977d618366df5b00a937d62f3675f58618957d63e820a98b2fac5eb48beb17ed3cfac27ecb3eb0a6b34fac206c93eb0adb38fac221ca3eb08c330facb71483eb0aa904bc5fbd63e025ef5869885bc2ddeb16a5277ac5eb4edeb17fd2b7ac340ccdeb0d07237ac7c1cf5eb0a6b2d7ac5dacd5eb0c5b257ac356ce5eb0c7b297ac5becc5eb0999217adbdd4f9eb0c752e7ac7ab4d9eb3b49267ac2594e9eb1edd0bec553d6180264f59e06913d61a0e78f58583963d614d668f584b5923d618d670f5863d943d63f7660f58f9a903d618227f75b7ba83102beeb099d0bf65bdd62ffa4f758f48859d2eeeb08712bbac258cceeb597523bac7e34f6eb084d2dbac3134d6eb0a4d25bac2edce6eb096f29bac247cc6eb0b1f21bac7cfcfaeb16712ebac2dc4daeb1f6326bade424eaeb68352abac5c34caeb080f22bad8da4f2eb08853b02565d6180269758bd6925d6cb6a7175849c945d61a7261758432905d6134a7e7585d2979d63f4a6e75ae3a939d63dda767584f6959d663ea66758487919d62f1e7a758683969d62e0e6a758535929d616d672758635949d62f3662759bd4909d657827c75983f82a62b8eb6475363ac5ebc98eb171f3a3ade424a8eb170d3ad4591d618e2447586b19e1d68f6a587586a29a1d63e8a48758b9b9c1d6175e50758647981d613ee40759e069fed6160e5fb5a21a9bed612d64fb58b869ded612b657b5b2f299ed619520b58a3dac31c4f76b0d632ddad1c24d76b75b525dac2534e76b0b4d29dac347cc76b0c0f21dac263cfb6b46e52edacf034db6b443526dac5c34cbc975b5bc84956d62e1a4da8b2dac2a148b6b5eb53cdac5cdcb36b08b734dac5edc936b167738dade424a36b170d30dac7adc836b34633f5ad0b645a695eb586009bad62f5a4eb5af1a9dad61bca56b5840a99ad6142a46b58bd79ead62e3e5ab58b4f9aad62d024ab5ba849cad6f21252b58b8698ad61c3e42b59a319f2d63f665cb584399b2d62ce64cb587199d2d61a6654b58559992d6121644b584e59e2d6135658b58b859a2d63f5648b58f559c2d64d6a50b58581982d62d4a40b585d69fcd612c65f3586b19bcd617224f3586839dcd6160e5735853599cd612d64735848d9ecd63f0e5b3585f59acd63f764b35934f9ccd619265335862998cd613c643358bc19f4d61b465d358b519b4d63f3a4d3584119d4d61ada5535855c994d6145e4535870e9e4d6103a5935915f9a4d66bfe493584629c4d6169e513586c9984d61b8a413585e29f8d62e9a3d34af1ad6d54dc6b7635271ac327cd06976358600958d6b06a66358677918d67e167a358b86968d616066a358683928d62e0e7235b2f2948d614d6623585b5908d62e2a7c358635970d62f366c35855d930d66f52743595e0950d61baa6435911782a62886b0d073c1ad37142e0d5835a01a9a0d6526a48359b399c0d66202503595e0980d614325210a01ac5a94ffab17ad2feac358cdfab097d27eac35f4efab17132beacc7d4cfab77e523eac341cf7ab0b072deac5c1cd7ab1f0725eade714e7ab0a6b29eac25acc7ab0b6b21eac5dacfbab170d2eeac31acdbab091b26eac356cebab095b2aeac5e6ccbab093b22eac20fcf3ab37a92ceacaf04d3ab346324eac2a64e3ab1fb328eac21ccc3ab0c7320eac20a4fdab0e332f6ac34ccddab1733276ac79ccedab090b2b6ac26accdab170b236ac2a2cf5ab26b52d6adc354d5ab0e25256ac2994e5ab0c65296ad3354c5ab178f216ac3314f9ab0cb92e6ac5da4d9ab519904575335610e274d58638953563e5264d58fac91356142278d58f67963563e1268d5856292356189216f0b86ac5a94a1ab09e5306ac231481ab0c653faaddd54beab178f37aac7ca49eab7ce10f675dd56107257558bb499d561222475584579ed56124a3314adaad9c54d6ab4d9525aacedd4e6ab290f29aadb554c6ab31f521aac243cfaab79c52eaac5c3497c96d5586b193556f21275558b8695556b8aa65558ffb9155668c679558fd9965562ce669558719925561566715584d5945563d566155935a9055616067e55868397956160e6e5585359395612d6765584fd959563f0e665584a391956ae8a7a558ff6969568c526a558629929561b8672558649949562d46625592bd90956199a7c5586c18214ab8ab0b03362ac341c98ab))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd072ccec2c1cd33b0a6b24cec25ace33b09bb28cec27ecc33b0c0720cec30d4fd3b17ed2f4ed1b94dd3b1715274ec2e4c1b39769d863895a762d4a669d86b191a763d227a9d911896a7618726a9d8fec92a763e12729d865294a7612b2629d864990a763d9a08b4be4ec5a94b93b1fc5364ec284411b14c9d8bd69d276173a549d85b6992763e7a7f1ca24ec27ccf13b17f32c4ec8e8cd13b0e33244ec22cce13b16d3284ec272cc13b09ab204ec5aacc7117f1d8b5297c761ac66f1d8bff93c7613fa771d84aa95c76b63a671d86c791c763e727b1dbe0e9c872b63b0871358ec5a94963b0d63398ec5ffca63b0b91318ec3664863b17393e8edc874ba3b1fd3368ec35949a3b0bd33a8ec274caa3b097f328ec324c8a3b37cd3c8ecd2b4b23b0847348ec291c923b1733388ec25aca23b176b308ec2ecc823b094b3f0ec7facbc3b0b5b370ec296c9c3b2b6b3b0ec2664ac3b1ec5330ec5f648c3b08393d0ed7494b43b16f1350ec27a4943b0c4906c85c876526a521dba5699072c43b0bd3210ec274c19257c1d85e99707613a66c1d8649930763f0e741d8535950761a0e0e02b20ec2eb4883b17ff3c0ec340cb03b0d07340ec2c1c903b1707380ec7c1ca03b0a6b300ec25ac803b0b6b3ff6c5dacbfdb0c6b37f6c356c9fdb09bb3bf6c31ecafdb1f7b33f6c381c8fdb1f873df6c7eecb7db0abb35f6c35ec97db093b39f6d03b4a7db16df31f6c30d487db63ad3ef6d4bb4bbdb4aed36f6c25fc9bdb456d3af6c7eccabdb087332f6c31cc8bdb0a733cf6d65b4b3db0e3334f6c34cc93db173338f6c22cca3db086930f6c28cc83db1e733f76c272cbddb16b33776c7d2c9ddb16cb3b76c2a2caddb17f33376c27748ddb0d6d3d76df4e4b5db0b233576da2e42e5d4aed8bff9cbb685b2796ca976c3004c5db0c552176c3104f9db0a412e76c7c54d9db456d2676c2004e9db1fb32a76c31ccc9db0e332276c5cccf1db0a332c76c2eccd1db1f012476c5c44e1db0c512876c27842e6960ed8ba085cd281db0d633fb6c5ffcbedb0cb537b6c7e549edb4e6d3bb6c324caedb17df33b6d8eb48edb17ff3db6dd5b4b6db097f35b6c300496db17ff39b6defd4a6db178d31b6c5cbc86db272b3eb6c2754badb172336b6c7c549adb261504ee5d5b6985a556d8434995b6b2da456d8bff9e5b668c617deacb6c2eb4d2db1fb324b6c29cce2db0e3328b6c22ccc2db09cb20b6c5fccfcdb0d6d2f36c7fa4dcdb0e1d0bf4539b618e2766d8b52959b6175a666d86b1919b617fe7a6d8bff969b63ffe6a6d86f1929b6fb5a726d84bf949b6c75a626d8bef909b668c67c6d8fd9971b610e66c6d8639931b614e6746d8719951b61a66646d8b99911b61166786d8519961b63ce6686d84e5921b62d66706d8fa5941b62d96606d85d9901b615167fad84a597eb62fe66fad86b693eb616ea77adbe9c95eb61ca267adb45c91eb612227bad8b9796eb63cea6bad84c292eb62e5a73ad8fa494eb61a9209e4b1d6c5ffc875b0c8d0bef5f6b619465dad84c69b6b6835a4dadb6569d6b62d4a55ad8bff996b685b245ad8fd89e6b62f6259ad84189a6b63fa249ad85e89c6b6159e51ada856986b62d0a172ea0d6c5a94fd5b09652f56c5e34dd5b0c012756c9caced5b09d52b56c3304cd5b0c412356c2484f55b0d21061c56ab618026aad863892ab6446272ad8fec94ab63e1262ad8f4890ab6c59a0c40be56c5b4cb95b0bc304d15b2b62d4a4cadb41682792e95b16a52a56c2314c95b0b652256c5d94d22178ad950987fa2b15b1fb13456c5ec4915b0dd13856c5f44a15b0b313056c7cc45b0140ad8fd99fcb614e65f2d87199bcb611664f2d84e59dcb62fe6572d950990412ce5b0a6104e351cb614c20e0ebd96c5c34b65b0b8d3596c375c965b08853996d0b641b61532da44687fbac65b09a12196d54b4fa5b16e92e96c3264da5b179b2696c2dacea5b17071176554b61802652d8bd6914b6cc5a792d864c964b61b36692d8bcd924b610b6712d8535944b616d6612d8475904b618d67e2d8b83978b63d766e2d8620938b61a06762d8f8a958b611ba0dd4b316c30048c5b17ad3d16c3374b45b1edd3516c340c945b0d073916c5c1ca45b0a6b3116c2dac845b0c6b3e16c2aecb85b0c413616c7c541ba94c2d86b19d0b61a06542d8683990b614d6442d87039e0b63f0e582d904982772d05b0b032416c341ce05b0b072816c29acc05b096b2016c31acff9b091b2fe6c316cdf9b0d5b27e6c7d6cef9b09bb2be6c7e1ccf9b089b23e6c5a6cf79b095b2de6c5b6cd79b1fbb25e6c321ce79b094729e6c31c4c79b16a521e6c358cfb9b27bb2ee6cce8cdb9b0c9326e6d1fd4eb9b0c012ae6c7b34cb9b62cd22e6c214cf39b0c412ce6c27f4d39b58d924e6c27a4e39b1eb928e6d5b34c39b0c3520e6c7a44fd9b1fd92f66c2664dd9b0a112766c2364ed9b387f042455b3618e266cda1c491b363e6a7acd85d496b3613126acd8f3c82b0a959b63913966db224859952cd9bd48ec7ac59b1ecd268450b362d4a7ccd84529733618e26ccd8b52933362f5a74cdbaa6953361a0664cd868391336160e78cd8b839633614d668cd84b59233616d670cd863594336123660cd84dd9033618f67f4d8fbd97d3613f66f4d844d93d363f76774d855d95d363e12674d8bf691d362e2a7b4d865296d3618026b4d86b192d361926734d8b9694d363d9a634d869a90d369a127d4d861a9753618826d4d9c349353610aa0dd4baa6c31c4aa9b17ad32a6c358c8a9b1f533ca6c324cb29b0b0334a6c341c929b170738a6c29aca29b0b6b30a6c246c829b09bb3f26c27ecbc9b0abb3726c7c249c9b17ed3b26c7b34ac9b17153326d1b948c9b0c353d26c5ed4b49b178d04ea5a93610e24a4d8bd69c93612c6524d86b198936911a424d85789f136108a5c4d86229b136148a4c4d87229d136128a544d859b99136135e444d86d79e1361cde584d8fb79a1363dde484d8bb19c136577e504dbc8498136d06a404d8b869fe363dee5f8d86379be36c6d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6683852d91a0e17767a8385d996a0e12966a838bf692a0e133272838b8a94a0eba4a6283861a90a0e2e6a7c83869a9720e2f1209ccb641c5eb4990709633a41c5ffca90763913241c2c0c89070d073c41c2c1cb1070a6b3441c25ac91070c5b3841c356ca10709bb3041c27ec81071fbb3f81c5decbe070c073781c26649e0717ed3b81c5c54ae077a033381db80c8e074c033d81c38ccb6071ff33581c272c960709ab3981c7a64a6075e033181c25fc860734ad3e81cc9d4ba0726b53681c5ccc9a071fe93a81c302caa0717f33281c22cc8a0716ab3c81c268cb2070da33481c270c92070d833881c278ca2070d9d3081c271482071e933f01c20a410b15e03b1019a80adc0716a52701c5ffcec0708692b01c25a4cc0717d92301c5c942e5d7a0385fe9680e2ffa677cb501c5fa4940717f33901c22cca4070a7322b65880e2ffe420384149f00e18525c0386ce9b00e2e860acea601c36cce80709f32a01c392cc8077bbd2201c5fa4f007082906ce5600e2d4a680384aa9200e2e72700384b19400e1ac660038bff9000eb37a7ffd86c797ff682fa6ffd8bfe93ff617fa77fd8b6f95ff683fa67fdb3be91ff61bba7bfd902096ff63f7a6bfd903192ff617f673fd84bf94ff616d663fd9a5690ff6188e7dfd8b99977f619266dfd86d5937f6152675fd935a957f613c665fd86d1917f6134679fda16c967f6aa8a69fdb690927f61b8671fd8be5947f613ea61fd845982d2a83fb08013f7ec31c4bdfb16a5377ec2eb49dfb17ad3b7ec5ffcadfb0b91337ec7f4c8dfb4c5d3d7ec25fcb5fb1f87357ec311c95fb0a47397ecd2b4a5fb0a6b317ec2dac85fb176b3e7ec5cccb9fb0deb367ec5eec99fb0bfb3a7ec2eeca9fb0bb3327ec5fb489fb0c353c7ec7fb4b1fb1715347ec5cd491fb0d35387ec35b4a1fb09e1307ec5e2481fb1fcb3fbec3144befb0e1137bec2acc9efb17113bbec2904aefb0cb30f8059df61802477d86389edf62f5a5b7d86b19adf617224b7db1c89cdf61606537d864998df61a0e437d85839f5f614d65d7d84b59b5f613764d7d84fd9d5f617d6557d8603995f6186a457d8bf69e5f6455a597da3729a5f62e2a497d8bc49c5f61726517d8708985f615820d9ca0bec2eb4fcfb17ad2f3edc6f4dcfb4c5d273ec240cecfb0d072b3ec2c1cccfb0a6b233ec25acf4fb0c5b2d3ec356cd4fb09bb253ec27ece4fb1fbb293ec5decc4fb0c07213ec2664f8fb17ed2e3ec8104d8fb1fed263ec5c54e8fb0d6d2a3ec272cc8fb0e33223ec36ccf0fb09f32c3ec392cd0fb0c2b243ec5a94e0fb0bff283edeef4c0fb0d9d203ec20a4ff7b08192fdec5fa4df7b093d27dec21a4ef7b0ca32bdec5f64cf7b0a6523dec259495997bbd863896ef61ac66bbdbede92ef6186a73bd915694ef68dca63bd8bc490ef6172609ccbedec5a94bb7b0d6336dec32d49b7b5d253adeca234ab7b0ca532dec27848b7b0c933cdec2e4c116959bda91e9a6f69d7a49bda62e9c6f63f0e51bd8623986f614d641bd85b59faf61a0e5ebd85fd9baf640820e02a75ec31c4ed7b16a52b5ec2eb4cd7b17ad235ec358cf57b09032d5ec341cd57b0b07255ec5c1ce57b0a6b295ec25acc57b0b6b215ec31acf97b091b2e5ec326cd97b099b265ec356ce97b09bb2a5ec31ecc97b09fb225ec7e1cf17b0d472c5ec256cd17b1fbb245ec2aece17b17ed285ec8104c17b1fed205ec5c54fe7b0d6d2f9ec272cde7b0e33279ec36ccee7b09f32b9edf8f4ce7b7c9d239ec7c24f67b08a52d9ed14f4d67b08d9259ec5cd4e67b1765299ec2094c67b0c35219ec324cfa7b0d2d2e9ec2644da7b2231269ec334cea7b25052a9ec2324ca7b0bf906f4514f61802793d84f0964f61822693d8628924f61882713d8488944f61872613d8b50904f61a420dd4bf1ec3004bc7b0829371ec36a49c7b17e93b1ec3104ac7b0869331edda748c7b0c353d1ec8ab4b47b09e1351ec2564947b0c51391ec24443fb1523dbb6e988f61052423d86009f0f62d4a5c3d84b19b0f61ac64c3d8bff9d0f619b2543d8bfe990f617fa443dbf6e9e0f69b3a583d86ee9a0f64082483d8fde9c0f613f6503d85fd980f63ff6403d84bf9ff7614d65fdd85b59bf7611d64fdd872d9df76188e57dd8fb599f76893a47dd86499ef763fd25bdd85499af76104a4bdd846c9cf76182253dd862098f762f8243dd922a9f7762e665ddd86d59b7764d6a4ddd84f19d776b3ba55dd845599776da7245dd87199e7762de60b68aceec368cd3bb09a324eedf2b4e3bb6d2128eec2da4c3bb0dcb20eec34cc3de57edd8b5297b762f5a6edd85e993b76df3a4c5cbb6ec5a94adbb0bad336ec5eb48dbb0bff3d6ec5ffcb5bb665d356ec5fb495bb2041396ec7fb4a5bb1715316ec35b485bb09cb3e6ec372cb9bb0bcb366ec38cc99bb0d333a6ec5ccca9bb0db3326ec27cc89bb0c2b3c6ec22acb1bb1ef3346ec36ac91bb0819386ec5fa4a1bb093d306ec21a481bb545d3faec26a4bebb0da937aec2b3c9ebb555d3baec3594aebb4c5d33aec7e1c8ebb08473daec291cb6bb0a6b35aec25ac96bb176b39aec5eeca6bb0b5b31aec2eec86bb17fd3eaec30d4babb173536aec27849abb09593aaecd33418a1555d860099576c722455d9e069e5761a0e595d85359a57618d6495d86209c5762f82515d84b1985761ac6415d866c9f97617fa5e5d85b49b97619264e5d85499d97613c6565d85e193812ccbb17ff232ec27ecf4bb0bfb2d2ec29acd4bb0b6b252ec341ce4bb0c47292ed3174c4bb3c0d212ec3774f8bb1fbd2e2ec2064d8bb449d04bf531762d4a745db10e8358aa8bb16a5322ec5eb488bb0d633c2ec272cb0bb0e33342ec27cc90bb0819382ec3774a0bb17fd302ec2ff480bb4d9d3fcec2f4cbf3b0c9337cec7e1c9f3b0c473bcec291caf3b0a6b33cec2dac8f3b176b3dcec396cb73b17bb35cec2dec973b0bfb39cec2eeca73b7c9d31cec5fb4873b0c353ecec5c54bb3b09cd069a5b676164217d4a6cec5eb4eb3b0d632aced8e44cb3b3c0d22cec324cf33b) (ReplayFast.packedGroup 6 0x7713869995c4e2e666713864591c4e18567b13844596c4e1b566b13935a92c4ef5827313862194c4e3f066313855190c4e1a7a7d1384f19744e18ba6d1386929344e15f2751386dc83192aa2775633289d31748a271f873c89c311cb2270a6b3489c2dac92270d9b3889c35aca2270bfb3f095844e64ea4113905a8b132fc270c012f09d138c2f596e13a7719384e15ea7613b4099584e12aa661384c69184ed1c67a138b529684e12c66a138bff9284e1b0a72138f429484e159e62138b979084ebec67c13ac569704e1b4a6c1386929304e3f6674138b399504e1c66641385599104e135678138f559604e6fc609e2b409c5a94902717ff3809def8ca0270e3d3009cfad480270a0f3ff1c272cbfc70d8537f1c7a149fc70e333bf1c2b3cafc7172f33f1c7ecc8fc70d8d2c565ef8e2d4a5be385d69af8e2ffe4be384c69cf8ed1c653e386c298f8e3d0a43e385679f78e2e5e5de3ac569b78e3f664de38b399d78e1c6655e385599978e1a9645e384e59e78e135659e38f559a78e4d6a49e3b0f19c78e1ada51e38fce8a952c3c70bad20f1df064fdc70a1d2f71c208cddc709f512c353b8eeac676e3a62e95b8e3f0e66e3862391b8e14d67ae385b596b8e1b366ae3868392b8e1ad672e385fd94b8e131a62e3857a90b8e99c67ce38bff9738ee8c66ce38bfe8380a99c70c013a71c5eb4a9c768e33271cdea489c72bc13c71c7da4b1c72c25054c5a38e2ffe48e385079c38e993a50e3a5e19c00ac1c716a52071c5b94fec71f653ab157d8e12c66f63ac5693d8e3f667763863995d8e2ce66763871991d8e2e667b63855996d8e13566b63854592d8e3d567363935a94d8ef95a6363863290d8e2d8a09e2beb1c90d43d715d638bd69b58e19524d63979a8380aeac716a52ab1c5ce4cac747a322b1c5ffcf2c742632cb1c283cd2c70c8524b1c5eb4e2c7095528b1c2bd4c2c7293520b1d598cfcc70b6d2f31d398cdcc70a6132115398e2ffe76638b4685f7aacc717ad3331c2c0c8cc70d073d31c29acb4c709fb3531c5fb494c70b9d3931dd2b4a4c709fd3131ce4dcc8394263ae319f18ed8c637a8ae31d318cd8c70af518805318ef0c65462ba31d9e8c2dbd54638bd69918e15ea4463949a8b6faf0c70c012c31c5eb4d0c70b6d2431dbe8ce0c70a032831c5c1cc0c70b6b2031c5e6cff470c992fd1d468c15316fa385fe93e8e2ffa77a3a6d195e8e15ea677cb3d1c398469e547a38bff9ee8e12725ba3869c9ae8e1b1e4ba3a6d18283ae7470c0129d1c27ecc7471ffb21d1c29acfb4708eb2ed1c366cdb471f6b28115368e180275a3857a9568e6ce665a398809168e526a79a384549668e6f523c0ab4d1c5a9493471fd338d1d868c8d4551a38f549008ac34717ff20d1c2bd4fd471fbd2f51d3a8cdd470a61050753a8e2d4a76a38bd695a8e117266a38bc29a08a8d471fbd25515ea8e2e723122ad51c7c44d5470b11161a52a8e2d4a72a3a45194a8e120a62a3ac5190a8e11727ca38bff9728e15ea6ca398809328e526a74a39bd49528e160a64a38f829128e2e5e78a3921a82b3ab14717ff3451c2214141d48a386009c28e2d4a50a38bd69828e1ac640a38bff9fc8e12aa5f23857a9bc8e84464f238fb29dc8e1cca572385b299c8e2f0a4723949a9ec8e141e5b23869c9ac8e16064b2386839cc8e160e53238b8398c8e14d6432384b59f48e16d65d2386359b48e13764d2384fd9d48e3f0e55238fdd9948e180e4523855d9e48e9446592385b69a48e2e2a4923b2119c48e2e1a512394e79848ec98641238bea9f88e18825e2384609b88e2e824e2386ce9d88e2e6a56238bd19988e1a864623861a9e88e176a5a2386499a88e1bfa2994a511c5eb4e44717ed2911c2e74c44709fd320e5088e2ffe7c23a2119708e141e6c23869c9308e993a74238bff9508e875a6423a5e19600a884716a53c11c5eb4b04708b93411cc404904729353811d4b345b7d5023854c9808e60fe0c98a011c7da418817fc3868a87c02bf872f9d37e1c29cc9f8740ad3be1c22ccaf871fdd33e1c25a450c547c386a18324af7873ebb05d656f0e13a216f0b5e1c29242de14bc384009cf0e180253c38b5298f0e2f5a43c38bff9f70e12aa5dc3a5c19b70e1b1e4dc38f9c9d70ecc8655c3b1c89970e160645c386839e70e160e59c385359a70e12d649c386359c70e3eb651c384ed9870e13f641c384ad9fb0e3f765ec38bbd9bb0e180e4ec38bf69db0e2e2a56c3b6a199b0e12fe46c3bc619eb0e18825ac38be09ab0e8ada4ac3b0619cb0e3f6652c3853998b0e1c6642c384599f30e14665cc38bf99b30e3e024cc38bf49d30e105254c384949700ac9870c012261db674539d78c386d49630e182268c386ce9230ef93a70c3845a9430e1a8609ccb061c5a9481870bad3fa1c5ffcbe87086937a1c25a49e870c5d3ba1c5cbcae87172533a1c26148e8773433da1c3674b687082935a1d15b496875bf9040c5cd0e1ac653438ba198d0e1a8643438b5c9f50e19265d43869187fe2da870bad26a1c5f74ea8769432aa1c7fa4ca87081922a1c2974f2870d692ca1cc7ece285694384f99250e83d24842b8a1c2004a287082930a1c367482870d833f21c7a8cbc8708ab3721c38cc9c870a333b21c7c04ac870e410fd85990e2d4a46438bd69e90e2ffe5a4385699a90e3fa64a43a62e9c90e12fe52438fc39890e188e4243b8de9f10e2fba5c4385359b10e16d64c4384039d10e17f654438bf69910e2e2a4443a4219e10e1032584384149a10e2ffa7edca421c258ce08717ff2821c27ccc08717f32021c38ccff0708b32fc1c26acdf0716ab27c1c268cef070da32bc1c270ccf070d8323c1c278cf7070d9d2dc1c7e0cd70709a9056752e0e18e273838b5294e0e2f5a63838bff90e0e1b327d83866c9760e2e726d83b6419360e3fa6758386b29560e17a66583a62e9160e12fe79838fc39660e108e698386239260e148e71839a569460e14d6618384b59060e16d67e838bb597a0e2e666e838bdd93a0e16f6768385ad95a0e17f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x410b84649f82e44625e0b8f3a9b82e15424e0b8b6e994f2ec17660b04385582e68c61fdeb305c25cc8c173f133d05c21c4b41709733505c302c5c994a0b8bdf9c82e190a6084a905d1b942fd9620bb7e18a5ca841709633e05c268cb8170da33605c370cb9e54c0b8be19d02e506a540b86d99902e1766440b87199e02e2e66580b84d59a02e15563062a405c2eb4e01709632805c5e0cc01708432005ca6d413c57ff3868397fce3e0e6ff3853593fce2ed677f3848d95fce2df65bf2b3f9c31c48fe70acd3df9ced443e115bf3934f87ab2d7e70c7125f9c5edce7e70c0929f9c5ff4574963f38b5290fceeeea7df38581977ce11ca35d0b6f9c20049be708713af9c2a14abe777b332f9dcd4c8be717b13cf9c7ec4b3e71fd134f9c2f4493e71f0138f9c2884a3e70d3130f9c5bc483e71e733f79dd624bde70e333779c37d49de70d8b0baa5dbce175a56f384b199bce2d2a46f38faa9ebce99125af386c59abce13464af386d19cbce1c6652f38be198bce1b8642f384e59f3ce13567392ae79c2e0c13c56cf3aa79933ce3fee74f385428f38aa9e716a53279c22e489e728813c79c2fecb1e70b6b3479c311c91e70a8524395c3ce2d4a50f3b2b9983ce117240f398809fdce526a5f739c859bdce577e4f73bbba9ddce120a5773873299dce6f524773b1b49edceb18a5b7393819adce18e24b73848d9cdce193653738b9d98dce1376437384fd9f5ce186a5d73b6199b5ce8dca4d738b8a9d5ce159a55738456998a2cae71ff722b9c2a14f2e734632cb9c7eccd2e70e3324b9c26ace2e726b528b9d05ccc2e70a3931b4505ce1ac67e739bf6979ce526a6e7395df939ce160676738683959cec72266738535919ce13767a7384fd969ce186a6a73b619929ce8dca72738ff6949ce199a627397ea918a284e748053e39c5a94b8e72a4135a25b1ce1a0e4c739c7f88202e8e717bb2a39c7eecc8e70a6b2239c25acf0e7091b2c39c33ecd0e7269f1980521cecb667073a9d9941ce17ee6073869c901ce131a7fb3b9a997ecefea66fb38ff493eceec6677b3851995ece166667b3865991ece1c667bb38b9996ece15666bb3845592ece1b5673b38fe59354aa76716a531d9c31f4876777753ed9de424bb671e8536d9c5c349b670a2f3ad9dcd4cab673173070f596cebd6645b3849c9e6ce1a7259b384329a6ce134a49b385d29c6ceb00a51b38b86986ceeb6a41b3863e9facee6a66b32af59d6cccdd67098d2759d6014ed6762b32b59c5a94cd6773532359dacccf5670c7d2d59da0d4d5670d852559cd18ce5671fb12959c20c43e9d62b38b5290acea1667cb3bbba972cee6a66cb3bfa9932ce68c674b38fd8952ce2f6264b38ff4912ce106278b3bb19962ce3e9e68b391ca922ce2d0a70b3867c834baa1670d633059c8104816716d53f99c27ecbe670bfb3799c29ac9e670b6b3b99c5eecae670dbb3399c30d48e670d353d99c333459995b3384c69cccad66734630ffb52cce1892391cb999c240ca6670d073199c2c1c866717073e99c7c1cba670a6b3699c25ac9a670b6b3a99c5dacaa670c6b3299c246c8a670c9b3c99c5cecb26709bb3499c27ec926716873899c351ca2671fbb3099c5e6c82670abb3f19c5becbc67269f3719c30d49c675a3319805d8ce100256338fd8998ce2f6246338fe89e8ce18421f00ad19c5a94d4670d632519c8104e46777752919c3994c4676c332119c5c54f86764332e19ceafc19256c338bd6930ce2fda7433aba2950ce173a5b98b219c3004886717ad3c19c2db4b06717153419c8ab4906770c53819d2c24a0670cd33019c81bc80671f233fe9c5d04bfa70df937e9c31049fa7092104645df4e180257d3863899f4e2f5a47d386b19ef4e19265bd386669af4e757e4bd38f569cf4e8dca53d3866a98f4e3e2a43d38f6a9f74e3e5a5dd38bf69b74e18824dd385a49d74e2e925548aae9c5ffccba7087f22e9c59fcf3a70c672ce9c395cd3a71fb724e9c35bce3a71f1f28e9c227cc3a70d3f20e9da68cfda7097f2f69d554cdda70a852769c2634eda746d32b69d8e4ccda70ddd35a951b4e2ffe7ad3869c96b4e10ca6ad3850792b4e18fa72d3bab194b4e2d4a62d385d690b4e2ffe7cd386c29734e3d0a6cd385679334e2e5e74d385219534eb15a64d38fd99134e2ce678d3b9a99634e1c6668d385599234e1a9670d384e59434e3d5660d38b519034ec3c63dc4bfa9c27ccbea717f337a9c38cc9ea708b33ba9c272caea709ab33a9c5aac9aa5475384389ed4e622e5b538b9896f0ad6a717ff25a9de5b4e6a71fb329a9c59ccc6a70e3321a9c2accfaa709cb2ea9c26acdaa71eab26a9c9ad4c71175538b48830e2aaa709a132a9c2a148aa708013ca9c5a94b2a70bad34a9c5eb492a717ff38a9dae4ca2a760e330a9d8e4c82a709393f29c34e4bca70d8f3729c283c9ca760533b29c8ad4aca70af53329d544c8ca70ce53d29c3614b4a70b033529c2b3c94a70d073929c2c1ca4a71fa13129c368484a7098d3e29c29acb8a7096b3629c7c0498a709fb3a29c301ca8a70cb33229c2acc88a71fcb3c29deb04b0a70d833429c310c90a76d413829c35b4a0a70b9d0bf65814eb7264053bab19fe4ee7465f93a62e9be4e3f0e4f93857a9de4e14d6579386cd99e4e1a0e4793864c9ee4ebac60a98adc9c3984f3256b938bff92e4e18fa6ea2b9c9c278ca7270b8306b658e4ec1c64393b7099f64e13425d93b1499b64e1cc24d938bff9d64ecb265593aa899ba8acb2717ff22c9dba8cf32708012cc9c5a94d327096324c9c5ffce3270be928c9c3614c3271e8520c9c2b3cfd27172f2f49c2634dd271fa12749c3684ed271f012b49c28cccd270b332349c38ccf52717332d49c22acd5270dab2549df2b4e52709e32949c7e0cf5816293840090a4e2d4a7c9385d69724e12c66c9385ff9324e2ffe7493915a9524ec226649385079124eaa26789386c29624e3d0a689385679224e2e5e709384c69424e3f42609386d09024e3e027f13851997c4e12666f13859993c4e1c66) (ReplayFast.packedGroup 6 0xae513865b06e17fe4c1b8fff9d06e3dea541b867a87d7ac83737ed31f55106e12c6781b84d19606ef7560da2b40dc272c90370bcb380dc38cca0371733300dc7ecc803709733ff5c5ec4bfd747530fd85bfaeb7861f00a7f5c2eb4efd71fb32bf5c59cccfd720e323f5c38ccf7d70ab32df5c7b4cd7d709cb25f5c26ace7d71eab29f5d082c1ad963eb8bfe90faeacd67debbcf5977aece5a6deba396937ae8bd675ebb2f5957ae75464910b2f5c2984102d45eb853085f5af3d708012cf5c21c4d3d716a524f5c2554e3d70b8d28f5c31f4c3d70d0320f5ca4d4fdd731012f75c341cddd70a6b2775c27ecedd74fab2b75c2414cdd70d852375c7a14f5d7656b2d75d83acd5d717012575c2d44e5d717512975c2344c5d717712175c7dc4f9d70d572e75c2b5cd9d709012675c2e5ce9d70dd72a75c245cc9d708232275c2ec4f1d71fb32c75dcd4cd1d70e332475c262ce1d708cb2875d272c1a1960eb8400903ae175a7f6bbdb597dae1cda6f6b873393dae3fbe776b8b6795dae3e5e676b8fd091dae1b4261c0bdb5c21c4b6d7491135b5c23c496d70cf139b5c239ca6d71ee731b5c269c86d70c273eb5c7f1cbad7082336b5c32c49ad70a433ab5c20c4aad7629105d8595ae1002456b85d69e5ae3d92596b84e49a5ae1b92496b8b5b9c5ae3eee516b841b985ae146e416b85219f9ae10625e6b84119b9ae19624e6b8fdc9d9ae636a1ef8ab35c2004ccd716a52335c2eb4f4d76bab2d35c7b24d4d709c92535c3724e4d70cc72935c379cc4d709372135c26dcf8d757ab2e35c2e34d8d70c7d2635c5adce8d71f772a35c340cc8d729352235cc404f0d70a852c35c341cd0d70a6b2435c27ece0d74fab2835c3614c0d71e852035c20dcff570a372fd5ce91cdf571ea528cc53eae2f5a77aba9668acfaaf57087133d5c5f5c8f570d3913835eeae1b862f18add5c9c1c10e16babab9592eae127273ab869c94eae10ca63ab84d290eae3f4a7dabb6d5976aec9160cf6b6d5ca7449b5762ab3ad5c2e34ab570c7d32d5c20048b5708713cd5dbaacb357636934d5c5c0493570b5138d5c5d44a35708d130d5c5dc483571f713f55c2b5cbd57090129e55baae2d4a4eab8f739daae134e56ab85e399aae9b4646ab86c29eaae3d0a5aab8fe39aaae184e4aab85219caae104652abb8248c5cac55716a52155c5eb4f9570e672e55c355cd9570b8f2655c240ce9570d072a55c2c1cc9570a6b2255c25acf157091b2c55c27ecd1570c072455c321ce157269f2855ca204c1570b8d2055d1724fe574da32f95de0a4de5717ed2795c3614ee570cc336a055cae175a672b84b191caecc967b2ba01596cae1cda6b2b8b3e92cae3cfa732b857194cae2dc6632b873390cae1aae7d2b8707974ae10026d2b8600934ae10e2752b8638954ae17fe652b8bff914ae3ffe792b84aa964ae171a692b863e924ae3fbe712b847f944ae1a06612b95df904ae526a7e2b9880978ae150a6e2b8683938ae6f52762b9a31958ae14d6662b8fd9918ae18e67a2b848d968ae1c666a2b8b99928ae1466722b8f39948ae1766622b84a5908ae16ea7c2b84a8970ae53a26c2b8b78930aeec16742b8444950ae1bc2642b85c7910ae3e12782b8f80960ae1c5a682b8be0920ae1882702b9db8940aea422602b84548e852805708013fe5c21c4bf9751cb37e5d732c9f9717013be5c2d44af97175133e5c23448f9717713de5c7dc4b7970ad735e5c240497971e7139e5c2e34a7970dd731e5c258c879717ff3ee5c2554bb970b9736e5c2a149b971fb13ae5c7eccab97735332e5c38cc8b97098b3ce5c232cb3971ecb34e5cfa0493970bad38e5c21742f2951cb8b529872e138e41cb863e9fb2e62025ecb9bd49bb2e171a4ecb949a9db2e134e56cb8f7399b2e150a46cb941a9eb2e17665acb8b999ab2e18e64acb98b99cb2e3f6252cb861398b2e106242cb8f429f32e486a1fc6ae65c2e34d99750cb2665c203ce9971ef72a65de32cc99750cb2265c2a143e1d78cbb8a59632ea19668cb85879232e3e1e70cbbd2595acaa19716a53065c5eb481970d633fa5cd924be970c7d37a5da0d49e970d033ba5caefcae97390b33a5ca4d48e9731013da5c3994b6971e8535a5c341c96970b0739a5d6314a69737a931a5c29ac8697096b3ea5d8e44ba9709bb36a5c27ec9a9716873aa5c7eecaa9717ed32a5c7c8c8a9717153ca5c3754b29722df34a5c33349297488906495c52e1002514b8b529852e175a414b85f29f92e3fca5e4b86fb9b92e3f3e4e4b863e9d92ed06a564b86c297622cc970be937c55192e2fba4c0abd25c3774b4970d033525caefc9497390b3925c341ca4970b073125c7c1c84970a6b3e25c25acb897176b3625c31ac9897091b3a25c316ca8970d5b3225c27ec88971f873c25c226cb0971fbb3425c5bec90970c013825c31c4a09716a53025c5eb480970d633fc5d922cbf176d0b38c55be2ec9164f8b86009de2e18e2578b8b5299e2e2f5a478b86b19ee2e66a25b8b90209ae2e1a064b8b95df9ce2e7216538b9b8198e2e1a0e438b85839f62e3e0e5d8b85359b62e12d64d8b8bb59d62e18d6558b862d9962e1ab6458b8fc39e62eda16598b844d9a62e3f76498b8b7d9c62e1332518b8f569862e6c9a418b87169fa2e19265e8b8f849ba2e184a4e8bb1669da2eb55a568b862099a2e13d2468b842a9ea2e1a425a8b8bf69aa2e2e2a0dd4a545c2eb4e51709632945c7c0cc51708832145c338cf91709ff2e45c28fcd9171ea32645cb12468c5748b84b19522e3dc64a0ab245c240c89170d073c45c2c1cb1170a6b3445c25ac9117091b3845c7e1ca117089b3045c5a6c8117095b3f85c251cbe17269f3785db42c9e170c713b85c5a94ae1717ad3385c358c8e177ff33d85c38b4b6170a2d3585c7c2496170c933985df274a6171fc53185c2844861708533e85c7a74ba1729693b665b42e2d4a4d0b86669d42e115a550bb3f99942e1322450b84529e42e1802590b8bd69a42e1936490b84cd9c42e1ab6510b863d9842e532a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dfb33fdd1b048ff709cf3dfdc3614b7f775fb35fdc332497f7269f39fdc32b4a7f7091b31fdcad5487f73d453efdcb114bbf70a6b36fdc22ec8f754dfb859c85a92ebf70bad2afdc5eb4cbf70bff22fdd5becf3f750fb2cfdc22ecd3f70abb24fdc7aece3f70a6b28fdc2dacc3f708eb20fdc246cfdf709fb2f7dc7e1cddf70e3b277dc2becedf7085b3a7d55bee175a66fb8bd691bee17fe7afb863596bee1ad66afb8fb592bee14d672fb85b594bee11d662fb86cd90bee14767cfb847d973ee16366cfb8623933ee3ff674fb854c953eec4f664fb86b6913ee173a78fb8be1963ee2fda68fb8b51923ee2d5270fb85218273aa1f70bad307dc2ffc81f7757b3fbdc27ecbef70bfb37bdc29ac9ef70b6b3bbdc366caef70a3b33bdc23ec8ef70b1b3dbdc311cb6f72bc135bdd89ec96f7086939bdc35b4a6f717c331bdc5a8c86f70a433ebdc273cbaf7243536bdc32bc9af70cb1172a5d5ee175a557b8bd6995ee17fe457ba3dd9e5ee1b36597b85cd9a5ee2f36497b85359c5ee12d6517b85b5985ee1236417b8fc39f9ee180e5e7b871d9b9ee15f64e7bb13d9d9ee1ada567b85ce999ee2f86467b8bf69e9ee2d465a7b8b8a9a9ee1b064a7b85219c9ee139e527b8b5483672c4f70c71213dc5a94f8f70bad2e3dc258cd8f70d63263dc2ffce8f708432a3ddf064c8f7081d223ddeb04f0f708232c3dc370cd0f709cf243dc32bce0f709e3283dc2a4cc0f70c93203dc7c94ff7709e52fddc2314df770bc527ddc364cef771f092bddc5d34cf77092d0f5651eee175a7bbb8bd696eee17fe71bab5ddc5a9497770bad39ddc5eb4a7770d6331ddc2ffc87770ce53eddc5b94bb7717d336ddc374c9b770c933addc7e1cab770c4732ddc29ac8b770b6b3cddc366cb37708bb34ddc35ac93770bfb38ddcaf04a3770a9930ddd5aec837717ed3f5dc2e74bd770ae9375dc35b49d770caf3b5dc208cf83156bb860099aee2e2a46bb8f549eaee785e0dd4ad5dc5a94d57717ad255dc358ce5770bff295dc7ffcc577585b215dd6cecf9770ce52e5dc5b94d9770c33265dc5f4ce9770dd32a5dc5bfcc9771f67225dc335cf17709772c5dc5bbcd177099f245dc5afce1770b7f285dc7d7cc1770d0f205dc324cfe771f872f9dc311cde770a6b279dc2dacee770d9b2b9dc22ecce770d6b239dc2fecf6777d1b17e556cee2f5a6b3b85ff92cee3ffe733bab2d94ceec276633b8b7f90cee3ece7d3b84bb974ee2dde6d3b84cf934ee2d7e753b85bf954ee3ebe653b8687914ee900a793b9d86964ee16d6693b86b5924ee1576713bbe8d944eee43617acb09dc5a9482771fff3f1dd6f6cbc77683b371dc397c9c77175f3b1dc237cac770cdf331dc2a9c8c7716a73d1dc2adcb477086f351dc307c947717f7391dc22e4a4770c7d311dce42c847729353e1dc863cb8773101361dc84d49877233d3a1dc2414a8770e65321dc2d9488770b6b3c1dc7cecb0770bfb16ee5a0ee2d4a483ba9ed9c0ee164e503b8b9b980ee2f5e403b86779ff6e17de5fdb84fb9bf6e11724fdb863e9df6e4e6a57db853599f6e18d647db84fd9ef6e72164e5aadedc5a94d7b70c0f25edc22e4e7b70c7d148754f6eeab663dba6ed90f6e2d3e7ddb8bcf9776ef7426ddba4028a9029bb716a53aedc5eb4abb746db32edd6d6c8bb70bed3cedc5c0cb3b70ce734edc26fc93b7170f38edc22e4a3b70c7d30edcbc2c83b716a53f6dc2414bdb71785376dc36149db70dff3b6dc2f3cadb70a43336dc2634f58146db8b529eb6e2f5a5adb86b19ab6e13da4adb86be9cb6e2eda52db848798b6e117242db863e9f36eec365cdb949a9b36e4e6a4cdb85839d36e2e0e54db8f839936e886a44db85359e36e12d658db85b59a36e2ed648db85b29c36e1b0a50db86359836e2d3640db84ad9fd6e15765f5b8b7d9bd6e46164f5b8bea9dd6e1b5a575b844c99d6e3e2a475b849a9ed6e3eb21fa8adadc5a94d6b7795b25add2014e6b73b0d29adc7d94c6b70b6b21adc35acfab70abb2eadd396cdab70ac726adca904a021755b8b529556e2ec2655b86e39156e1172551abcadc3004b2b717ad34add201492b73b0d38adc2daca2b70d6b30adc5e6c82b70abb3f2dd396cbcb70bc9372dca90465a94e5b8bd69d96e4082721aab2dc3004ccb70c71232dc5a94f4b70bff2d2dc7ffcd4b71f81252dc2104e4b70e09292dc2424c4b71f47212dc365cf8b70c572e2dc7d5cd8b70cd7262dc7b5ce8b709d72a2dc305cc8b708b9222dc31f4f0b7293535b05616e18e2685b8b529216e17fe705b8fff9416e3dca605b84729016e15ca7f9bb5cd97e6e1c126f9b848493e6e3e8e779b86cb95e6e3eae679b866b91e6e13ae7b9b860b96e6e18fa5010b5cdc5eb497370bff39cdc7ffca7376e9b31cdc257c8737175f3ecdc7d7cbb370cdf36cdc5a9c9b370ab73acdc21bcab370c1f32cdc5fdc8b3720433ccdca28cb3370b1b34cdcc6a49337390b38cdca4d4a3370b6b30cdd5d84833717d53f4dc2a64bd370bfb2fba5ba6e17fe4e9ba54d9da6e2f5e569b8b8f99a6e2d3e469b84cf9ea6e2f3e5a9b85fb9aa6e18fa7ba0a54dc2ffce537409b294ddf26cc5371767214dc5afcae357c9b86389726ee9366c9b8bb09326e1612551aba4dc31c4a9370d63324dd426c8937094d3c4dc3534b13717b7344dc303c913716ad384dc31f4bb89509bae8d9826e158e591aa04dc2ffcfe370b272f8dc5cdcde3716ef278dc27dcee370c7d1f8555c6e2f5a671b85ff91c6eba367b1b8b7f96c6e3ece6b1b84bb92c6e16fe731b868794c6e4d3e631ba40290c6ed78a7d1b8bde8d862ba37551b368dd646c9a371fd73a8dc31f45a69551b85b39946e2dce451b86e39e46e18fa4860ac8dc9a7cd237091b248dc2c6ce2370a6b288dc2dacc2370d07208dc2fecfc37761b2f0dd186cdc37170f270dc31f4d789761b8bd69586e1ac6661b84be8240a8c37204115df5e86e2d4a5a1b85ff9a86e10664a1b861987bfae43717d5290dc8cacf689621b865e9086e177a17ecbe0dc2aecb837) (ReplayFast.packedGroup 6 0x69e785b59279e188e71e7a62e9574aa3cf7aa30b525879e17fe41e78bff9fb9e3ffe5ee784d09bb9ead4e4ee7863f9db9e14fe56e78f3f99b9e14ce46e784ab9eb9e10ee5ae785b79ab9e113e4ae7859f9cb9eaaa60d5ea973c23a4c5cf1ffd2173c88c457497ce78bdd9739e756a7472b673c2eb499cf0a333a73c2ccca9cf0cb33273c38cc89cf17333c73c2accb1cf09f33473c22ac91cf0dab3873c7f2ca1cf1fe93073c9ad481cf09a33fb3c368cbecf0a5d37b3df4e41ad94f678b529dd9e115e57678b9299d9e2f5a476786b19ed9e12fa5b6786be9ad9eec364b6784579cd9e1a0e53678bb498d9e14d6436786ad85f62facf0da32eb3c268cdacf17c324055359e1002756785ff9559e1aea65678b4a9159eede679679f5a9659e17ba696784e59259e1b96716785e59459e3f96616787199059e1a667e678b999799e15666e6786c59399e1496766785959599e1096666786599199e1aaa7a67b0309699e1a2a6a678f809299e2e2272678b5a9499e3d6a62678be6833f284cf0cb5320d5f19e632e0d86ae33c31c4d8cf0d872633c2e1ce8cf0a6b2a33c2dacc8cf091b2233c2becf0cf09ad2c33c36b4d0cf0e2d1e7a5219e1ac6706786499419e145a2994b033c7c34f6114067860b9fe9e2e1e5fa784fb9be9e1b8e4272a7d3c9ad4883577a79c478c51aaf4f16a533d3c2ffc8f4f1fff3dd3c2684b74f56a735d3c29f4974f0d6739d3c5d5ca74f0a7731d3c23bc874f0a9f3ed3c22fcbb4f0d7f36d3c5dfc9b4f0b5f3ad3c30ccab4f16f532d3c5a948b4f0a613cd3c383cb34f08b934d3c31f4934f293538d3cc404a34f2bbf30d3cdb6c834f52113f53c5c34bd4f0b8d3753c24149d4f0d853b53c7a14c1d556a785309729acd4f16a52353c22e4f54f16f5280856a9e12366aa7858d92a9e14d672a785b594a9e1b3662a786b5890d2854f0b6b071d5f29e199a0d34ae53c31c4d94f16a52653c2ffce94f1fff2a53c2554c94f6c1b2253d6aecf14f170d2c53c2e34d14f67272453c3824e14f09092853c7d1cc14f0d972053c7d5cfe4f0cd72f93c275cde4f5de12793c30ccee4f73872b93c22e4a0216727840091c9e2d4a7b2785ff96c9e3ffe6b27afe392c9e1cbe73278baf94c9e3ebe6327846f90c9e19be7d2785539749e2d4e6d27855b9349e183e75278bfb9549e15be6527852f9149e18667927b9c39649e117269278fd09249e1b42712785429449e3e026127a3609049e14667e2784999789e16666e278f999389e19667627bbd99589e2e9e662787199189e1a667a278b999689e11666a2785599289e1b0a722784559489e1116622786d59089e1a167c278fe59709e4d6a6c27865c9309eb28e742787179509e884e6427949a890d2884f17ad3c13c31acb04f1f6b3413c29ac904f08eb3813c366ca04f1ffb3013c3264804f0a993fe3c2ba443a95fc78b529bf1ea20e4fc786199df1ee70e57c7bdc399f1e117247c7b1e39ef1ebb8e5bc78f939af1e2f5e4bc78b8f9cf1e2d3e53c78bcf94042c78f0c7121e3c3424fb8f0b093aad5771e10026dc78bd69371e1ac675c7a7239571e8b0e65c785f69171e2e0679c78b419671e3d0669c784c19271e19ce71c784df9471e1bfe61c7871f9071e3f427ec786d097b1e150a6ec7a0ed93b1e3e0276c7a36095b1e146666c7849991b1e16667ac78f9996b1e19666ac7bbd992b1e179e72c7871994b1e1a6662c78b9990b1e11667cc785599731e3f666cc784559331e111674c786d59531e1a1664c78fe59131e4d6a78c7865c9631eb28e68c78b579231e818e70c786359431e14d660c786cd98622818f0c013fa3c5a94be8f414737a3c366c9e8f0b9b3ba3c29acae8f096b33a3c276c8e8f16db3da3db51cb68f0ce935a3c3104968f0aa939a3c25e4a68f0b7931a3c2994868f1ed13ea3c2014ba8f093105d85b51e2d4a4d4786029d51e3ff2554784989951e14ca454785d89e51e3da20d78aca3c2eb4d28f082324a3c32c4e28f7c1928a3c7be4c28f0c5d06b65051e19327e47921a9791e10d26e47a3c385aba9c8f08013b23c5a94ac8f17ad3323c27b48c8f09673d23c7cfcb48f1f7f3523dd86c948f0cff3923c20fca48f0d073123c5c1c848f1fa13e23c3684b88f0a853623c29ac988f0b6b3a23c7c04a88f46c13223c31ac888f179b3c23c28ccb08f09333423c7ccc908f1ecf3823c38cca08f0d333023c22cc808f0d853fc3c22acbf0f088b37c3c342c9f0f0c993bc3c90d4af0f086933c3c22bc8f0f082326bd5ee1e2e1e5b8784879ae1e17ee4b8786e39161ae70f080129c3c3774c70f0c7d21c3c203cfb0f0b0f2ec3c271cdb0f1f0f26c3c7e84eb0f0da12ac3c2a14cb0f77b30f805161e2d4a7987a8c39661e181e698784fb9261e138e71878b9c94042a30f16a530c3c22e4830f4e873f43c2b1cbd0f17373743c5edca0214e8786389da1e2d4a56878bd699a1e1ac64687bb839ea1eea0e5a878fc69aa1e129a4a8785a69ca1e2f4e528786df98a1e2fe242878ff19f21e3f7e5c87a3729b21e150a4c87a3609d21e199e548786c29921e521e44878bb29e21e865a58878bf69a21eb7ea488784fd9c21e2ff650878ffd9821e14d640878bb59fc1e11d65f0786cd9bc1e19b64f078fb59f58aee0f0c712b83c5a94ce0f0d632383c3514f60f17452d83c249cd60f096f2583c37bce60f0bf12983c204cc60f1fef2183c2a14fa0f46c12e83c253cda0f0d852683d8cb4b7e975078b529541e90c26507949a9141e620279078f739641e150a6907a9089241e1b0a71078f429edaaa20f08013083c5a94820f0bff3f03c2bfcbc0f16ff3703c5d9c9c0f1f673b03c25dcac0f16ef3303c267c8c0f0abf3d03c5afcb40f0b7f3503c343c940f0c3f3903c7bfca40f1fa13103c3684840f0a853e03c7c04b80f0a333603c24cc980f0b333a03c7ccca80f0cb33203ddecc880f0e333c03c34ccb00f17333403c22cc900f0ab33803c3774a00f08ab3003c5eac800f088b3ffdc36acbff70d0b37fdc7f2c9ff726b53bfddaeecaff7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f785b5953de1ad664f785fd913de187e78f7ba4b963de952e68f7b40d923de6f5270f7a6459aeeaa1ef0bad307bc5eb481ef09633fbbc358cbeef0bff37bbc5ffc9eef1fff3bbbdcedcaeef0a3933bbc38e48eef09393dbbc34e4b6ef086535bbc269496ef1f8f39bbc343ca6ef095531bbc30fc86ef34633ebbc7eccbaef0c7336bbc59cc9aef73533abbc38ccaaef173332bbc2acc8aef0ddd3cbbc26ccb2ef08cb34bbc272c92ef0d2b38bbc26aca2ef086b30bbc2ecc82ef094b3f3bc7aacbcef6637373bc2dd49cef61373b3bd5edcacef0bcd333bc28b48cef08ad3d3bde1dcb4ef17ed353bc2e7494ef08e9393bc7ff4a4ef1f95313bc35b484ef0afd3e3bdf064b8ef4bb7363bc7b0c98ef09e33a3bc2774a8ef0a93323bc241c88ef399506495e1de1002587784389a1de175a48778ff69c1ded66e507786b6981de13c240778be19fede10ba5fb785289bede161a4fb785249dede3f820a90abdbd74dccf6f099123dbce714f76f0dd91dd456ede13466bb786e19f59a976f0dc304a95cede18e253b785d698ede2f5a43b785ff9f6de2ffe5db78fff9b6de12aa4db7861f9d6dec5b255b79a31996de1a1e45b78fd99e6de10e659b786399a6de14e649b78b399c6dee6a651b78719986de1a6641b78b999fade11665eb785599bade1bba4eb785199dade3ce656b784e599ade135646b78f599eade3e965ab78b659aade17664ab785459cade129652b7851598ade3d5642b7935a9f2de9bf65cb785ba9b2de1ca24cb784a89d2de968a54b78488992de13c244b7b91b9e2de3f1e58b7b31b9a2dec26e48b7ae9b9c2de1c5a50b78456982ded66e40b78bf69fcde173a5f3784749bcde1a7a4f3798d49dcde143a5737860e99cde3e12473786069ecde11125b378fe887f82d66f1715259bdfea4e66f08b5299bc281cc66f0b6b043d50cde10027d37ad51821c2ba6f17ad369bdb8dc9a6f61373a9bc5fb4aa6f7fa9329bc201c8a6f0c073c9bc29acb26f096b349bc31ac926f0b9b389bc32eca26f37a923dd584de3ff64137b9d19f8de11d65e378fb58dea2dc6f1f95271bc7ff4ec6f52e72b1bcf8c43ce966378b52918de17fe7a3786c2968de3d0a6a3784e7928deb3ae0caeb91bc2004a46f4f170438588de18e242378b529f0de1ac65c3786199b0debbae4c3784a69d0de1a9a543785a6990de11264437865f9e0de177e583784aa9a0dec7ae4837b3eb9c0de131e5037afeb980de181e4037845c9ff5e18fa6ef4afebc5a94dfaf649727ebdb39cefaf0ddd2bebc5ce4dde967d7aa7a91f5e40827bd784fd96f5e14d66bd78bdd92f5e11f673d7869a94f5e2daa16acb1ebc28e487af0d393eebdafcc181d5dd7a16b9b75e17de69d6a6ebd1f9c64e975d786c29575e3d0a65d784a79175e105e79d785379675edba23172b4ebc5a9493af0bad38ebc29bca3af346330ebd8b6483af1fb33f6bc59ccbdaf7353376bc27dc9daf0e333b6bc2accadaf0ddd336bc22e48daf090b3d6bc7c2cb5af1eab356bd4cb495af0d85396bc7a14a5af6899316bde95c105d42d786b19f35ebaae5cd784899b35e91ae4cd7851c9d35e1a7254d78b879935e2ffa44d784819e35ec62e58d784aa9a35e18fa7f56a46bc2554e1af7ae5286bc31f4c1af170f206bd8b641c7d7f57871f97d5ef5ca6f57b16c93d5eb4ca7757851c95d5e127267578b8791d5e109e7b579e0696d5e1a0e6b578b8392d5e14d6735785b594d5e18d663578bcd90d5e6f527d57948582a62baaf7f9736abd906c9aaf37ed3aabd295caaaf6a4d32abda95c8aaf16a53cabc2eb4b2af083f34abd8b6492af346338abc243ca2af1fb330abc59cc82af0d853f2bc7a14bcaf0e33372bc2acc9caf68993b2bc22bcacaf090b332bc7c2c8caf1eab3d2bc5f0cb4af0c5d26bd5a95e79c6083ea52bc31f4e4af083f292bd8b64121d62578b529095e17fe7c578bff9715e18fe6c57853f9315e3cfe745785b79515e167e6457b42b9115eb0ae78578b729574ab0af49972ae95a15ec1c648578bfe9985ae0af0bff282bc5ffcc0af1775202bc7dd414fd7f978b5297e5e1ac66f9785ff93e5e8e2e7797b8cb95e5e2dca6797a2cb91e5e18667b9786e996e5e2fa66b97861f92e5e19267397862394e5e16d6639785fd90e5ed92e7d9785ff9765e1bba6d97a54b9365e1a1e75979a319565e9fd665978be18c7ea8b2f0bff3ccbc5ffcb32f0a7f34cbdfa5c932f080324de5c65e17fe51978bff9865e9d2e4197aae9829fafd2f63932f4bd838cdd2f0d393f0b53a5e17fe7697b18b95a5e900a6697a8f391a5ee52e0c3ebd4bddf9cb52f0b6b354bc2c6cdb414a97be8d85eb2e52f5497294bdf25cc52f269f214bd725c16357c979d869725e16d66c9785ff9325eefce7497b16c8343aa92f0ddd1e715925e1002449784389e25e17fe58978bff9a25e3ffe48979a569c25e4e5a50978b999825e1766409784a59fc5e16ea5f1787289bc5e12a24f1785f09dc5e2fc257178f8099c5e1a2216f0a38bc5a94f62f0bff2d8bc5ffcd62f0b7f258bc31fce62f0c33298bd479cc62f0c71218bc341cfa2f1f072e8bd645cda2f0a6b268bc5dacea2f0e2d2a8bc246cca2f16fb228bc7c24f22f269f16ba5645e1a0e69178f839245e14d671178bb59445e123661178b7d9045e4d3e09acbf0bc5ffcbc2f6c17370bc283c9c2f17fd3b0bda85cac2f2881330bc380c8c2f0d073d0bc29acb42f1f8738f35a85e13f64a1785fd9c85e14d6521785b59885e1a0e421786239f05e98ba0902ae0bd679c40816c178b529305e18664272ba0bcfad4a82f09cb320bc2f2c882f1fcb3c0bc38ccb02f1733340bc2acc902f1fb3380bc25cca02f0cb3300bc7ec4802f17b13ff3c2004bfcf087137f3c2f449fcf1fd13f7a5df9e1ad657e7855d99f9e6f52513aa3f3c21c4f7cf0bff2df3c5ffcd7cf1fff25f3c272ce7cf0bcb29f3c38ccc7cf173321f3c36ccfbcf1fb32ef3c392cdbcf097326f3c2dd4ebcf0e512af3c2544cbcf1fb122f3c5ec4f3cf0c8935e15679e17f6) (ReplayFast.packedGroup 6 0x736fa1b794dbe1c72636f84329359a86df26d336f95f5bed8365d6fa4029b5be952e7a96a6b7c272ceadf0bcb2ab7c7f2ccadf0e3322b7c5cccf2df0ab32cb7c7eccd2df097324b7c32cce2df17b128b7d29bc3f61616f8fff905bea15e7e6f84af979be2ebe6e6f866f939be2d4e766f86cb959be156e666f8437919be183e7a6f9971969be1bba6a6fba0b909ba94df08013937c21c4a4df0b313137c7cc4dfd5426f8b529f1be3ffe5c6fb60d9b1be14be4c6fb16c9d1be68c6546f8bfb991be3f66446f84399e1be18e6586f8b399a1be1172486f87199c1be1a66506f8b99981be1566406f8f399febe3fe65faf84859bebe3e164faf84e59debe135657af85b999ebe101647af8b859eebe1c565baf8f559aebe4d6a4bafa5a79cebe2e9e53af865c98ebe1b0a43afaca39f6be1c5e5dafa2d79b6be4d3e4daf858d9d6beb54e55af85b5996be1ad637a8a2d7c21c4f35f16a52cd7c7ffcd35f52af24d7c5a3ce35f093928d7d6364c35f176920d7c5c94fd5f31a92f57d1abcdd5f0bc52757cf904ed5f0c492b57c5bc4cd5f0bd1291251abe2d4a7aaf8bd696abef95e6aaf84f292abe2d5272af955a828eaa55f16a53157c7ca4855f0dc53e57c5a94b95f17693657c5c94995f1f193a57c2794a95f42a70bcd592be10e244af84a89e2be1ca258af84489a2be2e2248af8b789c2be1bc22494a857c5a94c15f16f52057d58bcfe5f592f2f97c2fa4de5f08b92797da95cee5f16a52b97c5eb4ce5f532f2397c37b4f65f0bed2d97c5b9cd65f09d72597c2554e65f0c7d2a1754cbe901e632fbe9790cbe18fa414ebe97c31f4ba5f4d2f3697cf38c14dd4d2fbc849d4bef25e552fa297994be79c60da6a297d4ecce1e5792f9e7187adab25f762f3497da95c925f480f3897dc03ca25f0bf73097c371c825f1fd73f17c27dcbc5f0c0f3717db05c9c5f6cf332b95d8bee01e170eab17c5eb4cc5f0d632317c3774f45f602f2d17c37b4d45f0bed2517c244ce45f16e72917c275cc45f6c2f2117c5c3cf85f0d392e17c38f4f5c96c2f8b52930be1172742fba0b950bef5ca642fac6b910be1272782f8427960be781a682fa21a920be11ca702f86c2940becaca0bceb017c5a94805f564f3fe7c2fa4bf9f08b937e7d9f3c9f9f0b673be7c7d5caf9f4557244659f3e2d4a47cfa0a79ef3ee79e5bcf85939af3e112e4bcfbaeb94cb2e79f16a529e7dfac4c79f5dcf21e7c329cfb9f1e9725fb5773e18026dcf86389373e2d4a75cfa9679573e15c265cf8b709173e1b4e79cf9a319673e3f6669cf84399273e2ce671cf87199473e1a6661cf85599073e12167ecf8f8597b3e13966ecf84d593b3e2e1676cf8f5595b3e4d6a66cfa5a791b3e19727acfaca396b3e144e6acf858192b3e2ed272cf8b9299442a59f0c013167c31c4859f16a53e67d653cb99f1f813667c2b44999f16d13a67c5e5ca99f34633267c7ecc899f08733c67c59ccb19f0e333467c34cc919f0ab33867c242ca19f1f0b3067c272c819f09ab3fa7c5c2cbe9f1eab37a7c9ad49e9f754f3ba7d2d3cae9f0cb933a7d651c8e9f0d173da7c2c0cb69f172535a7da03c585d4b4f85d69cd3eb3ae534f852198d3e1062434f855c9f53e2d465d4f8fdc9b53e2f864d4f870e835b2ea9f16a52aa7c3614ca9f1e8522a7c385cf29f59d7068b5653e2d4a694fa4469253ee1e6714f86c29453e3d0a614faf7b87ada829f0c713f27c358cbc9f094d3727c35349c9f08673b27c295cc7e5564fb92b9993ef49e464fa6278303af49f6a4f2d27d313c17ed6a4fb9279293e989e09f6b927d093ca49f7c4f3127d313c1b8d424fa62787f5af89f4c4f2e27d019cd89f0c1732b95313ea82e3274ba27c3004a89f0c713227c5a94889f0bff3c27c5ffcb09f1fff3427c32d4909f4d8f3827c2e04a09f17813027c3424809f0b093fc7c5a9cbf1f0a6737c7c2d9c9f1f1f673bc7c5b9caf1f080933c7dc15c8f1f0c333dc7d4e3cb71f0dc735c7c34e4971f7fb339c7c38f49bad538f8b5298e3e1172438fa1c89f63e18fa5d8f86b19b63edfe25390a6c7c5a94eb1f0bff2ac7c5ffccb1f1fff22c7dc23cf31f095f2cc7c357cd31f175f24c7c7d7ce31f0cdf28c7c365cc31f0ab720c7c21bcfd1f0c1f2f47c23d4dd1f0c332747ce08ced1f0a5f2b47cd18ccd1f62d92347ccb8cf51f1fb32d47c5fdcd51f0ddd2547c38cce51f08b92947c79ccc51f08712147c5ff4f91f3e492e47ca744d91f0d032647c5bc4e91f0d072a47c2224c91f0a6b2247c246cf11f09bb2c47cf904d11f08352447c38b446c9708f86009423e18e2608f8b529023e17fe7f0f8bff97c3ee0ae6f0fa80793c3e3f02770f842095c3e1c12670f848491c3e12ae7b0f8fab96c3e19ae6b0f84eb92c3e3fe2730f861994c3e12aa630fa40790c3e1bba7d0fa6879743e182e6d0f869c9375a9a1f16a53a87c5eb4aa1f0bff3287c5ffc8a1f1fff3c87c22e4b21f7eb13487c5e5c921f63693887d1f9ca21f34633087c7ecc821f0c733f07c59ccbc1f0e333707c5ccc9c1f0ab33b07c28ccac1f09b33307c79cc8c1f08cb3d07c26acb41f0bb33507c252c941f1eab3907c9ad4a41f0b753107c3944841f09513e07d0cdcb81f72373607c285c981f17fd3a07ceaa4a81f6a173207c2f34881f08ad3c07de1dcb01f17ed3407c2e74bdd1480f9e7185e5ae01f0d393fd95403e2d4a600f85ff9003e2ffe7ff7aefb97fde113e6ff784cf93fde2f3e77f7861995fdef7ee67f785fb91fdec5b20e1ebdfbc5a94b7ef08b935fbc31f497ef6a4d39fbc3614a7ef1e8531fbc387c87ef0b4f3efbd675c145d5df78b529b7de17fe4df78bff9d7deedee55f7843b997de12ee45f78bbb9e7de186659f78f5b9a7de2d4a49f7a77b9c7de117251f7863e987ded49a41f786c29fbde3d0a5ef7861b9bbdeb3ae0e36a77bd8b643fad76f78b5295bde1ac666f785ff91bdec4ae7af7b11b96bde2dfe6af78b7792bde2d7e72f785bf94bdeff2e62f7a87b90bde15a67cf786e9973de2fa66cf78649933de188e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x417f8b529f9fe175a5e7f84b19b9fe17fe4e7f8bff9d9fe3ffe567fbedf999fe12da467f8b819e9fe3e065a7f84419a9fe15064a7f86719c9fe11ce527f8573989fe15ae427f8f6b9f1fe16ee5c7f86f79b1fe173e4c7f86df9d1fe3efe547f857f991fe2cfe447f846f9e1feaf4e587f86199a1fe2dea487f85429c1fe2d4a507f8b9c981feb00a407f8b869fefe147e5fbf9a319befe2ce64fbf85599defe3d5657bf8b5199efe1b4a47bf8bd29eefe2d4a5bbf8b869aefef3d24bbfa5459cefe748e53bf86ee98efe1b9e43bf8b4292232fb7f08712edfc5a94db7f096326dfc2ffceb7f17ff2adfc7ffccb7f793f22dfc2114f37f0c452cdfc2914d37f0e4524dfc389ce37f0d2728dfc2c5cc37f1f1720dfc2cdcfd7f09af2f5fc36bcdd7f1faf275fc39bced7f0d6f2b5fc7dbccd7f0aef235fc27bcf57f0c332d5fc5bd4d57f753f255fda2fce57f5cbf295fcdfb4c57f7909215fc5c34c97d7cbf8b869099ab97f16a5365fc2414997f0c853a5fda934a97f08b90f7b592fe2d4a44bf9bf69e2fed49a58bfa19f831bad17f16a5245fc358ce17f4d3f285fc8104c17f09fb205fc2fecfe7f48052f9fc29acde7f0b6b279fd099cee7f16d52b9fc5eecce7f0d07239fc36ecf67f0c472d9fc30d4d67f7ca7259fc324ce67f1739149154cfe1926633f85fe9a85a867f3a473e9fd4664ba7f0e4f369fc5a143f9d4d3f8b869a012ea7f09a12a9fd14fcca7f66a71d7f514fe18fa3afebc9fc2004b27f16a5349fc2eb4927f0bff389fc5ffca27f1fff309fd537c827f0de53f1fc2f94bc7f17e5371fc7f949c7f17273b1fc229cac7f0c97331fc5a5c8c7f08b73d1fc2ebcb47f081f351fc347c947f1f1f391fc327ca47f1e9f311fc367c847f0e013e1fc3404b87f086d361fc29b4987f0c333a1fc5bd4a87f665f321fc5c34887f483f3c1fcd51cb07f08b9341fc31f49221483f8b529c0fe12aa503f850f980fe150a403f92c39ff7eafd25fdfb5ef9bf7e185e4fdf8b429df7eb7be57df86ee99f7e18fa47df86fb9ef7e1a7253deadefcdfb4eee96bdf98b992f7e196273df84119b622a7bf7adf31efc5ccc87bf0bb33eefc25ccbbbf094b36efc36ac9bbf26b53aefd106cabbf08ab32efc32ac8bbf16ab3cefc7aacb3bf0e3334efc34cc93bf08b338efc2acca3bf16f330efc2bcc83bf17f33f6fc59ccbdbf0819376fc7fa49dbf17b13b6fcc5ccadbf1729336fc5cc48dbf21cd05b45eb7e10e25adf86399ab7e15564adf8fd89cb7e2f6252df85e898b7e2e6242df8b789f37e1ae65cdf85599b37e17564fa6a66fc2984e9bf7d6f06fb5537e100264df84389137e2d4a78df85ff9637e2ffe68df8fff9237eff3e70df86a89437e16a260df8ba89037e3ea27f5f846397d7e17ce6f5f8b8b93d7e152e775f84cb95d7e10ae675f872b91d7e16ae7b5f846b96d7e2dae6b5f861992d7e2dea735fbb2f94d7e1342635fbeaf90d7efade65eabeafc5a94babf170d36afd97ac9abf0a853aafc22e4aabf0bb132afc7ecc8abf16733cafc31f4b2bf0e3334afc2acc92bf293538afcc404a2bf521130afc7c2c82bf09cb3f2fc26acbcbf1eab372fc7a149cbf26b5382f5d97eb4be565fbd969997e900a465fb6399e97e408227ecad2fc5a94d4bf0817252fc22e4e4bf0a85292fc26c4c4bf1fb3212fc59ccf8bf0e332e2fc2accd8bf1f0b262fc272ce8bf09ab2a2fc7aacc8bf26b5222fd617cf0bf170d3eb75617e2d4a685fa02f9217e3d0a705f848b9417e172e605faca396eda80bf0c7d341a5fe7e150a579eafcfc31c4df3f0d6327cfc2534ef3f0d4d0b5655e7e131a679f8b5291e7e17fe7b9f8bff96e7e3ffe6b9fad4f92e7e2ec2739f8fa394e7e158e639f8f9390e7e154e7d9f86339767e12ce6d9f8bb39367e19ce759fabd39567e1866659f8b7a9667a8b3f48053ccfca204ab41599f84d39a67ea33e499f84e39c67e18fa419ea8cfc34e4c33f464b17435067e2d4a7e9f845c97a7e62026e9f949a93a7e6f52769fa90895a7e1b0a669f8f4291a7e3f8e7a9faceb8309ab53f16a5354fc2ffc953f17ff394fc7ffca53f61e7314fdd13c853f6b1f3e4fc31fcb93f0a7f364fc79fc993f0a673a4fc255ca93f0877324fc2dbc893f089f3c4fc2cfcb13f0d5f344fc2bd4913f5c17384fd838ca13f6e13304fdc79c813f0d393f8fc7e1cbe3f0c47378fc283c9e3f0a6b3b8fc2dacae3f0d07338fc35ac8e3f0b033d8fcdea4b63f0ce52a895ac7e2d4a4b1f86b19cc7e17fe531f8fff98c7eec3e431f85699f47e18665d1f86e99b47e2fa64d1f8b7f9d47e3ece551f866b9947e12ee451f8b779e47e133e591f8b5f9a47e16fe491f8faf9c47e1926511f86239847e16d6411f86b59f87e17f65e1f85ff9b87ed83644f6a70fd930cdc29761f85ff9587e3ffe661fb0b79187e2dfe7a1f8fb39687e19ae6a1f84bb9287e2dde721f84cf9487e2d7e621f85bf9087e3ebe7c1f8f6f9707e803e6c1f86879307e1a72741fa16c9507e2f62641f8fd89107eff66781f993a9607e1796681f8fe59207e2e66701f85599407e12e6601f86599ff9a803f16a53ff7c2ffcbfdf7d6f37f7c30fc9fdf736f3bf7db06cafdf346333f7c7ecc8fdf08733df7c31ccb7df167335f7dcd4c97df0e3339f7c34cca7df173331f7c2acc87df0ddd3ef7c79ccbbdf1ff336f7c242c9bdf1f0b3af7c272cabdf09ab32f7c202c8bdf170b3cf7c2eccb3df1eab34f7d98dc93df26b538f7d37eca3df4b4f30f7c273c83df0cb93f77d651cbddf0caf3777debbc9ddf0cc93b77c9a7caddf0cad3377d6a9c8ddf3d451bd45ebbe2d4a5aef85ff9abbe17224aefa9579cbbe3f1e52ef849c98bbe7c5a42efb2579f3be3d325cef8bb49b3be2e4a4cef98d49d3befede54ef8535993be2fd644ef862d9e3be1ab658ef84cc9a3be17b248ef84889c3be662a50ef9b8c983be189240ef8be083642fedf0c712fb7c5a94dedf0d9b27b7c28eceedf1f192bb7c2794cedf082923b7c2314f6df0bc52db7c7e64d6df1f0925b7c5e445299) (ReplayFast.packedGroup 6 0x9ad7860c310561830bb53076743062f5a90c18bf6b830613f6a0c186fdb030614d680c184b5bfd06110ebf4186c3b7d063d0e9f418451965c3de83cc4157a0e4d059e839a410b5263d061802f7418bd6add062fdad74184fda5d0614d6e741840da9d061536c741856da1d061176fb418683aed06110edb4186c3a6d06781aeb418731aad062d86cb41d520a2d063e2af3418beaacd061182d3418fa0879e326830b9d71a0c2eb54683b14161a0c29bd068334637ea0c7ecd7a8308736ea0c31cd3a830a7376a0d65b55a830e3366a0c34cd1a8317337aa0c22cd6a8308696aa0c28cd2a831e7372a0c272d4a8316b362a0c7d2d0a8316cb7ca0c2a2d728317f36ca0c35b532837d3974a0da2e55283082f64a0c2c8d12830a6378a0df19c3ff1b1418b52b4506175a914185c2b8506130aa14184a7b0506105e81418418bf9069adebe418fd8b79061ada9e418fd9bb90610e6ae418639b390614e68e4184a1bd9061c66b6418699b59062e6696418459b99061466a6418f39b19062d6686418fa5be9062d96ba418545b69062fe668b8cd20c5ce5d4838a4105816a9061862ca4185d4879e314830c017920c5eb564830d076920c5c1d24830a6b7120c2dad44830c6b6120c26ed048309fb7e20c2aed78830c356e20c5fb53883513b7620c8ab558831715270f73106191a0a6ec620c31c5e88317ad5a20c358da88390414a20c2535c8830b4d5220c219d888317f14220d7e7df08308fb5c20c33edb08316fb4c20c7ef5d0830a6b5420c25ad9083176b4420c27ede0830beb5820c7eeda0831f075020641063f7a5b44f020c7ef4d689a0419e06b01065946804185c8bfe061a6abf818f9ab7e06112a0e10cfc0ed205df03170d57c0e3e059f030b8d0fdf63e076902f781ebc0ade06171a0dd6ebc0ed2052f03a78173c0c2e3411fda781da40b1e07f702878185c68279bf703b4815dc0e6e05b7030b8d042f66e076902eb81e5c0aae06171a1f0ee5c0ed2051703b38179c0c2e3417adb381da40b4e07cd029381fd40b8e076902a381cd40b0e06110a8381eec0bf606f97ebd81e540a7603bb03b4816340676062f5aed81da40ab606171acd818ff7a3606127ef5819a31ad60618e6d5818b99a56061766e5819bf6a96067216c58195dfa1606db1af981b1c8ae6064fdad9818683a6606160ee9818f83aa60614d6c98184b5a26062ed6f1818635ac6062dd6d181862da46061ab6e18184dda86063ef6c18184fda06063f76fe818b7dafa06186ade818bf6a7a06efa6ee819156aba062e2ace81a062a3a0617faf68184f0ada068afed6818628a5a0613322c1cf340ed2054d0386816340c2e343fdd8681be5faea03f5030b8d0f736ea062d4ada818b9ca2a033503b4817540c2e342fddaa81da40b2a06171a1f9ec540d7bfc1ac5f2818fffaca076902d2818fc6a4a063f4ee281862ba8a06176ec28184b7a0a06163efc818f9faf206137edc81872fa72062f7eec818b7aab206171acc81a402a3206d8e6f4819a5189fb3690308716a40c5a95290309637240c2ffd490317ff6240c7ffd09030ca37c40ef40571031f8d6c40c213531030c4d7440c293551031ee36440c2e9d11031fa77840c7e5d61030c576840c26dd21030bb77040c25bd4103091f6040c2c7d01030d3f7f80c5cfd7e031f3f6f80c2afd3e031ebf7780c26fd5e0316716780c2dc51e031f637b80c397d6e0357a76b80c30cd2e0316f57380eec054e030a396380c22e50e03080f7d80c2634e915bb01ac02b6c062e1a9b01f180bac06911aab018482b2c06c6d28b01d980bcc06ec0a080ed980c5a95a6031e854980c3614a7d1e301c180a8c061a72c301863e8203b06030c7d7e80dd22c101dbd018400b74062d4a9d0185d6bb40617fead018bffb34063ffe8d01cd00bd4062d92b5018f64b5406139295018663b94062d8ea50186f3b14062fce8501849bbe4061a6eb9018f9bb6406196e990186dbba4063f6ea901863bb24063cee890186bbbc4061866b1018b7ab44077c02665ec880c5a95c2030ae55080cec3582030b6b4080c35adfc030abb272d6f8062e1ade01e700a78075c02ee01863e95eab5c030c7d22f573806150a8e01cb00bd8062faeb601a2f5b58061a725baacb00c5a95cc0308b95300cc4058c0337a94300ca4d5f40352115d00c7a15b4030d8532b5668062d4aea0185d6aa80612c6ca0186b1a280617fef2018bffac8063ffed201a0bfa48061cdae201853ea88062cfac2018f3ea08062dc6fc018733af0061acedc0186aba70062eaeec01853bab00611decc01854fa3006117ef40186bfad0062efed401843fa500616bee401abd3a90061866c4018b7aa1006150af801b2ffae0061472d801849ca60061a72e80184d2aa006171ec8018707a20066202f001863eac0064fdad00195dfa40061a0ee0018583a80063e0ec001b639a000614d67fff84b597ffe2ed66fff8b8693ffef97e77ff8b7595ffe123667ff84dd91ffe3ef67bff84fd96ffe2d0e6bff8fc392ffe3f7673ff8b7d94ffe186a63ffa6d190ffeefa67dffa2e4977fe1cca6dff8f42937fe1bc675ff85fe957fe3e46797eb2ffc26348bff665f3cffdf2fcb3ff16a534ffc358c93ff560b38ffc31cca3ff173330ffc2ecc83ff17393f7fdcbfcbdff2041377fc5b549dff09fb3b7fc2fecadff0a6b337fc2dac8dff17bb3d7fc36ecb5ff0c47357fc30d495ff7ca7299f5cbfe180252ff863898bfe2d4a42ff8bd69f3fe1ac65cff95df9b3fe72164cff85819d3fe1a0e54ff8583993fe3e0e44ff85359e3fe12d658ff8bb59a3fe18d648ff8b759c3fe2fd650ff848d983fe18b640ff86ad9fdfe13765f7f8fbd9bdfe13f64f7f8fc39ddfe3f76577f8b7d99dfe186a477fbbe99edfe1bc65b7f85fe9adfe194a4b7fb8bf9cdfe171e537fbcbf98dfe16a6437f92249f5fe3e125d7fa2bf9b5fe3e2a4d7f8b8a9d5fe1882557f8bf6995fe13d27552a2bfd14f42e69797f8bd6965fefa12697fadc4925fe115a520ab8bfc3664a2ff760b30bfc26649665))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87611a3171d868f8617ecc3b0c7ecdf6c30a735db0c38cdb6c308b34db0c28cdd6c31f8b55b0c312d96c309cb45b0c5e2de6c3606169b06cd867482293ae9b0c200526c30bad71b0c35d546c3169561b0c355506c31f557eb0def0d7ac30d156eb0f16841ad99d618b52bb5873e42ad6185f4b358611728d61b60dbd58618e2b5618fffb558769029561d9d0b958712c2a561cf30b15862ec285618684be5861612b9618463b65862d4e996186b3ba58616cea9618b73b25875f4209e6c4b0c31c5e2c31fff58b0ed205a2c30d5148b0c3825c2c3090950b0c7d1d82c30d9740b0c5d5dfcc31f575f30c275dbcc3afa105eb679863ffeee61da40ab9870cc2ce61ee30a39863e4ef661854bad9862f5ed661860fa59862e3ee661854fa99862f3ec661d7d08217b0cc316a57d30c5eb574c30d636d30ed20534c316ed7530c7db554c30a136530c33fd14c3761b7930c5e1564c3087d6930c341d24c317077130c29ad44c30b6b6130c5a1d04c30b877e30d3d9d78c33bc50531771862d4a9c61da40bb1874f42ac61ea30b31862e6e8c618ff7bd1862f0ab461843e8fc2ba8c316a54a30c5eb5c8c3b4815230f418588c30bed4230c37fdf0c317855c30c21f5b0c335f54c30c361dd0c317875430c29ad90c3176b4430c31ade0c31f9b5830c5aec5f95d061e030a4187ff42e06185f3a818610ae459ee030c2b1d00c317a722cf7fe876902bfa1e7d0b7e862f6e9fa1853bbbe8611eeafa1843e9fac39f43b48147d0e5e85ef43087d5bd0ca205af431fbf240265e868b3ee7a196fa97e7b4f431fff63d0c397d0f43095f7dd0c2d7d774308df6dd0c337d37430aa775d0c265d57430ab765d0c7ebd1743086f79d0c207c7045b3a18fffb4e87690293a18b86b8e877342a3a1872fb0e8612be83a185afbf6862ebebda1846fb768619be9da18553bb6862d4eada184cbb36861b2e8da1855bbd6863f5eb5a18437b5686103e95a1860fb968615bea5a1843e8978b8b43179d42d0c7c05f34317110f5a6e6876902d9a1e7c0a66876902e9a1c3c0aa6876902c9a1f8d0a2686171a0cfef8d0f76056343b48168d0fce052343b48170d0ede054343b48160d0f62850343fa817f50c5a957d43b4816f50ee2853d430b8d7750c217d5d430dff6750c23dd1d437cbf7b50c31f56d4368356b50caefd2d4329357350ce42d4d4331016350c39950d430d857d50d63157543eca16d50c3665354317ad7550c2c0d5543677d6550c341d15430b077950c29ad6543096b6950c326d2543173b7150c26ed454309fb6150c5a1d05430d477e50c7eed79430c356e50c5fb539430bfd32197b2862f5aaca1da40b3286189e8ca1bc14bd286781ab4a18683b5286160e94a18535b928612d6a4a184fdb1286180e84a18643be286ee5617ecdc50ed205cf01d8a1da40a62861272e8a18432aa286134ac8a185d2a22863f4af0a1e850ac287cf0290a0e850ed205f50190a1da40b82878142a0a185c6823db8143b4814050c2e35fe430c7d5f90c217dbe430dff3ada67c863ffeef21da40abc87e502cf21dd90a3c861a72f721840badc861c1ed7218f87a5c86121ee7218607a9c862feec72184e3a1c862deafb2185c69019b764317ad6d90c358d36431fff7590ed2055643a1216590c5bb5164309ed7990c29f56643097d6990c5c4d26431f137190c259d46430b676190c2d5d06431f577e90c327d7a43176d6e90c7db53a4317e37690c284d5a43175f6690c33fd1a4316f57a90f54856a430b8d5290754862d4a95218572b948676a2269ed290c5a958a431fbd4290cc7d5f2430d075c90c2c1db24317074c90c29add243096b5490c2dad924316874490c321de2430b875890e4485a24309854fa0644862d4ae1218b9c9e713424316a56090c7ffd0243b4817f10e58857c430ac76f10c2f9d3c4317377710c2add5c4317b76710c29dd1c4317777b10c23dd6c4316f56b10c2e35c08196218bd6b98861ac6a6218fffb188769028621c210be8862e06ba218b41b68863d069a218689ba8861626aa218673b28862dce8a218b6bbc88613aeb22184f7b48861b3e92218bbfb888619bea22186ffb08862e1e82218b7abf086171abc218fdeb7086f5ca9c218431bb0861b0eac2185c3b308614d68c2185b5bd0861236b4218b83b50864d3e94219e06b9086b8cea4218427b10866b9e09dec210c7ffdf043a0215c10c257db0430b5f4c10c237dd0430aa75410c5a9d904309974410c365de0431faf5810c21bda043081f4810c307dc04339930bfb680876902c0218b7aa00873f02ffc1c7e0aff061aa2dfc18463a7f062e2eefc1854babf0610aecfc1e6408375b1f83b4817be0e1f056f830de56be0c229d2f83169773e0c2ebd4f830d1f63e0f32043f3d87c1cde0bef061c1ebbc18607b6f06138e4066cde0ed205d783d3c155e0c7efd9783085f45e0c279de7830bd759e0c7fbcccbdd3c18b52a4f075b82e3c18f93a8f06194ec3c18f4ba0f062f5efdc18b8faf706153eddc18fdea7706a9e2edc1be0d9e4235b83d5c166e0c5d851b831f477ae0c249d6b8317a742e075707738295c186b3b97062eaea5c18477b1706117e85c1b639be7063f7a27ecdce0c31c5b3830d634ce0e3105d383170954e0c211593830d4544e0c2d15e383174558e0c7d15a3830b2748e0c225dc3830def50e0c2fc58383081340e0c384dfd8308855f60c7ef5bd83ef414f60f3b05dd830b9d5760f3105c681cec18600a3b062d4af6c1c160adb071e82d6c18b8aa5b06a3cee6c18683a9b06160ec6c18b83a1b0614d6fac184b5aeb0616d6dac18635a6b061ab6eac18fddaab061576cac18beaa2b0613aaf2c1b261acb061882d2c18ba0a4b062e6ae2c18bdaa8b063f6ac2c18b9c820e3058316a57e60c7d95798308e56e60c26153983d0c17660c3005598317156660c2c0d19830d077a60c2c1d698317076a60c7c1d29830a6b7260c25ad49830b6b6260c5dad09830c6b7c60c27ed71831fbb6c60c2aed318316fb7460d44ed518364c36460ca73d1183) (ReplayFast.packedGroup 6 0x17e76ea8c34dd3aa31f3776a8c7ddd5aa3480566a8cd28d1aa391012ad07d54617feb5518bffb554769029551d4a8b95462d92a5518b63b15462fce8551869bbe5463e6eb9518fdbb65463cee99518fbbba5462deacc80d4a8c5ffd92a38e5144a8e7945e2a39d6158a8c21fda2a3167f48a8c319dc2a30a6750a8c395d82a3095740a8c21ddfca30d6f5f28c2dbdbca31f1f45286794617feee51857fab9463d3ece5186bfb99431ca30bff7b28c5ffd6ca3b4816b28c7bfd2ca39d6104bf7994617fea6518bffb194764a28651853fbe94618ceba518533b69461cae9a5184abba94610eeaa5186b7b294616de8a51844fbc9461a7e69a2d928c5eb5a4a30bff4928e7585c4a317675128c7d9d84a308d74128c335df8a309775e28c2bbdb8a316ef4e28c267dd8a30abf5628f224598a3da914628c3775e8a30ba35a28c2275a8a31fa34a28e2145c8a30d395228c7e9588a30d0f4228c2af5f0a317ed5c28d2015b0a370574c28c7b7dd0a30bff5428c30fd90a31f0d53b0621462f5af05185ffac1473f22d0518687a4146157ae0518bf6a8146900ac05184baa0146e0aeff918f6fafe464d26df919ac9830fb3f2316a577c8c5eb55f23e69167c8c5fb51f230b9d7bc8c25756f23175d6bc8e8e452f23096573c8c2b954f230cc963c8c9a7d0f230d1b7dc8c22157723096b6dc8c386d37230b5b75c8c376d57230c0165c8c2ffd17230c3f79c8d882d67230caf69c8c281527231eb171c8c5c841871a3918b52b0e461ac6839185ffbf6475322bd9184e5b764664269d918719bb6463dbead918fd9b3646e0ae8d919266bd64611f6b5918535b56463f0e9591861fb96463e1aa5919a31b16462e0a85918682be646139eb9918657b664616869991a433ba6463e4a0c92d4c8c2eb593230d6d44c8c2ffde323b1e158c8c7b7da323705748c8c9335c32308fb50c8c29ad83231f8740c8c30fdfd231f0d5f48f3a45bd2317f34f48c22cddd230a735748c221468c5ce918b52a3a461ac6f69185ffada477522d69184e7a5a461686b360f348c2ffd4d2348056348dc15d0d231edf7d48d819c187dba918b829b423b5230bff4d48ea245d523d2915548dc15d95231edf4548eca45e5230d3944f06ca4617fec290e948c2ffd252397617148d2015452382916148f5d841a1d82918b52bf24617febc91869cb7247e9229c918482bb246170aac9184c2b3246139e8c91afe1832bbe9230d635a48c2ffda9230a634a48c30fdc92360675248c7b7d892324cd4248c23edf1230a6b5c48c7e1db1239f614c48c5eb5d1230bff50706a2477e2216a4e448c5a9511230bff7848db06d61237d6f6848e5d85212348057048df39d41230d0f6048c34e50123cf117f88f7c457e2308e5708877c46761a9f1185b5bbc463e76af11855da3c439e23621b0bd663c46110af711eb88adc47ffc20a62eb88c5a952e230bff7388c2e154e2309856388c273d0e230caf7d88c20c576230c3f6d88c2eb5362317ad7588c5ffd56230cb16588c3235162309b17988d35bd66231fb36988c21cd26230c737188c29cd46230e336188c34cd062317337e88c22cd7a230a336e88c79cd3a231f0b7688c232d5a231ecb6688c5acd1a231f4b7a88c5b2d6a230a8b6a88c5fcd2a2368b97288c35b54a230b9d6288c25a50a230a237c88c5fb572231fe96c88c27e5322329cf7488c5a75522364c36488c2175122309257888c349562230e556888c2c3522230cb506167844617fea111ebb0b04461a1e8111869cbf847d3c2be11b60db7846171a9e11cbb0bb846900aae11be73b38461cc68e118531bd8461b06b611fff0b58464d3e9611848db98461636a6118f8db1846110a86118535be84616d6ba118475b6846187e9a118f75ba8461176aa11847db28461ad68a118723bc846a276b2118bd6b48461ac6921185ffb88463ffea21185c8b0846191a82119a31bf0463f66bc118439b704618e69c118539bb0461c66ac118699b30462e668c118459bd0461466b4118f39b5046139694118b59b90463d16a4118fa5b10462d9684118545be0462fe6b811e2f0b60462fda98118ff6ba0462e86a81186a1b20462d3a8811b261bc046139eb0118649b404616c290118418b804616a6a0118520b00462d5a8011858aa9783ffc30c015ff0c5eb5bfc30bff4ff0c7ffddfc30b9157f0cec359fc30b6b47f0c30fdefc30d6b5bf0c27adafc30abb4bf0d44edcfc3088553f0c32358fc3346343f0c7ecdf7c308735df0c31cdb7c30a734df0c38cdd7c30d3355f0c5ccd97c308b345f0c28cde7c31e7359f0c272da7c316b349f0c7a2dc7c31f4b51f0c5b2d87c30a8b41f0c5fcdfbc3c5e15ef0c5fb5bbc31fed4ef0c5d0ddbc3169d56f0d930d9bc309cf46f0c2d85ebc308315af0c2905abc317414af0c2c55cbc308b552f0c5d341819c5e185d6a178617fef9e185ceae7861646d9e186b6a6786d1720caef4f0c2ffd53c38ae164f0f4784187d89e19909bc7865426b1e18f469de9ba3c317ad48f0c358dc3c30bff50f0e1b8583c39ae140f0c9a7dfdc3091b5f70c2c6dbdc31f1b4f70c2215ddc3620b5770c29ad9dc30b6b4770c23adedc30caf5b70c361dadc30bfb4b70c391dcdc30a635370c348d8dc30b2363b061b8617fefae18731aeb872ec2dae1b82baab8335c30bff7570f2b8555c360670f6f72b86e0aed8e0c570c2005e5c30bff5970c5c35a5c30c3f4970c2215c5c3620b5170cd18d85c31fb34170c29cdf9c350895e70c38cdb9c308b34e70c28cdd9c316f35670c272d99c317f34670c5e2de9c32a135a70de2b5a9c3c4e14a70c2655c9c30d695270dff0c2ea9c4e185d6a13861adaf8e185b4ae386122a3454ec70c5eb531c30bff7470e5d8551c324cd6470d201511c30a637870c23ed61c30c3f6870c29ad21c31f877070efd8541c317ed6070c2c8d01c30caf7fb0c3414c415bf6186b1b7d8617fe9f618ba1bbd861a86af6184e7b3d8619268f618b82bdd861a46b761b105832bbaec30b8d3eb765d861b0ee761a1d082e1b4ec3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb6f7c98e80c42dddb93185ffb64c62ffe9931842bba4c61b6ea9318737b24c61a3e8931859fbc4c7406216bed898c2ffda26317ff4898c7ffdc263b4815098e18c58263087f4098c31fdfc630a7f5f18c59fdbc631e7f4f18c319ddc630a675718c395d9c6309574718c7eddec6308775b18c35bdac631f1f4b18c227dcc630d3f5318c357d8c6369a304bf618c71062fa31f118ae8c75462da318fffa68c6196eea31c918a5f4354630bff6518c7ffd14639d617918e394564631f5f6918c2e352fa19231da40a70c3c463b4815118c26858463cfd14118ee0c5f863c0315e18f30c5b863ec314e18c2e343eedec3185ffab0c71862ff50e618ed2056f018c31f7e8bd0c76902b431d540b50c6af4e94318422b90c61c4ea4318bb7b10c62fde84319d7fbe0c610fa653edc18c7ffdb0630b5f4c18c265dd0630cb75418c7ebd9063081f2b53620c617fef0318b6bac0c61aeed03184f7a40c61b3ee0318b7fa80c6af4e9d60e018e5f45006309a17fe8f3f457fa3e0d16fe8c215d3fa30db777e8c39bd5fa30d1f2bd373f4614fa8fd185abbdf4618eeb7d18fb7b5f46193e56a6cbe8c2ffdcfa387d153e8c31dd8fa39d6105bf61f462d4afbd185ffaef476902dbd1cee8a6f462d92ebd18b63aaf462fcecbd1869ba2f463e6ef3d186dbacf463ceed3d18fbba4f4721a2e3d18b7aa8f46900ac3d1b639a0f472ec2fdd19a51af7461cc6ddd18fb282c0b3ba30bff76e8e75855ba38e5166e8c2bfd1ba317677ae8c7d9d6ba308d76ae8c335d2ba3097772e8c2bbd4ba316ef62e8c7a7d0ba3099f7ce8c2afd73a316bf6ce8c35fd33a390d174e8db06d53a30bff64e8d201513a3976178e8f474563a30d396148747462d4a91d185ffb8746fadea1d1e788b07461a1e81d1d448bfb4610c6bed18731b7b46761a9ed18f61bbb46120aaed185c2b3b46130a8ed185b5bdb46139eb6d18657b5b463e7696d1855db9b46130ea6d185d6b1b4617fe86d1861fbeb461962bad18418b6b46191a9ad186d8bab469adeaad18fd9b2b4610e68ad18639bcb4614e6b2d18719b4b461a6692d18b99b8b461166a2d18519b0b463ce682d18f85bf3461196bcd18f65b73462d669cd18fa5bb3462d96acd18545b33462fe68cd1ea68bd346173ab4d1b7b3b1783a9a30bad4a68c5eb5c9a317ff5268c5fb589a308a34268c7fb5f1a329cf5c68c5c55b1a364c34c68c314dd1a30d6d5468c2a5591a30e554468c25a5e1a30b0d5868c32d5a1a33df104fc643461b06f550f068c2ffd41a3df516068c235d01a31e777fa8c2bbd7ea31e9f2bd377d462dea9f51e1a8bbd4726a2af51f9a8b3d47f6a28f51f3a8bdd470ea2b7518422b5d462e2e975185d795e9bcea30d5153a8c7c5d8ea316972bd361d46900a9b50fda8c379576a30a976da8c36bcaf4d9b51da40bad4699beab51e6a8b2d461bae8b518bf795e9be6a308c759a8c349da6a308a72bd364d4617cee351859ba8d46116e57a6e1a8ed20506a316c97ea8c5b1d7aa3) (ReplayFast.packedGroup 2 0xfb3185ffaecc62ffedb318fffa6cc76902eb31c698aacc6f436cb31843fa2cc618fef331853faccc62cfed3318f3fa4cc618cee3318533a8cc61caec33184aba0cc63f6efd31843baf4c61adedd3185b7a74c63e3eed31844fab4c61a7ecd31859fa98c31a630bff7a98c5ffd6a63b9316a98ec4c52a6308457298c5c5d4a630d376298c2ebd0a63))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 65, 85, 152, 175, 201, 212, 214, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 201 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h65, h85, h152, h175, h201, h212, h214, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b100 b106 b107 b118

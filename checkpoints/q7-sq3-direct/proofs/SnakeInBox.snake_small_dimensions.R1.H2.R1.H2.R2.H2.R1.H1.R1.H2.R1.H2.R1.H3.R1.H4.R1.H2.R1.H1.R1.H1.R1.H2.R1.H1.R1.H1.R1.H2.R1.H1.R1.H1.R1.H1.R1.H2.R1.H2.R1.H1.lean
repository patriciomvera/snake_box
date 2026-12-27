import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 122713866609000723063652486))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 31337759301653) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307817394313) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 55528894308389)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1368103) (leaf 56628540153895)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 103915996995733) (leaf 134702859460787)))) (.fork (.fork (leaf 99517816152213) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508503)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 98531217785703672605851654)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 119311039013001) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594038632592)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232641470535)) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804653084887) (.fork (leaf 122610110881943) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772475619)) (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 134706081079523) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (leaf 141303956185305)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245789) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4268551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4276489)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456865) (leaf 4489633)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4456903) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489681) (leaf 4522451)) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4522457)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4424193) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13825064971) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13825064995) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 12214558774)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13825065027) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846)))))) (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 136353267253326) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))) (.fork (.fork (leaf 37850546188) (leaf 38790381618)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40401535092) (leaf 40535769206)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061)))) (.fork (.fork (leaf 5128809) (leaf 5145195)) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669))))) (.fork (.fork (.fork (leaf 5309055) (leaf 5374599)) (.fork (leaf 5390985) (.fork (leaf 5456529) (leaf 5472915)))) (.fork (.fork (leaf 5538459) (leaf 5554845)) (.fork (leaf 46176444995) (.fork (leaf 46310679107) (leaf 5718705)))))) (.fork (.fork (.fork (.fork (leaf 5735091) (leaf 5800635)) (.fork (leaf 5817021) (.fork (leaf 5882565) (leaf 5898951)))) (.fork (.fork (leaf 5964495) (leaf 48995361355)) (.fork (leaf 5980881) (.fork (leaf 49666531917) (leaf 49800766029))))) (.fork (.fork (.fork (leaf 6144741) (leaf 6161127)) (.fork (leaf 51143107153) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (leaf 6488847)) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9f84e88429a81cc80e9c0ee703d481ec00f6804ba05ab4b08a741a1df00f0204fc025d4dd08200b3991103e044207278395c1ccc0736039e01d0009f804ba05ab1304108604e6e039c334dd9ccabe51021ca5b0857f1399c0e52c9ef4326014d09ccd28e6090b365e09ad28ba9b7f371e9cb8873503bb01ea00f7807c0027e02d5a52942ed90cb4ccf4272621788178c0c4f0330039f809f804ba05ab13041086042ce43264c82a70c813f016ac04ba26ec938e508008bb6667a0205c097c097e04bf813000e54074403a303b981ded343a982084302167338bd0c98073403a803d3c1eec4da50ecb42ce4326138789c524e2266d44c10a67a039fc0e508e6f66083243410de1cb69c408f679b554dd7475b4de78231039381d3c0eaf26d28e878242938391c9c074603a903abc0eb804fc025d02d589bb12de29c1042ce4218013f009740b5698210cb64326014d09bf48666073f83ad80f000f6707bf81f5409f804ba05ab4a3d827e137d51dec04ba05ab4daca6f3137789bdc84ba05ab13041086136a216ac4de7425d1304108604dca1f0a0e6f825d4de085cb039dc1eee04fc025d02d5896cc84309b554cf4039a01d401e9e0f7694ad05aa9a7104309b5f4cf405ab1294896cccda5021801db263ac12f41cac074503ba03bb816ad277699e80afe2486c6f1a6dd136dc7c2a073803e401f18859c864c94a909f726de336b4737d36e19b5a3a9e0f7085aa94a54db347aba16a87ca24d981edd0b56269381ce00f9042ce43264daa82d54992839503b9a486533d099052d9a1cec0ef607bb4c218242936809b3a4d9a43bacd98a69c334c40f5336620ac40eee03d4cd63a6cba13f24eec13f2512c10019afa84090221039380e6a0e77073f81ca11cde84fc267a136140e5acd8621673048e486c10c26084135814ac4d811d2a0741a67a0193092a28430255904004248b357909ac09f725291358c9aca88c7023203a1914ac3b12468fa1a4519fc0681035b035dc0d8406ce035c81b142250e3ba93da864c945d4cf4039b01d400ea40f7795c34cf426aaa15880e6c075003a903ddc1efe493f0f1104fc2529134e99a988e4f0397327b99648064c947304004248b33d09a76cd3c423102318118e0eae075b03a197ba0852405339072d83921d76679b277e1d1f27060e700ea793910afe2686134bc9a624d0d03c401db9e2cc12f41ddcf85213ee4d27425e839580e8a077407771091475fc1001176ccd1c456302b1c0aca0bc703a803d3c101e05e09221040045db333d0932484be04bf025fc0980072a072b81d100e8c0ee603bb03bde5b3c135a68543bd81eed33d699fc0bb6667a133e50ac40bc7039a01cd80ea0075207bb83dfe52b41cc41d3c07a807af813f1e4dc100199ec84087c29490c7c29267677af0bb7465b22f38179e060e060f01840199e0668039e81cf80eb0075903bf01ec40f7c0fa603ec0199416ac04fc025d0f8501f1cc9ee43261335170b88bfe25172299c09ad28fe1dac85342596a10c0999a93d44b52cc8483c6a1834990eaa37617b132811aee86bc435ea33f819fe0681034401ac41b0e0d0f069f0369c0d28069c03580367c163c4c8d4248a2ed90cb48c46030b01850184c04e1066325d8113fc05f905f78cc901e4e95ba03d22152419dc8ba72167893685db217691ade86b8435d233f819fe068206af81ac81a2c06c6058f132350c2c06140613017910bf3322e53543db52ec1049146870fbd93e370b420bb4b4d819f4b66d9c3a8e19e07ad314c98ea84620757131ec9892843898a104d60437810e41d0c8ea7429a46f1a62a2135810de043909ea219f90d068cfe0342035380d7c4c66474f03adc2250e1f6176c865a662da18a00c52062a033081f58177e0f8f4c7ec6ba8894131611ebf254e70fa8f564bd921492378cacaa624c1d440f5007c0949b0491559521188125e0eae03ad12ce07435310c987e8eb703e003e3d921a1e3a08c407510753b2434747d30f50f5129360924cc27425003a780ea887484533930c41d0e8b8f0bc3a27f9a8841245090a386909d2219f90d008cfe0340835bc0d28502a984a8f5f96b549c14533916780f8d29aa09228756075781ef01f4c07d5024a81258205a8d6f467f019f81a4c2ae009ea040818b3c3c5e0922865a65f022e5c0b980662073b01cf00eac0eaf077b01df00f600f7603de03e980fa807d5024a81258197c102d46b7a1ae10d7286ba467f033fc0d020682033f034980d6c0d77036481ad40d220d1618dd83c5d97c2864c22b781da597c44b7920411c0e77af41091f5d3b3e05db2196996f085e205e30313c0c5006290315019840e80075a075b81e040f6807c003eb01f600bba2c0345ff12eb9181c060607c7a1f699762853405c791b2123ca8daf561f81b601e7c8e460850121dc0f4acbb41e902174408f8753e393e846d029e2a3c876bae1a414acab620f1ccba603ed30b397d3c8440076ba14b18dec1930974633cd1daf4b7a49d092e750ba205d9635a1d4f820032e340818cb95467f0349820489c79971f0688035701ad01ade04615dee85d98224011b151dc15d89704102442ed235bd0d748cfe034101ad81a2c28b416ff040046932349d19fc0cff0344035b8214811821f1e84408b3d040045db32d99102e04bd025f025f812fe04c0072b81d100e8c0ee6077381dd81dee077e03c04a64a5a5a14d41ccc074d074f01dd01e9e07a807af81ec41ece4b591f3c8f0e98d58c6ed59888f5646bba181819fc07b646a705ec90a480a560293014a22eec10010922cb2d440b01188118c0e4f03a281d380ea20eae03ac03ad808060927259983a199670c9928d190e8f45330f84494d4864c7cf104851ea881d75965c4a6b1d1f471250d54aeb257412c8d93ba4b2424f7a14d086004a860ec10a6793df0401658e21040950c49ef43260f85251cd2c3193ba4a5224f7a1930944a4b0e1f0a12721171e4aef25799261586003a1e196c866695a10bb7465b32b50960e8775959349dd252912bbc950c49ef432612bf50eb207485f0a4aa785dba32d9930a860e033281e357c284a54430692bca578d0c0076b47101e904a8dc7062d9b6950c49ef43260f8524ddc1245124c4ae042b101cd80ea40eee03d483ddc0f7c0f7f930b0401656ba104093de864c1f0a12b61090b2a0286001ca6176e8cb66566217a00bd20666066701d70959a8485947b43000ed949dd252912b1d93de864c944b4abb64f7ac4190c980cfe06bb8c6ec9458be1424e422e3c954327169568852424f72193055983e14253b4aa0a4f7219307c284a76255592ab592801e3294f6c9400e9104d624dd92a9d0eb329ea954484852551b2a143aa4f84653050c024efce0c09f742edd196cca52254c21838199e066803acca77a51292a4d939085b811c7b87da545a1da90a6849bb58dda1af50d0206944c2f4a7b4743a1d510a684a854afdb1bb83a42aae048ca178744ff2bb78200a10400e52c940029a4a39a4c2a2edd196c860e0332ca70a32f877a038a8ca6960f1b0bda52f43e396cdaace2632e82ff9281c299c7c22f9420d108d16467f01a0827da71560808080e05df0178647bc1e2914cf29520c2829aa0e2a25d810d108689467f033fdee642d58097526161f1c3e500f150562073701d440f5404ba24f7a1930945c84d605338f8500f70860d21801277d773224a05c3eb0ba25184cf3485eb2716176e8cb6462b818b24dd4e1688600072965198d36470b6ee6285d0164912bb257ec85e8f47e7c38a61f1f0a01cb81e3c078903c681d200f19255e09248cb6473383a7c0f5407b203da812740cc84a1a23300f0f826b0299c7c280f57430692849088043000ec9430003b222e3c70fa8bb745af10ba00f5aa602428190ba41ebc8b5724f821c110e0a870646d701b641b6c06e1038e038fc0de449f442b002af80cb284e042fa063e8200ae8d508ec883f7bdb0b578b9149bd24f30e9500e840fb603af01f641f5e0f8692b749de1eac03ed80ebc07d907d783e1a49fc1d9a4e2cf5603a15273909ac3e1403bc30c00939e864c03068e1f52c9242e8217a057ec7a3e980a7e761e121dbcc245232f8987c6cf694345989075407c701f224de41db01d0e0ed603b5493f878f01e340e90078c92b73d581edd07c6930b2a678617498a4326014d093224660078f2f8500f908b8f0306832bd582a071e439021b541b6c06d406e701b9883b82ae1079fa1e997c38966e02ed235bd0d7086ba467f033fc0d04067e0693035dc0d2c0d1621740f3047a86f47e181cef5e0860498658dc8b3110f908bfe05c7a659a162a3ed974a884d61f0a2463820022ed9927e495b456302b1c0ac8056502028203c0bc0078844fb924401edec96f452b8181880ee05da46b7b151a032c1f0992a2c676429a04795171e06d446d7a1b690daa06d806db0f5540e3c0e46038c04280203a0659431685b29e2c813f092ae864c74a9494364a6125448cc01e2a8cbe14346cff46f14292014c80a680a5f8e59043024a001e297c388bfe19e681d81458c0534513d42c5478fa10c04c3eb31209ac04fc249090b15086049321f0a0fcec7cfebdd042200149083501db608008bb6456302b1c0aca04050407817800f84c92764873ea187b7a11000eca852c15660c788248c193014ce4919457f0f741921a8440228e0765820022ed97ca08ac6056381594101e05e007b7b24383b22c99617fce30215fd167a08008bb6440b812f4097c097e04bf813001cae074403a303b9c0eec0ef703bf01e000808080e05df0178409f8475103b7321d9086048dc03c1b23b508800eef44ff48eb875f214b18f741814529616490627217690d7286ba434081a081abc0d1604e38161508c28b26707d064c0533813f013fc23cf0e2305924915448d1075f31dd82ed45e4510ee043e036a236bd0daa06d806ff81ba01c8c1a2e08500176909228cb646b7a1ae10d748cfe067f81a081a4c06a2036101b380d0c0d16049b2118508c08956022b012b808aa2cda53cfb1f2c1dbe8671908d0491465b22498094423b802ed235bd0d7086b9435d233f819fe06810341034380d9c06a1036081a681afe0d160230a1181112e04a41c1f2303d15fc33dd643c25e4510ee043e024601b511b5eacda436a81b601bfe0e460850121e90cd447fe0334a1dc10aa242860cb4aa77198d2bcf1d7d1798216542ce43260299c8ea48afe027e11ddc1d7c89fe02dc08f3c2c92366e0248a12490cb48cb6641d22ff833c6a94b0313231398ea60715471721b540db00dff0374039182140484302ed235bd67960cfe076fa34980d4406ce049b2331912ac0a970338812858f96066943b9215198d841245124c23c4089f0d9686fa288971f2fa9d2045fc12450924865a5eaa844f80bb48d6f435c21ae519fc0cff0340834381a4c069e03510357c0d6c06c2036701a180d4206b2036081a688fd88926025108f10387c04a16405833190ce205d02408a187466480edf4cc822a7d060c2c78901c85688425383e46170cf3a3fe419a814fe47fe03b821504098c04e046ef21bc10daa06d803908e3e4851c11b40c68142a0922865a476fad96508b21990454f825185048a0c142c0819c40b6c8cc6461f83358b5e412450924865a465b224d912ac05d123d081de58f44077a63e4ac9b0198c8671210802a5c1dbec7cb03b925e495d18054d06ef21bc1094286d5036c01c840e0210a00334a15182b0c191008f8146a092284925b560d921707c844d0e1f03b7d095c09570230a12857a50199042c0011401bbc8ddf4378217010daa0dae036c031f80da80de6037d01c540e340721037a81bf00e02175848500e41472420772483f07708573c2ff8249219690b2005680e1f012858f30c5fb465bc09c832d218880bac077a458f0edfd820a0594430883319111e0671210803b7d33208dde46efa1bc1418286d506d701b601c1c0e16071381bd40e180b1f02ea844290b5a04f4027a85a68242c7548248a35bd0d7086b9435d233f819fe06810341034381a4c069e035101ab01abe06b6036481b381b4c0686034b01a840d4a0d57035901ad40da2069106af035fc1b2e0d16049b217459db410e1c124fae832d51678777c135813ee0b56239d03af98e828524052b814980a50078343b921dc16d140eef421cb1aba2f72181832100c0e03c1a3bbd8e671bc671d80a560777b17b90c0c07836398a10c05296c74e8d908532052f81dc183201dca8e4807604c7e83a180eca072804fb82d58ecac12450cb4c719238722e5c1cec075607bb01f501e2e89f78b4b073103a683d3c1ecc0f0e44fb91738bd9517b48d148d1f62e2ba68820022ed98dfe8ac60563815940e68075002028203c0f3087a25efc2347d71c21a4209f80b56237b810010922b3b744630231cdfb41cb574888730443781a2911ec4a828b8846c803c401db80e5a0e8f078701e388dcec302458d04ba05ab013f00bb495fb11e7859241ade86b8467f033fc1a4c0d3f0367036980d2c06a1236690c000ec0b87d62f301e158d9c85907a3f42e81e2d11355e5f02ff849a043000ec10bb6432d227dc8d2a85e205e3018a00c52062a0330839f80eb40bbf05ab11ac1171e0ed7425c8295834b31aca0d749c3f42cd31a5155d9024825d0b00d17fc2bd5235483b5d6352176a0800c5e6079f2176927420d6f435c233f819fe0d26035601ad80d6a0b674236811b82048840c42e8861c2111c2d58138e464a025d010018ca6465b2340a20582bf611286a8d0e8644378a1a90d208691467f81a040d0c068a70d13b3d020022ed98cc08ac6056381594080a080f233aa2e3c71c81d968ce2076542ed2e3958ed517980f3085da5eaa835bd0d709c4605b3216c919fc0cff0282014140a0c0d26036701a862fbd09162eb5092584a444a22dd438757245073103a683d3c2f648d4e467f035dc2250c40214ac05260294117448bb445d522eb23b1d8c723cba08008bb6440b812f812fc04c0039501d101dcc080e02f0812e88c708a56029403af90ee08b8f8bcd46364242c5ef875f22e3c8bcc077062f8012450cb4913e02ed317b9388c0d6f435c233f819fe0d26035101ab00d6c06ce06d301a180d4245f742a9014f40a7813ed0663224d98c0e0cee4517031180c3a077242bc9088d399805c044770255c123cb64844678edfd16be142618fc0644085901dc939982ccb0850019610e3c86d506e7068b9723c9ced08ac08bf42c91b268248a19690ab08a0f4507218d008dae4ca17fd17ba10dec7ba529613661a3e8691467f01a041aee06ce0362914e930a2b0fc203a8715471721b540db00dc70374261883d0a3b1d6d143cba4588072843982b12872f4987dc3ec3a190e948e97511b2c4a83b2a1e616d141e8a1a9c86a8467f01a041aee1128837f058c458ba15c1eff44214894412450cb48b97073b01d581dec0f7603ea03c5d13ee45a645ff040750e2a8e2e438c21b540db00db606e381ba00db445a703b4a2e3c345c41dc1570876421564295a157d168a15650abd175e911622510a56029401da55bde1e720922865a426b0299c0c1a430b228aa16408ac28b9702e6019881cec0756077b03dd80fa80cbe05ab013f0175c8d6f435c21ae50d748cfe067f81a040d04067e035b01b241aae06b50348834580d8c04ba05db315bc89448b8f1f0d8e3197a060ade4fde9642820024e9050488461541da29385a9cbd5702dea2df9109c04860206210685b342d588aba84ba027e3b3d85db213f0793604ba22aaa1774177e38c25807040045db314b48a8a3dd0456302b1c0aca075002028203c8a8e848511b0a34ea28e431b867f420f820022ed9102e074405df017842cdc452f5f0d898500ee085da435ca1a040d340d7f06078e16571183d43228baf4cc3b950c6d70d3148a08008bb645c790c6d8a38881703a202ef80bc238690b248e304181e05da604da31390c2adff208008bb65ee822b1c080b0c760ef407ba7c2309fe223ca2d3c09f844af15db9131089dc8485025c914051cec0756077b03dd887a4102d46b7a33f80cfd0f5208008491623fa110c088a0499039ca196976ee44f102eca1740198c86ce467f01a21d2241ae90d040d16748944a25f0d8247d092088ee0467812e886220491432d31385172e05cc879d3c9b226e01ee40eaa07797a9b040045db313207ba0897e04bf81d10101c05e1222fa2cd80bb48d6f6082833f876ea06ac035b0f5310af30dc208008bb64563015961b4c2ed90cb486280314818a80cc00661073f01d6887640ed75f0d81241119e0b67435a21ad519fc0cff069301ae0b21c2ed90cb48b8f2252218a00c52062a073f01d681dae84b988fd44a2425cc49f839401da41d8f0c6e0922c49b424c8126a1d5c10010922865a623fa2e5c0b9a0756077b03dd81f2c902d46b7a1ae10d748cfe067f81a080cfc06b603590345827481a28168ea10317b6a1760423d21679e4dc3ad82ed2696455760d6f4e0a1024a23b21cc409f8f9e687f24420025d11110888c04fc222f911218896840045db29ced0c2844651ee822b1c0ac868920800849142220111474889dc9364d0bb6432d22ef80bc2077a43bca54754e768d6f435ca1ae90c280cfe034081a080d9c0d7f036303319181eb3720f72073903aabd4d83dd01ce9ee8416a00b521f2a176c865a42f102f180c5006290315031581cfc075a02ee82efc0cb8065e03e8a1f350b504425076ba13f0579ca73b46230303d52928d7f467f01a040cfc0d2603453cb985c78f86c576e091f45cf9d648248a1969172e05cd077b01f501f3c8f9642d411014097405d846b7a1ae119fc0cff06b381ac8796a058c458ba2b3c15cc0b2742d0a3098186ec626171e0bae43b4a35bd0d7084b9067f033fc1ace06b21095859058c4c10010922865a459b10f05172e05cc073b01d581dec0f7603ea032f81f2c85a921e701da5097205d846b7a1ae919fc0682033f01ad80d920d16027e04e9087a8a8244d140b539149c040c5eab811e8ff8c13f0274879ba149c052907a3ab7783ce41005171e3e1b15db8247d092084ba04770753d18fc10b20bac0419c27042ed90cb4c3b14314018a40c540e7e03ad01f350b5243b2076ba2e3c7c3604ba577504b955bb04ba21d2a121409f90eae0800c3a8176d040045db30c4486c643684563be11827e10c4486368b8f1f0d8aedc092088cf020022ed986de3e114407017840ef285a902ed235bd19fc3cb5035602c5d0af2057a057b10cdc576e04fc218881001176cc368218da937c123e849044770233c86de3e1144bf025fc0e8805e103bca16a4820a05da5dba835bd19fc06b61ea625e282e041001176c8ac602b281ee50b523d5516cd0400424290d8c7c22840586410bb643a202ef80bc2077942d4817692c92136411e7871181ade86b8435ca1ae919fc0cff034081a081a1c0d26034f01a880d580d5f035b01b240d9c0da6034301a580d4206a506ab81ac80d6a06d10348835781afe0d1619db2303c4148edd608008bb645c78161809f8109402702f76508284311218db0c81102e097e04bf81d100bc2077945ab017692c9238692082c09b9f08a1ee50b5205da4d0c431983b283af9f08c1001176cbe114563015940ea0080f1c6d31da82002124508860444039ca16a4ad642e581cee0eae077b83d7c1eee07d6217c81da909720b56027e33cd8248a34981abe0d67049b21638edec1214097404fc85eb3dcd2a3b0b5685e5249c2174241fa17410bac2bf6387d4b24896b943e2f47e7a8aa5ae5e7e85da8248a19690bb496491a6ca35bd0d7086ba5ed0833f819fe068206870357c0d9c06b2068b033197b263dcd058f0f6d42ec0bef644930225db2cd0b15172c0e77075703bdc1ebe0f7703eb107287d7c12450cb4c1b7213322e5c0b980662073b01d581dec0f7603ea01254092c0f1747d72f9f513ee0606052b82bf8855284b920dfa442c5d7c12e816ac1d940bb142811c9804185761a8baf4365236590b500555067f033fc0d1c0d3f035601ad80d1a06a1035a90a410c860b7e42dea11f4837c84cd0af3040045db21400850a864102f23099d0c603b8b0201023785b3c100116fc85bd4214047e86bba1af119fc0cff0346035580d680d6f0365034780d5a0d6e20882164020fe04004328a1949175c85a80320818c80c604267420102b791e8411f940c5096d0e62074d077303d3c1ecc0f0e43db227dc0c0c0a576201424403c181f080fb4075d03a083c7d13ee04ba848f0d77435ea1af919fc0681034201a200d2806833ba52cc45c3393d485ab0e94df0e4e3cdc2e42ed90cb4c21f42f1018a00c52062a073f01d680bba0bbf03c7227dc0c0c0a57064fa1b291b2c8cfe067f834980d5806b606ab81ad4227038ea5601a2bf80b5005a921102174416fc85bd447b85798e4d1024820022ed983ec8ac602b282f1c0e68075002028203c0f108606052bc20c888aa584c2ec41154b2fc19690d9c166171d1420244b7812e022709005434aa33f80d0806ca0368418ea0ff231780ca4b51f0b65065a60fd033197dbc1b3a0c8005d011c9a8e58328c1001176cc1e6425f025f80edc89f703030295c72e68699469b233f80d0406ce0366418ea0eda1cb50c0cfb660d108d17467f01a101aee06ce06c7385e8298a42d820021245839488c60463811901d1e8606052b819694734393806633063918bc1c6d1b2d04b9091341a783410d1f4348a1a4919fc06810342035dc0d9c06c50366be0f834030ff820021b290d988cfe0341019f81a6c436608028492426b1064508c404650467039380e8c0e9e03a903abc1d6e075e44ff41a485ab33b7855702abc7cb644e2833e8a660743a12e416acf56283264197074b214a809f83e5b089c02d59f9dc13180a820a1e4bc984e085ff02d59d7e413f20c54235c37ea6f9e0cb48651432921901d3cc2ed90cb4beee457f104dd189e06280314818a80cc00661073f01d680f8007d803ed22d588272848505330e8e458068bfe0d17a293c0f4a89fe20b58ba300fa29a2e829d040142492293c0a5407a5479f2ba3047402e3f4d17037796cc686d5036a01b700bb4ae15035c2123519fe08ff024081a340d6a04a14413a2d9d0944041411bd049249b201941149e052a03d2a3cf95d1823a00a1022e7c1ade9d4f467f023b80d1c06b60246a61c008e0175508fd0ed7425c9a3082002fcc1822a41172093104a0825c840905ab412482002f9e482108816075b10479f08c1ca80e8904220e6a0751821104ba7ab10728425c8f57517fe0602632305240533014c01d0c874a425c8f7ddd8941cf40eb104220922865a45cb83bd81eed043a1f2c85a9821b0b5605d7235bd19fc0d7708193b0d9f3c812e816ad03ca0922865a465b818502c92062542ed235bd22448cfe044b834980d3c06c2049b2ce8461fc2edd196c860e75054060607101001176c9649207222b180aca406e0313218740cb49def1fdf8cc6a03805849ea2c1001176c8817025f025fc0eec077e020202038177c40bf0248b03088190951d46b7a1ae50d748cfe034081a081a4c0685068b021d832501186284086b84d12a33fc0d8209c7185d065a465b90271fc0412142c9238c1089f0711839a005da49b2077bc1ade86b8435ca33f819fe06810687034980d3c06a203560357c0d6c06c906d301a180d2c069d03528355c0d6406b5036881a441abc0b9f676d31c14e770d6f435c21ae50d748d76467f033fc0d0206820342034381a4c069e035101ab01abe06b6036481b381b4c13ed034301a580d3a06a103528355c0d6406b5036881a441abc0d7f06cb834580d54ceda0cb485da4b2481ae5189c8681066b3a559a6ca584908008bb6456302b1c0aca07be07bf81014101eff020d74b3cb03410f9c40d8c189a08008bb645af059b87fa885da46b7a1ae10d7286ba46bb233f819fe0681034101a101a1c0d26034f01a880d580d5f035b035dc0d8406c90367036980d0c0696034e81a840d4a0d57035901ad40da206850348835781afe0d97068b01aa88022848502961008c7e748ac60563815940f7c0f7f02028203c0bc03fc01fdf818996796f9c608008bb6440b812f80980077603bf01e00177c05e119cf8ced98024866a105222ff813fcce165560196a08008bb65fee0ff75097c097e04bf813000eec077e03c001010101c05e1075f221d80af20a660248a12490cb4b9710230aa091112e09fe18d7824d9345c095604af0115412ae04ae0250a9e7d196e3fe845ff018990ce417027fc40558428b015010ee4850362530a4f029501dc90ee084707453103269b3040045db22b180ac805650202816c90c64e5a608008bb65fdf22b18158e056505e381ef81efe04050407817780bc03fbf1fe0018997f823e5f51b0b70d82963eb685ff38e7862f1c47820022ed97e7684be04bf025fc0980077603bf01e000808080e05df017840ef2877a44ff0fdac1d7c8a661fc00f97d7f3e8a4f029501dc90ee0bdea171fa2ff85296fab67ed88bfe02ed235bd0d7086b9435d235d919fc0cff034081a080d080d0e034f01a880d4a06c10342834580d540876199e81185504886255992030b9139c0459454b85588248a31780bb486b8435ca1ae919fe0681034101a180d3a0d57035a81a141a2c326c056f021d80b6ca0c308c33f5f0cb5065a4242814b07182113e0e230e1a439a03f5703b8214c07eb00c4e43132a52c70b286151f38acbf8ef842ff9faac18c811ae14267e96866a02ed235bd0d728cfe0340834980d440691670b11e60687034980d440d5f035b01b381b4c05da49f681ae119fe0686034e81a940d64cd322c24ea8a1ade86b9435d233f80d02068206bb81b381b2e06c67c1f078303e101ed80eba0fae03a083e180fb20fb61f08a149014cc0530029701db50f408f4e425c8235c16ac3ca34b37071187e20853d031a0176937ec8558435c2145019fe71f2176c865a5f7e85d8117ae06255f7f233f81a4c0d2e034c01a880d9c0cc642a4817400ce4061e70770d1f7bf111e6032d21b381b4c0cc642e8015251eac12450cb48d2603670369827da09365e908cc69f4f0f9d87cf03e7d1f3c8fb9c0f06f9fe176cbedc58810181417fe060207778fb6050d6179219fc0d6f50673ecc077783dbc16acec36155c1138469321a510d2a8cfe034081a101b0e06ca035e81b41f42c1001176c85aa1f50a205c097c097f03bb017842c920c4e4313218440974065a54a58fad47d72866c7d053e831c2cae2307ce0f9c60a4805540527814a87d04077243b82fab0138ee1660bb4be6f19e5827f874e28edf426301504111e04d00a3c84ee9f28ac99509747646176c865a42f102f18189e06280314818a818ac06600330839f80eb407c003ec01774177e065c032f01f691f1e85aa03028af397938327a1dde0f6f7c1f3e6f7ce920a41c2ca185483dc1f250b54f9961dec0f7603e2af9447d741ea1e4dc10010814f9a6080084087cd93e701f38859243134f99032d4cf2c2ed42cd82c923e5e0c4d04090737af9443a0c1001102c0ea75f28875d83e13e169f30219d00ce411110bb3164d0cb51df00cb5077a430e8c704e06434990d288695467f01a040d080d87036501af40da0f83e0b54f1527c7c84301f0a81f251d4e04ba05ab0f8d9090a1791436d236d80e3019e31f1f89c34341ce1fe4cd6f85e09740b561f0a01f251d4e3e1c45ff0f8d4679a3b3a090a3e32455f366e85db219690bb495fb1250a59241ade8cfe1ed081b381b4c3da7466322f5c0ce23d930ec9017911e4c999058f822a39060ce171c3ec68b949be86e8484d19e39f0a22289f0a07c982d50f8480b54ef5e7286703a15fc0b567ba10bb6432d2c6f1206406525f020331918fe067202f222f7831242ed90cb4862e066b017910bf41892176e857a057b017a97bd811050e2b08d737cf0d1f4349233f80d080d77036701b3420642d0a5d8b065184ff04e08200af7745dbc37791bbe86f15b31a1b541b5c06d9036a01b701b9c0db70372868b9eedc15c40ae042425c2a2e1c091b040146ef21bc90daa0db6036a01c18104e8af60b153ca7025d0f725eb1c5cccbaa4357c0d640b1e7b6b065a5a6caf644679a3da10b37017691ade86ba467f01a080cfc068e069301ad81aee06ce06d3034587b66331a176c8bd72a5d049145db2edd47b4e8c2602f22c7c17a42216742a4824d95c18a2d2176ca9aa0312a67f83bdc85ed76ff0bb6430a059240bb4a9aa0cff035bd0d708cfe067f8357c1aee06b2058f152f99ee218798e6c100109228bb644630231c08c83d541ebcaf5700bb4bd550dfb21ae10d748b674294833fc0d0405ec036401b182ec08636430a29aa832d23a197ac8161203aea985049be074a42ed2f5541adeb8c645b3a33f80ad80634035b01b382ec08cc642e8216785c7bd598200212457a9a88c602320100da9bc14b1d2fc14b00c040bff4785075d4b093b0d85db22fbc322c67d435ac10c031a09bf50911052c048b2e97d304e347e79fcf512080284e044dfa2638131e042d0bb988279c7eb83c9c2db83c8248a35bd0d748d76467f01a080d080d0e0693034580d541a1642a402a3c126c88966cb336630e660b32c123e90a002408f4ad0ab4f0c25d1809bf44d3b07186e3a1b950daa06d9036a01c540de269be152e8f5655b212460800849142ed235bd0d7086ba467f033fc0d04067e069301ad80d0c069606ab81ad40d8206d1068b0f400126cba611b2428598114c040c5aa404b650800882f020d04619e61085951294cf35e79c35bd0d7086ba467f033fc0d04067e069301a581a2cf30609228bb6432d217692bf60d6f435c21ae5206416490e2308f3c227c0cfe067f81a044c26867e069301a601a7e06a20367036980d0c0696035081a940d6a06c103520f2f845943cc110c40331967b8225242ee02f5c0bdc05ec0b5e219d40ce43cc2049b2d9556c22d92208daf2f2796096c04a8798dd924e08fed1f442ed90bda05ec0b6d04915c3484e9059b624da0e068706436a836d80da8e1be09228d6f435d233f80d040d26068b024d908ac5b0217fc060d1e500ec340eda875d025cb85c82428ec340eba04ba70fb3a3622710491432d214d40a6c0a6e0537814e01ccc074d077301dd01e9e07b107b303d9c0928065d025d02d5878a23c5342180f1600f6cbc5a42200c3e034668ec7436a21b591b5e86da436a836b80db00db606ef038d81c8c071816fcabca95bc610a016fb03cb90f42a4274587827f82f1c079148f302ed9176e8698034f042a90bb80bd61d24217a90c34064972470f564affbbd7987c83b1d08800f564302bbd79e0b0f1347ab4299814ce0ec7587c87b69e24a2ff80c1a3b0d0f6d3c3b03db227f8755a07a145278190c0ab08d4e4354233f80d020d7706cbb1bc9e1a83b1d5e54adf603d0a27f9d56c2e3c4c2824df0797227f9e11c2d5c7852857a03248269c162e9104346d040148788c1c5104e8dce42b891059d568d4400f42891f4292823b80ab08d4e467f01a880a2c8a2f4266178b82002ef5d17fc06050e072180c2aac87b646bba1af10d7c84520533833f819fe06840344035380d5c06b406b78363c1a8c068302ac250800bb2bbd8557001eb9111e09fe1d5681e85149c05250763a3cb90c6c3bdd020621088084a08a70427010980a34879142c1a31f8159e3bae4269018842d0889bf431c29c5820022b580830058342dc85b4957004619dcb21558155c3b3d020021245777c88c6046381190125e04981a6c8ef082cdc062645db257ec0bc885fa08f33b318b3703139184e06126a7f0491432d2ee94775e8b9702e6040b563128d6f435d233f80d0406b603630b4243134aca9dd441005724a101202702209d31b8377e0922865a5dd1a08795950b0442ed414d41ccc0e9e03ba01ea01ebe07b107b3812500cbab7e60f5059261ccc073c70790491432d2ec280922865a5dc0214d814dc073103a6812e9dc4c261c0c6a283e09f8055846a721aa119fc0681033f035dc1abcc3da09f8edce0bb48d6f435c233f819fe0d5f035902c78593c18502c28176a0cb485d03be13b415d9f010010922bb5b44630119009740bb6432d259b8189c86264efb819c80bf43b61430915fc832d233193b1686ce4613833f9a8f4ed3c2c920bb64627218993bee05fa1c1e24a54184e06151c3d05d985db219692270963d434a21a550ce405fa034081a102c9206bd036804fdc6274ecf0767c04ba74f104ba089f3a44820021245118c08c702320ecac765a3b33467f3b31835a07035a9742ed90d6c0d77082a8b7f894a812e82ed415a87636065a5d8f031390c4c964e06138d4b919fc06b603670d4a066341b1119fe06b516cd0c66030902d9d189c90780d6b0bb6432d2317c0c62c7320800849144630231c09123a1a0922865a5d7e22e5c0b980bae46b7a1ae10d748cfe067f81a080d6c0d77035a81b1809f8b43a09740491432d2eab10a6a05360537029bc0e620e6603a683a780ee807a807af81ec41ece0494032e8eb981d8e84fc5f2b3ae21d69a10c009f8b7e60a480a660298829781e1c8f2e43d0a27dc5988b0fe084225ec9135c0d4e467f109982ed235bd0d7286ba46bb233f80d0206820342019f81aee0d5e036301aa8734417b243132293c14ae07a14787227f8747cbab907ab2ab8081ec416d0e2a8e2e438c21b540db00db606e3837781bee06e8036d2e0685133a3e827e0d3640bb48d6f435d2b3b119fc068206bb81b19057c2ed90cb4ba7d0b370ea3171f885da4553815581ade86b958e5033f80d0224010367036981b2e0cc643292b3780c6017920bb48d6f435c21ae559d88cfe067f81a040aac0d7775010cb64332b66d836701b041b2ee9de18bc34c642ed21559d34c3178663413f1a89c196963788652462f018c064d6331a0bb4856806b7a1ae119fc0cff06af81ac9557c766835cc347d0d228cfe0340835dc0d9c06c570bd04915be9093682ed219691ade86ba5557033f80d040d77036701b19550c365c3294e9492bf65c32749615fb1a6c8e90114ae072d0747b3e28816a3c5d14aee4c2080084f244f3210984cf4100109228443022208bf88190e4c02ed412450cb48a6f029c01d35cf1c2ab822708650483a8d268200a124128508dc74372a15c40daa06d9036a01c14104e8af6162f04004248a2ed90cb4859002d48e8110bc40bc60314018a40c540e7e03ad012e809f805da46b7a1ae10d748cfe067f81a080cfc06b6034681ad41a2c05b245b3a15b4081888de5b230249838e8842416ff04ba1cf00e79473fc07b603aeb9cb8248a196973d885360537029bc0a700ee602ed235d90d0806aa027e05ec914ae0f0e44ff05a55761410010922b9cb4205024b809f823b4729f075007a7b9cb824a0197461ea3c3a0922865a45cb817301dec0f760816a3eb91ade86ba467f01a080d6c0d770363040c809f80c4e4313230985a12c62608028492465b21758734e078303e1013f00a8234d942ed235bd19fc0d770b862131813fc16951cb90b8fd091a8dde46efa23fc090206d506d7012850da806fc03888209d0a24844e11d8a33782e74100172de04fc1cd0a1021cb841559c984100109228bb6427e0e5c1097c097e04bf81010101c05e102ed235bd0d7086b9435d233f819fe06810341034980d5806b6036101b380d0c069d034281a681a2c397303b7221d872e404604230a1235112e08ee049b2174408aa17a202bc89e7d0c80170214aeaac613fc8e820c2c64264768e58208008bb64563015900aca040502ed21ae119fe068d035901ad40b288b66444b88de820021245729e8443022201ce50b5204ba045fa1a211a2e8cfe0342035dc0d9c0d8e0819385e9ca1240c91aee86bd467f01a041ade06941ca2844e1419c1d550b5204ba2bf7393e43aaa16a40974d366727604ba05ab367b82d48d365725c44e20d9c8d9f467f01a040d9406bd20c30cc6454b893686b7ab82835cc34990d288695467f01a040d080d87035e81b41c7dc100521382ede134e17fa27a8b31208028bb7465b215040ac2b4df44cb0265c104e85ea42be8e429720a0470028101441091a8638032a03298085a0669433d05fe82492128571f28a9f030c9d73865b215100ac2854d054f027180cd2861922151649710d05a969b305a91c7a163d8249232d91b9c07210edd84a19a890c4e889422958637c86be487a141482eca1741a92c16a80874c6e61f1e85aa58071a1f0cb538d9425cb8e48437aacc82ed235bd0d708cfe067f81ad80d6a0b664235040150ba2e2360eca9901025d0e34c0f84a36f0bb50b8f1c6521580345c8dce436a81c780cb2862d388f05da435c233fc0d6a0b6642d92233c0c5a63ca181e93631aff065a457f03038620487884533812e8713c04fc04ff0cf0c0bb48d6f435c21ae519fc0cff034081a380d30069e035b01b380d6a0d5e18da2e274198c8b6642d92233c0c5a06340bcb87988218273e8248a19690ba005bd42df231f80ce406440673823b85c1887a244cf0255c13ce31b70f2504790b7d065a4b37031390c4c8615030e9df086272309c189c8626430a81874186e762e0bb492956a1d05da494a8d361b3dc2ed90cb485e44ec5ab0146bbc19f90d008683467f01a040d08d99a0e2a06f20200a2edd137eaab209c137fb0923044d08c3067e434021a0d19fc068103420361c1b3e06be06272d4483134d365a8b44a542ed4aad839c4e15d1caee0f208008bb65c1f2157813fc383c425f025f81dce0ef703bf01e000edc84d9555c8b31108720a570293014a01d7c8eef43c1a1dc96d141dc26fa2382e1a8b367b8248a149014ce05300297015611e9c87a0429e05dd849b4cfa42ed435bd3828cf0608008bb6425f025f81dce0ef703bf03af9557237fc0edd05da4248a35bd0d7086b9435d235d919fc0cff034081a080d080d0e069301a780d4406ac06af81ad80d9206ce06d301a180d2c069d035081a941aae06b2035a81b440d220d5e06bf8365c1a2c06c603550cd353cdeceda6ff4176a124caf3e09228d6f435c21ae50d748d76467f033fc0d0206820342034381a4c069e035101ab01abe06b6036481b381b4c0686034b01a740d4206a506ab81ac80d6a06d10348835781afe0d97068b01b180d5433b659a6a249812bcd92208008bb642428d9ed097c097e026003b9c1dee077e03c001010101c0bbe02f081de56d123695426b0de21086004400bc8a3bbd0da88daf436a81b600de80de71bcd22778138c05da4248a35bd0d7086ba4ed3233f819fe0682069301a181a2c06c61b5621185189c89460447818446d3c112d42630770832d217691ade86b9435d2769919fc06810341032dc0d840d5e068b01b180b08a824431322cfc61fcdbd00f06b7561bb8a17690cb486b9435d276990d02068206cb81b18189c866c066b0af000ca487704527813180ee4b6632cc70edf4b3701969189cb2fe0308876e90cd80cd602ed2af000d728770434081504098c0d9703292293c0ee4b663026ea26983b6a3679048fa8ecc248412450cb485d61b962277816bc166e06272cbf80c221dba4336033580bb4abc006b7a1ae10d7286ba43b8233f819fe0681034101504098c0d26034301a581aae06b50342834586d5885b81b970172115fc08761496201883872a2f870f43b7d0922865a45af059b8189c86265b86876e96e12866c066b02bf80bb4abc0035c21ae50d748cff034081a080d1a0d57035a81a141a2c0ade043b016d908c2894611bd065a465b819d03b4c17660cb485d60edd219b019ac05da55e001ae50ee0868102630365c0ca48a4f03b9213400b7004dd42e421bc50db2387e0922865a4326070f8345c36a945c783bbd2cdc05da4627218991ade86b8435ca1ae91aec9da64308833f819fe0681034101a10196e066c06930357c1ace06b6036101b240d0c069606af034580d54058e1b5e22778187e8b9f0573816890b048584445f01158126c84a542d80686d0b7c9d9e0322a289c2ac43b7d6d58b6ad03b821504098c368604eb227191bcc8de7436a81b601bbc0e2e6d01046d6d3d0491449b21155b244d440092088cf0b24831396d3207705b4f076983b7485d00bb3065a4336033580bb4aa9b0a1504c6130a290b50c12404a0edcacc4426ca14a00a4c0a5703b821dc90f0684390777a2e3d6254149014cc04d90edd06f4437aa1b541b5c071506ef8678c270459b8189c86265a89b6438b370d44db08410051b8e86e4436a836b80da80de6037a8209d138c089f09d51c3e345d0bb7465b23078183e061002f28331db2e4361c1b3e06be29e30dde4378a1b540db206d406e701b9562041f313b181f4223cc343a080088bf4230a211822cc1245126cb64850b302298099c364b02ac21464630a15020aa836475b22050a9aa5040084ff97b782002211d45a41494280417691ade86b8435ca1ae91aecb3e9067f033fc0d0206820342019f81a4c0d2e034c034fc0d4406ac035b035dc0d9c0696069781a941aae06b5036881a680d480d160355084a408008491432d2d551198c86740339019d4412c356c5691011b0128c05584206211850848d666114cd52209228bb6432d231390c4c85da46b7a1ae11aecb3e9067f033fc0d08067e0693034b81a7e06a2035301ad81aee06c2036701a580d4a0d57035a81aa859c835d5465b8184819ac066c061fa2fdc17ec05fa1af2880606bac09365aec85588200212456bac05585aec824d90a98846c02368103113fe047d0a31049144af812b02e042a99ae7419696aa88cc6433a882585a440558420021245176c865a5ac52d3180bb4964906b7a1ae10d72b3e906272189919fc0cff03408184819ac067e0693034b80d300d3f035101ab00d6c0d77036701a581a5e06a106ab81ad40da2069a03520179117ec05fa1acd080600b6c8936456f210700ba2082f02e02805108f805000a152d070200212450b80b58e049b27fd008f8040c42800105808dc812a0800846c0236858d5019410010cb485da46b7a1ae10d74acec067f033fc0d04067e0693034b80d6c0d77036701ad40d8c0cc64627218990ba006721aaa2825840fc8416020621090108e170209228bb6432d235bd0d74b3e90ed3233f80d0405dc033f034981a5c06ac035b04fb41a2c06c6049b2189942cc067202e027fd02bcc2ed90bb496490ed221ae1189c8bdf05ef033fc0d6a16da117eb19208c10400509f840c820021245118c04640201812e869b2d4de176c8c4e42ed21ae13b4c8cff05ef82f7961842ed90bb486b8467f8355c0d6a0b6645b3a17c456f419690d680d871a8f2313919ac2d9e0cb4867403390b7e85db231390c4c94f1167208e5461fc427435ac2ed90d6806c006c383139185c8bde05ef85b489d08a69c27487f765654821e176c9dd60cb50dc758ca2bb79a72a10c05988208707c701f200f148a660bc8a1b691b6c07181a63a196933c624a303cd217692bf6164906b7a1ae10d74b4d806272189919fc0cff0341019f81a4c0d2e035b01b380d2c0d57035a8345842520cc6433aa09699ff83e380f9034cd03c524fc1662432d909d484ee42b0a27190c3259f60bb48bb6432d235bd0d748cfe0341035dc0d9c06c60627277583134299813fc34c84d17270f9a63cd2f80f9285da4b24835bd189c8626467f035dc0d9cb3ca176c865a4e1f057ec0bb4964906b7acfa4189c8626467f01b38695ea0a40613112f87c3a12490cb487c45a35a678d0e2a8e2e438c21b540db00db606e3837fc1c8c06da0afd817692c92242d08500ab841ade86b8435d235d90c4c879a47a3233f819fe068203420cfe00a4a067e0693034b80d5806b6036701a581aae06b5068b01aa81e4cb47a0250a25582040853c1094acc58248a2ed90cb484a202a2024d90ac2854802e8815610a7a1da64663217700ce482e64c282bb703cd2247d092085da59fc03c9968bc999059fd2377d1b5c1b8608028f264cc8237791bbe86f04378a5d610daa0dae036c01b6418fc06d406e301be00e2a0721037081bd40e380701071f8ab842140065943168d0906850840d046f8636c09088956054f817692742056146b7a1ae10d748a7602a2833f819fe0682031f234980d2c0d57035a8345817ac21162041047642a2013b92c92599608028bb645dba2638131e0827423b217a90c7c84d1042b812880bec06460310819a809f0ac0a42ed259242cba0a8e06b7a1ae10d748c4e467f033fc0d040bdf0693034b80d5806b6034301ad41a2c833a0bb48d6f4f10233f80cfcab8208a0089f08ed0d6f435c21ae967968cfe067f81a080c68053d06bb81b380da206c60336ab390313435bd0d748cfe0341035dc0d9c06c629e30f1f4afd817692c9220af59d90bfe50650bb6432d235bd0d748cfe0341035dc0d9c1f1b4363033190bf2061e141b85e4830f06258e2b8cf042ed419691ade86ba467f01a080d9c06c6197f0cc687b7a10e192ac35bd0d7286ba467f01a040d04067e0348834582748c7da274ac6f608008bb6440b812f812fc097f02600395c0f000404040702ef80bc232b51987ace7c673084f9027f0cd351dbe854a022a84f18292014b80a60077243b826eb10a786f9a0cb4b34c465b819a809f8338542aa014b0149c0c0f43228cd3508703261423c82df9188c048842d8866d8200a124509248bb743110175864dc31ee4777a303d0860064c0b4a8cd3512ac09260250a6eb00a88077258c22b8fd0b7004790263037791bbe86f04378a1bc9091286d506d701b600db20db6046781b500dea06fc038e01c301c3e0706028922d780b94063d45f302f9c09dc858c458b21140089c1c430b5932b60923065a46632cc8c64dc31ee427e0303d0860064c199e8704509228552054b8a51c49b412490cb4861a0339019d40c3a061e0517015610ef48edf43b92153409a02e8c0bc92c6111bbc8503036a81be009f089c7022e045282a042a58279415580aa8052c0607a12450cb484380230a118164c2a748433901874188c092618fc22c7809d00aff0593844d8248a196913fc32f3597e0331964dc85560313219c80870046042c2a9d2112ae2abb42d80488827d0187831341969196e326c193721558414804380230aa8a8226c196964da861a195e033190cd4326c1974a14b018bc194a0cb4aab4196e215580aa80c4e50520335815bc31f902db21134121c118665b20779427e20a48200a196963dc84fc0218031390c220cd603360283c0ee085410263013811bbc8ddf436a836b80da80de6037a813b913ac888f044f82719117e8827422928d18248a19690ce4061d02bc8c7e0637024da0cb48bfe04ff0ca18198cb2ac192ba14b00c80194615fc32a9021c32618200a19690c340672030f0b4301dbe8783555a0678d0e2a8716436a836b80dba0dde037a01be464dc8556029482938189c877043b9218440a8204c602a68134009dc84dd427c21074085411060cb4b27f192ba14b00ca48cd6027e0c4e827e031390c22326e4296014a40f0687704cf1a1504098c0715436a81bd009dc888f021c0461821c31ee827e062684fb22f9832d232dc0ce406264623a27d861741001176c8ac60563858298f7a14900aac0aa602aa029580a58052905270c9502ed41e0d0c1a3bbe4e7c3dbe176c8d6f435c21ae50d748cfe067f81a040d040d26034f01ad81aee06c20367036980d0c0696034e8355c0d6a0d5e06bf834580d8c06264312a2ff817ae323442f00c6d0607c100109228bb642eb0c819097a04be04bf025fc1cae0746077381dd81dee077e03c0010100bc2076e43c1a1dc90ee084f20607a3b7d15fc04d0027f0a09108c285b805af0c8240b92280313cd0b8fd126c9758422b0174418fc0cee4f3f0e1f436c81bc4bc6c2ed92bfe05e445f7817e00922865a58f8033192c0c0cd618fc024d908d4806208f205d10b8104004248aa06c504884615403093682e823d598f50124509f82acc15e7aad9820021245176c8bc702028203c09f82acc02ed235bd0d7286ba467f01a040d04292f200b0d6f435c233f819fe1005435a811a85b341001176c84be04bf01db913ee13620c2c18960bc88c7f198d065a46b7a1ae519fc068103670365c198c8ce60ca3065a42ed21851609427dc956413f1881c40c8328c27dc2250b31213eec6aa09f8af3e0a9a04d00b509792820022ed9158c0ac70b07054d0ac306e84b4aa1b601c5c416e0b540c0e59890d6f5560a33f80cfc505208008d26434a2c66d19fc0681046b0347c0d00141422990d26434a233f80d020d1f03400505048b41b540e2a678e082a11360800849145db210240886044402f22772845fc2ed91eec102d488b05e482800509820021245176c865a425f025f812fe04c003950395c0e880ef6077f81010101c0bbe02f081db90f0687704302814a86268b13a18a5817651ade86b846bb233f819fe0684069301a780d9c06a10355024d9629e8552029e8331962b006323853065a463f019c809e40edf42a6813402f24907c346d065a42ac2283d152ec4f20922865a42e8824d91a4c8695467f01a100d400d4e03680c4ec0ab08a0f433b0317c663414f4b2ec1245124c04a214a5021d926c61a160922b129429e017690d7086ba467f81a080d420d1614960a0e8248a715c126cb106467f01b080d9c0da602ed21ae10d748cff034101a180d3a0d160230aa0912f440452022a82578095c0edf53cfa153409a0179246ef21b540df01a36427c231f80c3433ba0922868806b7a73a9447aad883e1218147b7c2d5987ec50515eec261c844c12e82f64acc44ec70d4e825caf95882da4238d19cab816fbc1005176eae8c17b883d590b54304c426602698134e04d003c8a13e8618a30cb0763a12e45f2a2ec843db237791bbe86f1436a836b80db206d4038a81bf01c3e0e3f0413a17a917ac04ca1734233f81a8e0d4e0bd9214a460b03cba345c04ba183083cb96182306b0f6d040145dba1c852c20391a176e8cb648500c1c5171c30ad084a013811bbc86f0436a81b600e2a070102f521585153c051e0334a31b94e2c10050ab230a80413a425080941249176eb092451f823fc09428546184ca13280bd48715436a838dc0e3c063e0cad0bb742702377960e0a9c5436a82f9cb04432d9610c04e046ef21b540df406fe0280814893f268ca6066fb0808200a2edd0994083f02f5241cc246c1005176e84e046ef2377d0de286d506d701b640e2a07190372817a90bea8420091b10f15c8d0492451f8245c11fe3059479d0605029505ec91a9c86a8467f01a045cd08d970318865285dbab8fd1bbc86d5038a817a917ac11e65cd104a9094305d603260428021f6863a0296a1959090a051d03250172508e81446176e8cb644dfa37791bbe86f04378a1b541b5c06d8036c81b501b8c0dd706f301be80dfc0715039081c940dc20dd6037a81bf00e48070103728387c1c7e2fa7025d013f05fccb02348500bbd1191e06490334a17a959b0bbee092487b657ca83b1d55c2aff4180ba1508094288ff029022858246c100509248cb642eb0158560020a4742902123519de08e60286011c408e0066942e42209d0942866e02e1012d908b4a2ea0802849242eb0245c090408ff0240817210942882742640144916dcbf2209248cb642eb01564153c054e0334a128508e0048d451b012080a20863c0b910f2e42808becc1d8eaae157ec81ed90a5406050bd921aa10d020d9759cb04014249232d921402fc70d1b22919538a8559054f01538122e04810334a1285104e8cde022704aa824922edd196c8c8f0324832980cd285ea57dba1564147c054e0246a128509500c2f0ce1049242b0a14810a8c8eca087005290bd9235390d5086a9467f01a040d04067e034883459567425b80ac00ab602ae868b81d8e84fc021c0be540f6caf940797214040a5205204bd9223b825401aa25deebbb2176e8cb642630be150c940c8f03248bd390cd285ea566c030bc21f6851245b78670824922edd196c85d6032c2291d538a84b1063b018e80c7004a142e4a17a90cd2894e05c3033d909d48620138d0afe176203b1d09722f2742b002ad80aba04fc05ab0bb211bbc8ddf4378a1b541b5c06d9036a037181bcc06fe038a81c840dc206f5037e01c641c7e2ee2178aabbb55dee07b657878ab7c09248bb742630bd080bd48649179b0291d138c04b1027522538250c100509248cb6431d019590a248c8f0253019a508ea8c2f041f04ee8200a1249196c86490523aa71509620483431c0215c0cd286202d0917b256f72a2d86a742d585d908dde46efa1bc10daa0dae036c01b500dfc0715039081bf00e320701027e0bb885e100f2e429485ec91a9c8cfe033f2f0e88502f0d89d22de382e2843ec0cb297584637acd185dba32d95ddaaef703db242805bbcaef446530323c0c92066942f52150c09920a1f451b85618296040c922565eca196ca9c5431c019a5153c0561450b852189d2adf985db214b02f6490c1435421aa50d02068206cb81b1883bc1005176e84cc04d30269c09a0082742f521e4517ac04ca02b90b9a119fc0d4e06c385ec90a58052903db23cb90c7405f543088313953545d8209c089bf44d30269c84a468b816ac04fc175d21b510daa0dde171f83cb90974ba0a176cae4703db2ba3d1bbc8ddf4378a1b541b5c06d9036e01bf00dca10d51570a12e85cca0f2e572281eb10bb48d6f435ca1ae919fc06810341035dc1b2e06c60819031390c4c9114061301eb90bc8854102630b8540bf4051243168c9e893b03cb90974b99608028bb746e721ba10daa06d806ef036bc1c5c2aa009c10bb75732a1b511b5e86da436a81b601b6c0dde038f039180e30179204dfa1e45099809a702f522f585cd08cfe06a705ec90a5407b645c790fb85db235dc215441c6176cae4703db214a82f648d4e46a7a1aa10d528cfe067f81a040d040d7703508365c0d8c103203132704c55c286e5436c81bc409c0979204c301e45141e861c20e90b8f0e662ae191d00b8fd1bbc86d506e7068b971cc2edd09c089bf493b21324134e423e08028492436a01b701b9c0dd7037f0389c24ecaae146efa36b81b6e2e1c0246a11c408e02e150413a12850f5c89a60a10244051ade8452022d033f821141e4608028492447f8120409428827444f12798200a124908e2091702380209d094289a6045b2cd282002211c23f433f80d020d7706cb90618296014a81d8e8f2e4d1701005098c04dd44d30209d08e21d99428e048d96620b75078747efc20042938149e05250763a1ed91e5c844005c7a614820025ec91a9c86a8467f01a040cfc0691048b2452c11ac10320a5208d70bd922459253e1aa2587e1a33093b2aa741bbc9758436a8323c0c922cd85831049245db217580bb48d6f435c21ae50d748d764f10033f819fe0681034101a101eac8d77034301ad41b2e0d16036301aa80c4c8c4e4bd9218680c22052416c803b1d0a580a4e029481ed90f428f2e43068b55d184c111402f221eb913fc05410263018700f2284d002a6813791bbc8ddf437821b541b5c06d8037c01c840dea06ed0380813e1214004ee42b0a1170129c12f2176c844016ba81ed9171e060d130a0937c1e5c852503d0a73300920accb0467842805af82d5545ef02f7c2db42ed9184c05e444ff070f80bec10f155c30401424922ed9149e052a03d0a3cb95aae859006130179113fc05410263018700bf40791464f213400c5a04dd46efa36b80dbc06f5037e013b90a24894f041f04518230ab550138e769a08008bb6461382f7817be18ad089b2d1d0b248821c0c4c8c4e5683857ec0bb48d6f435c21ae91aec9295067f033fc0d040684033f034981a5c06b6036701a580d4a0d57035a81b441a2c06aa16790b48059e60bb6432d233190cea0c36104b0179117bc0bdf02db2b48840fc1562092289470a812ac1455301550fdbc12450cb48b9702e6040b51ade86b8435d233f819fe0682035b035dc0d6a06c603132b42c627414b0328cb4205db414b032947ee45db47ef4fdd419692c9215fb02ed217401ade86b8435d24e8419fc0cff0341034980d6c06ce034b0355c0d6a0d16066328291094c1969415e20a3466323098186cb02a1ade86ba467f01a080d8c062650518c4e8319065285db24fe432d4115850488688484294f7861b031fc6774187431341159412410052012124a176e8cb6438a81c840bd48c770cd30af610bf0bb7465b21c540e4205ea464b066987232391d0db00db606d781ba562044e0c66341001176cacbe425f025f85296136a0cb4acaa1656a121459682cb1432e832fc0f6c8a57587b102d47d72295c955c4ab1154c0554052bac1989562295c14ac1db60c982ca7429212ac963f0b279585e848505c78b2805896b086205a9e200f8b2c93564da1ef5645c10055930882659172c95163da1ea9645c2edd0bd0b22e59182c8d16470b1ed58441db258443afe58441d9258441daa090a2c8745cb03d7d610cb2111ece07d558432c8143ba01df1610cb1e10a6a07b058430e9e075787e3c9564b1e10f5007bc583b2c2f42428b1790e780fa60816a35bd0d7286ba4955a33f80d0206820294014981aee069a06af01b180f388f4743132b1280f8a8585562e8584962b2c21820022ed920a88bf60214817910be4136a0cb48e6603d881974197e2c3d4294014981e5c87a15625078847ab4b0fc23ca2614480ea1c551c5c86d5036c0371c0dd01a2e55c306da4d13a4a385db25ec91a9c86a84354a33f80d02068206bb875fc0d3406c60ed485e4835a85b496128b0751d8e8a560bd9235390d508cfe0340819f95eec1da5205a8a5625570a56255905da4955a2a980aa8b06625588aa602aa029580a5081fa0e2a0721080e90ab82b0068b92c7e32ba3b4e35be176c86b9435d21a040d040d5e03631f7f85db277b80bc88626486b8d77867f019d081f42ed90cb485e205e30313c0c5006290315031580cc0066103a001d681d6e078103da01f000fac07d802ee82efc0cb8065e15e724fc057c60491556ca17690d749c7415921da689f721ae9253a06820ed323458e2a410010d22069a048b21229136e89b6441b1c1c852b829580a5007da476ba985079f4128954d41e3955ba0ed745330af0d0860044007c7a71205652aadc0bb52b7615d22ade15dfc14a8841c4d90193c07da55d3027f8576e049044679a5886e3a4230176e8dc74372a1b9931e086d5036c836d80e4206f103900428009c089bf4f0b865885c78aca87c7cade05726ab6142002741d171e0f8f42e8817653a9e8d6f435ca23dc19fc0681033f03578831c4d90193c07da55bc898503ae48f3e42aa0149439a007a54e660247d092088cf02852261856f686d506ef01c7809c089be455f90d6836a0373959947129594c2af82d2a68ba0922ab4655a80ad9d345c86e8436c038b833c607da464f2365d0d02068a035ca73a8b27a33f80cfc0d2603610ad7c0fb4ab49193d060d0cf1a3e3d0e2a8e2e438c21b540db00db606e381ba00db42b324e2509cc89f74ad24193c07da430683e3d55c096500cfd0d97434081ae49f74ad0c0fb49364193d060d0cf1a3e3d0e2a8e2e4717a1c610daa06d8036c836d81b8e06e806fb01c340db41a2e565d242d1570875c956163cfa5642a42d4e250aca52742ab820bb49c570ed221ae920488896034103458230c3cf90a0207dd49d08ab801f6e87e247e321f910fcc8fcf43f4a3f590fd887ee47efa1fc51fcc87f45585075c955c205250f4b0b8e065381950389405ae03f0a1f810f9a8fbe47ff83ff81fdc87fe03fc21ff40ff80ff707fb01fe80ff20fef03fb01fd41fce07de43f901fc01fbc07ed07eb81fa80fd00fce03f283f1c38ae1da447dfa4091112c0b2f0fb91d8208031dfa08010b871251a5ee955daadb894e9da68248a696438ae24da0922aacc049b234990d288cfe034081a201a3e06800230aa0ed41241245558805d94ec4a1ae912ae0682068b28248248a12b412bca0da1ade86b9467f01a040cfc0d263e3d05d1023c9d4f852b04d983a4218343af41d090c1a1cba0f068a670edd098f2197060609b305d0198d0b1e0b29065a46b7a1ae50d748cfe034081a081aee0d970363040c80ca286720c4d20af198d09bf44d382698b0541c79473c38fe21001ae208008bb6432d2a5850a480554029602958149c05291519a1978196e2a68421c0a9d50c0615ff51e7859240bb484be04bf820381ade86b84235044f847880cfe067f8a8f050488d0e0360830b84e90189608008bb651e781769410e86ba425f025fc177c068211e2076991a2c705a54c8a9720f8c8faf4306878c952faa9810c1a078354bd0eef54bd076e02e80a6982ecc1001176c964902e8017651ade86b8435ca1ae9534c8cfe067f81a040d04080e05df017840edc8770468701a581afe0d16060781899189c854104ff013184e90061114b7a824844b81185094a8689467f869685dba2f38179e073e53592a31425ea9a794d7a2bf8087029b002dc0a85117fc0bb6432d244f8534eaa1d4b24811851dfe0bbe062722258112e0cd63b75046a02ed269650d7286810ec881a440b088b7709110bb6432d2175816bc046a02ed244f8534e964906b7a1ae10d728461472b81d180eec0ef703bf03bfc0f0005e103c1a1db90ee48770467f033fc0d02088f044b876440d9c06b5034881de5198c848842a0827f8098c066a047709d01159e29e154db21924134e05c954e521b5438742edd196ca9be026f2138109a0275114e8a1b540e2a072102f5242800cd2863a0647865682eb01bd00e1c04ee42e4818444ff4313a09248dce037f012850a9c291e1bbc86f1436a81b640e420e3f0850065685dba37791bbe86d506d701c540e32261b0bd50ef703b921dc10c9209a7026329ab8773a9a785db2a67d0bc2a69e0eb2940e2eb0137a176c862545f70c4e82ed235bd0d748cfe0341019f81a2c13a450370bb6432d2a5a42c9205da46b7a1ae10d7286ba467f033fc0d02068206bb81b380d2c06d106bf83458198c965402f22303c1cae074603bb01e0d0edc877243b823bbd189c860d0308827f8098c054114b781185111e04ee437a21bd50daa0dae036a0377c346649da0860090e0270212951bbe888f2ccf0bb6432d22f180c52062a02ed235bd516c9c9208008bb6545ca12f4097c097e04bf813001cae0746077381dd81dee077e077f81e00101c0bbe02f08a52910de04d849b1869a949d076e86bf0361d49dc1ae10d748d76467f81a080d080696034e81b040d8c06aa11e22904860786268248a8f3c2c9223c404ff0a4ac0bb486b9435d21a040d040691068b02459128c11860922865a4218010e01dde85da46b7a1ae10d7286ba46bb233f819fe0681034101a101a1c06a60367036980d2c06a1036081b441afe0d97068b01aa851fe8cb702e80a4110aa404a4045fa9d200c4c8cee43200c0f832d215610cea06254df48c2e8200a12490cb48cc64335029fc0ab08a8e1468031390c4ca0a40308833580c3407794507819480ee087834298013180a82060d0b4a8138109428dde46efa1bc10daa0dae036c01b501bcc0721037a81c04214004ee44eb21585113e09c642590209d09a25a1217fc0c0f4e08219690c220cd60507819410ee086430298013180a82054c4270227781bbc8ddf436a836b81bcc06f504e309d682ed235bd515e8cfe033f13a4820021185504884480212840c8200212451ade86b9435d233f80d020682033f01a441a2c0461541221120128c040c4212890f944722d58080084915448211100e5a9a3352518a0911cbc868a446b814a4f8eca1a12742a0720800849145db22d582bf618d214342a0cd2c920d6f435c21ae919fc0cff0341019f81a4c06b6036701ad40d820d161412211852a1e0448044b0225c128c040c516508620084a225242f692d985ab15fb874322958ec3c10010922a83346b7a1ae50d748cfe034081a080cfc0d26069701ab00d6c0d77034883458126c912805ab0a09108c2950f04af0255c114c040c420c0a118509204880ec111e54859231f9387c110034668daf485921b6018fc0e46085005e60091027121d8d0400424522459084a798617ae18965048848a494f868a85ab05da825d0a08d181c0f8f07ab03dbc0f8a0eef0753844a10d7a8681034a02d5930e42d5823049c3516ac2803073783dbc1dde0ea7502f113e02302118537ea7f8e0af216fa0800849149d0817691ade86b9435d233f80d020682069301a441a2c04604230a7f18204089570453079842444100109228605030009fe9081004090221839f9366410010922a739139e09fbd0814081604630231c0910a3b9381d273e13cd09fad1dcc57fe0800849145db257fd097a04be04bf83b9c0efc040403b721e0d0bb4a3cf0533835bd0d7086b9435d233f819fe06810341034980d440d5f035b01b080d9c0da6034301ac80d220d16049b26eb008c0846142e88115812ae0455025701dc93b128b1e024423b7d0aa80529027f0153409a00770525189e7d4f588c7e05bf233b90b600c460593951f8200a5d6009bc841e0413a2158148e86fe46ff21b541b5c071e039110ac832d23319187e22f90b03044d820021245176c8926024a0176908d4113e0affa35bd0d7086b9423021185097a097e04bf83b9c0efc080e03b721e0d19fc0cff03408223c112e04a40533834380d3c0d5f06b381ad80d9206ce035a81b440d220d5e02c701221122c89fe047b02a980a52077243b821504098c2740457f89d2d173e0b76022ca2d9d13bc062d13a8832bd0cb28c8f055b815802140a0c10390a13790daa051d06fba61e838f238f90daa0dae06f301bd4eefc9d09188c2746430e8187822cc1969198c86450c95066d82790168422cc160d16ee2d9a0800a660176d0ef64ced0b36382b1e6f0bb30bb6432d21788178c0629031501d69392c1ae10d74929d067f81a080d820d160363030b808c086254afc0115461fc176909228d6f435ca1ae919fc06810341019f81a4c06b603488345808c084614ff18409108f2095e16fd05d102a407fd00b80a1670af3270703c521e380edc265b42d515fb8248a2ed90cb4a6d445e3018a00c520c56073f01d680f0207b403ec017741dae8f8f453305e450b54060506d7a1f690db024a30859239181e7c90a00bcc01e950a4a05da46b7a1ae10d748cfe067f81a081a4c06a2069781a841a2c04604230a9b5c204889573add0896022401311348c100109228b561365a1020081204430737a772ce0749b1c1d7c07650aff8ece8200229984d82840a040b057fc753c100109228bb65347212f4097c097e026003b981dce0ef603bf03bbd2f228605036a236bd0f0686d5036c0928c2164871e072301dc118fc10a002ed219651ade86b8435d218b419fc0cff0341034980d4406a1068b0118108c2a691049b212b812ae051a0bcc07728248a25180948142a4cec2672429a81dd01e9e07b107ab25e450c0a1c0e46d7a1ed91aee86d81251842c919fc0e46079723538214017b2429285e603d0c3dd80f8a902d488b1c0e9337a3bb82bfe1de24cc60f6f07c7092850bb48d6f435d233f80d040d26068b079c8230c1001176c95ff456302b1c0bb48583484386b983c521e20e07412454c7e07c8460701814381c8f1e47db235dd0d7a86be4657a33f80d020684038f21a201a3e0694034181b540da8179103b6290054c42555a15fc263c131b876c9231a47950c0c06d44bd70fb68248a987c1e3c9a33436a21b540e3c0caf07db240c948028d77435ea1af919fc0681034201a201a3e069403418118108c29fe33b2d15fb2251054102630a1f8737a615831d0265c0c3017d6345c90b61cee0eae089c15fb92650bb79301211881c9e074503a701d441d5c0758075b01d751d1e8e864753a1d2931a00a6705c7a59f92d881ca00eda8ebf03b603b580ecc076a076721d811d0e0764039483b3d0ec48a6712f789781494668ce170e8be208028bb752f2091852140867c0390a5a7c0daa0dde480b040145dba1c79481238fe4b8a896e02b002af82c9215fb02ed235bd19fc06ce12ea2927120fc1969196c84c60270237790de286d5036c85c3c0e420e3f10c401965198c86382c6d0cb644ff013180a8204e046ef21bc10de29758436a81b600db207210380838fc2140065942b0a18e00cf219a64b5c853405330f1f92cf211081c9c0e56039901cd41cee073d073f839bd0e82872d472f28b10088024df497f0401424922edd4aec84c1026101cb01d1c077503be83bf80f040ede43bc21e110ee2a22a0220026f91bbc86f04378a1b540db006d906e701c840e0206e5071f868b82140091f42482196508e0050d0250a259c13fc1586176e8cb642dc08fa4494024af1287895884ac68c57031603c791e7e8fb64657a27f8098c0e3f480984e0922125598200a1249088c088e03972397d13fc04c602a0975b85dba94cd1f4e0f9743e323ebd0f18879d44ff0131809c08dde4378a1bc90daa06d906db01b500e2a06e5071f81c184a788560032c219650c7405ea42fe25368200a247d092084710413a10b8162e8b570b878f9f8200a1249176e8cb65268294490a72053a03d901eb51eae8f2f44ff013182e1404e04bada37791bbe86f2444f81b541b5c0db6036a01c540dea07060413a17a913ac857c02cc0b179281894084a1c1e82493891aa13fc169502630914c09c08dde4378a1b540db206d40372a42d825d245f926f892fc0f348f3645db21969097416490afd817691ade86b8467f033fc0d9c06c111650907c13fc170f10c403cdd198ca25245ab82f5817ae0625430f01e412d72a0c242bd01bc928462c5e176e8560055f068b91b9c86e8436a81b601bbc071e071701381137e86584f0b865985dba3c3c0e5c0f1f43c681e15497e85600d17237390dd086e9436a81b601b6c071e07172420921d04280484e243105dba371c0e3c242d432ca1ba10dd2863a031c01b601b6c0e2e38d7246312328919c48d204ba122f89285088011e5478783c7d0f0a8daf4879a42787aba21883dc21f040f128440492304ba0b24857ec0bb48d6f435c233f819fe0d26036701b450ff4100509248bb742b302b381cdc0ea603d501ee10f7a0f7e07c3220780bcc078943cca8b34162c87034382a1c190daa06d906db037380ddc07210372838fc0de41a2e08500247d09208659423801438094288ff224d04ba483f07c64220078c839c2110039741d2108801d521e3c84400f9106594f11244385dba32d90c1c0c1e060f818400cd005e50663819940f98a43f0f1b040145dba3c7d0fb2074207d783db80f409a2e46e721ba10daa06d806ef036bc1c5c901648182ede0924893f025023f287c7253a116ae07d04afd15ae8390a39191c8e86d5036c036d81b8e0daf0374a42d836a837380e2a24030200a1249123e84904238811c09d342edd0da886da436a836d80e3c07180fbd86598b2488f3c2bf605d946b7a1ae10d748cfe067f81a080cfc0d3706af8359c0d9c0da60368834580b1c88e20cb0865943241c7d836a81b640e2a06f10270243204dfc1b991b6c7df61aee86bd467f01a041ade06942ca30d6f435c233f819fe0d370367036980da2222c09c50759074b21d792f0e8dc7437321b541b6c07153efb238f4451049145db2196914ee23d302f222fb80c4a8615066328f55154c0a9702a4824d90a00046d050721398252c2ed917dc56f2176c8bd702f704e8846f0b668cfa869d8200a37791bbe86d506d701b50346c8db704d301084413c14f8112c273e0800849145db21028102c08c60463817910912963a1aef053e044b011852254273e283e176a11fe733e11fe12860924848d447f88e950daa06d406e7049d909428ddf42a105988255412490dd40dde08890402093b4371d0dca86d5036c81b500de249da0ba006400328a2df9342e1b2a0bf40bf616ff040045db22b1c0aca16f608008bb645ff08cf5158c0ac702b282f1c0e68075002028203c0eca8b8f03e128dbc0bb4896f025c02ab8227090054693a33f819fe06b40365035b846c405bd432823178b2ec19691ade86b8467f033fc0d6c06ce035a88d880b7a85d00663231782d9419342d941245097405da46b7a1ae50d748cfe034081a080d6c0685068b021d808c08461444b040150ba209570b7d0491425d017690d7086b9435d233fc0d020682034301ad40d0a0d16043b01185089a894616cd04004248a2ed90cb4a2f8425f025fc0e540744020202038177c05e1075f22e3c0f068606027e012e80bb4964906b7a1ae10d7286ba46bb233f819fe0681034101a101a4c06ac035b01b380d0c069d06ab81ad40d820685068b01aa815bc08760230211854606044d4252025180b6c8c5e032703319185c0558433a86258248a1969112c22f9049b233192cba0957022b01900fe441854a8f412e82bf611280819088a8446c22c402ed259241ade86b8435d233f819fe0682033f034981a6e0d5f06b381b381b4c069d036081b441a2c22c65166813f0459422d303b603b581d0e076d43948299d165c2e3c14cc07d907db01d780e848b2e1f0c8b8f0ecd09fe4585065a45cf817404310331a0ec08b8f1e3f072845c78741824922ed90cb48cb642eb016384470226303b6a1d900ed40ecf5148210c03466858805878118108c286d4436b236bd08a4088f0a8781b541b5c06d803b4286200de806f9070b81c501c8c0cc65129219c417ae06694312a15140c32061a027727721169c84dc02eaa12d427c41005176c865a465b25c3c0ed0a18805ab8331944a4867105eb02f5c0c4a861a030f01d85418496b946ef2377d0de484d202bd01b541b5c0db6036a038580e340721039201c180bfc8669485001629194c0545030c815c40ce088274597022dc8a6c2ed90cb48b8f022001f392e1e07d250c402d5c198c8671112922f5817ae224e0312a18783cac2ed90bc88c2e05f706258200a83092d728dde43792188409a4057a036a836d80da806f8038d01c740e0c05fe42c52325d0ae2054d0413a22dc27c488b009c488d21d0c8b8f0ebb0bb650f8a84ac38f096c042f2222f817ae5d5a176ca20e0cb50ebf45c78784873781ee01ede0f8e03bc01f180e700ece47ab83bbc1d4e07c803aa084f517fc04ba0b24885740bb48d6f467f035dc2250078a4533013f10f94881c0c4a861505eb833190bc88a962b790bb6432d2311817dc061e02f2233190bd80a7e0cdb049145db219690ba205d0049b2331914fe06150b2a0189517dc179213fc86fa0800849145db21969431005da46b7a1ae10d748cfe067f81a080cfc068e0693034b81a6e06b60367036980d3a0d16066321740439a8c4605f7018780ce4067502f2213880bdc04e9422482259044c100109228bb64312a2f5c0bc88bef10b3a33b942cc0549049b211f9112c084708c30bb6432d2271c2bf61128081901e290f929c3e0d17086200bb48d6f435c21ae919fc0cff0341034981a5c06ac035b01b380d820d160663219c40ba0166945db22edd0cb4861a05f7018780ce4067502f223c9941720bd610608830908601791423021b590db4845206d7036d80df20718083584f88248a2ed90cb48cb702ed235bd0d7086ba467f033fc0d04067e0693034b80d6c06c2034b0355c0d6a06d1068b08594126c85d110b30859c0bc88bd70b2a218950aa40c3f422a84b0896a8bb6908c849185db2196914fe165402f22845917dc0cd60c4b040045db25081173e0d6f435c21ae919fc0cff03410357c1ace0d77034681ad40da20d1602c7084ac0bc88bd702f6017b409f81a254b2a216d914fe053d046f210580830118642229649025d017691ade86b8435d233f819fe0682033f034980d6c0d77034b0355c0d6a0d1642530c37057705a18248a2ed90cb484fc0313231390cd80612066b017910bf40bf6108b024d90ba205c044ab812b03870118208008491500c2251808d8446e0974065a4b24817691ade86b8435ca1ae919fc0cff034081a080cfc0d26069701a600d5806b606bb81b380d0c06b5034d03458198c867102e8013f0176c865a465b231390c4c92950ed32828c29e20675030f019c8186c1d9205eb02f7817be05f003e4a3c990a6820d203c5270f8419c9a2e105c8195433c68715471721b540db00dff07231c7b82002637d27a81f2c3b2904004248a70f8345c20b91060883090860046142db21060128c11362ef45ae6196c8dde437821b540db00721038084280e3dc12450924854d054f83d19094284a2049b27fd008f87f22176c865a4627218990c240cd602ed217910d7285fa0340a097830a1d9b85db219691aee06ce02ed244d4198c86b94ed3219c80d020bde06cb8c9e820021245176c865a42e8019c8186c05e445ef82f780b6c846e0236810313fe824da0bb4964906b7a1ae50c4c8cfe0340835dc1abc7f0209228bb6432d217692c920d6f435c21ae5252a1e2006272189919fc0cff0340819f81a4c0d2e034c034fc0d4406ac035b035dc0d9c069606978355c0d6a06d1034d01a901abc09ff0a7887fc1409485d002e882dd80b740cc6449b259500c280cd602f22806117ee046c028d040a8296c1245176ca014049b280c8408205e445fb017e82e041001176c865a4b2a02f7c0be00bde0663216d90ce4046c02e021031085204da2f6f040045db2196940440cc6461b0179117be05f005ef016d908d8040c4427811f409b414b60800865a4b2a0185019ac20184236010312054047d0a5b040042db2129508342b7a08008bb6432d28004198c9654066b0179117ee0bf602fd017013fe8047c0206214b509b49c42041b05b685db219690ce40c36030f07fd00bc8857902f80170108f8052d44cf84da8200223dc0960884e0b81040045db21969207a1fbd02f2230d8198c8614066b016c916ce883715bd04004248a1120128c040c421284888200212453c2c05da46b7a1ae10d7286ba467f033fc0d020682069301a180d220d16049b2118508c089570fe3844d82bc85c0820c0488820021245089009460206211e82444452082a44190399a1612176c8bdf05ef05b282f222fd80bf416f60800849145db219693f480cc64339030d83bdc8bdf05ef016d9090c046a046b01701126c840c442704b0820021245176c865a4b2a033580bc88bf602fd01701090c0479023d016d9126c840c420d04a5865b21bf80e4210f60a45040142492104408240465023302338127c093f025001d640eb8040e024e012783ef2176a0b0a8bdf189d0bb74c78218e00c7471ae08008bb6432d235bd0d7086b9435d24a5419fc0cff034081a080d300d770367034bc0d340d5e06cb834580d8c0c4e431327d310c240cd602f22187017ee05fa0eff01d25193c0754427e81d793e761f240743a11853e52860d03a421369083240aa176c865a4663218780ce40c3603a4a77b909fa05f005ef82f780b0a0c9e03aa21d793e669ed60743a14a414ac0e9643a4215040c1a7c5e08009f240743a11813e52860d03a4213690a4c0426133f1f174f49015040e9085281d2d0529052b03a590e90854103069e8d83489e24834081a4448b419690d9c1628454b0cc685dba17583c2c1e604f6a27bcc0ebc9ed60743a29380a520a5603a623a590e9089fe0263028791bee86fc436a836b80e2a072103760377c0e000e3e0850012f009bc856144d3814780bd4863a0cad0bb7452b814a8149e0748474b21d3113fc04c6050f237dd0df886fd436a836b80db00de6038a8377c1b7c06f6026f2269c09a005ea44e3013a913ac861808a30b8f0f1087548f4683a1d3d928abe04ff012390e908a57029301d7939981d3208008bb64f10817690ea88d6f435c21ae50d749dde067f033fc0d02068203af21a601a5e069a068b01b1808c08461462721899111e06110f4901d210a50052603a627330091c8ab60f4f21b540de804ee44c30136917ee04260278099f820022edd0dfc07150291214810c9204cc02f52136917ac0419098b04400bc3a77e5399804c63c0105d60242829380a520a56029601d311d2c874843af2131813fc0a1e46fba1bf10daa0dae039081bb01bbe0700071f04280097804de432c214782b0c1245112e1c54126d095e08c1040046b7a1ae50d748cfe034081a080cfc0691068b0245922960461420c040c8f1081d513c9685da46b7a1ae50d748cfe034081a080cfc0d2606bb81b380d220d9703630789026180e8745c7875e85dba76540e9089fe02ed235bd0d7286ba467f01a040d04067e0693035dc0d9c069106cb834580d8c130c0230a31390ebc888f0308878901d0e84400bc3a77e51b8e86e44c78217d00daa0dae0bc1037980dea75ce09229304267f06382d3f05da46b7a1ae50d748cfe034081a081aee0d5e0363103f82fa176a82002124522ba1e08089aa1b391b3e86d0467f01a040d080688034001a548a94100109228d8746c7233f80d08067e0693115e83a62149474b42ed90c4c8bf60ec88584821b15488bc3a405027041969189c86264b27018503bdc8c360663275d08afc2ed90cb485e44ec5a35dd0ce858a60800849146c3a363919fc0684033f034981a2e7752138c13aa14ae052a03a423a59088004c60bc3a634c50f430980c2844be08c29dcd08c104004248a5a9431be84614d140225c88c411851aee8cfe0d110cb6436a236bd0daa06d8037a0379c1c8c09c60334a186427642e9808ac168a0aa219a60cb48cc6461721b3919fc1b020802855d055f068b91b9c86e8436a81b600de80daf0413a227c277426d917ee189a3ae8331a0d709c2e0d7505da4b2481ae1189c8cff03608c2e82dea16f90a2a19162c92313a221e194a0a82053104cb0a1e84af093682ed235bd3b1c4aae09fa3c9a26c6357a0a5005260f2d0cfe033f13d485ab94e885db244f032d4122937e817660800849144630231c121e3a1a123e90de0240882785db219691aee06ce066325ec9350e86a842f801a040d3426de19fc1b3a138c13b238b407cd4e85a2ff8eb6c1520517c758d173e1a1c07c7a40750e2a86d506e38247d11dc753e3a9c0f8f480ea1c550daa0dc7048fa23b83aa01c9f0812234991a4e8cfe067f835580d6806ad06b71ca882e8869502ecc100109229d2c42e8817651ade86b8435d235d919fc0cff034101a100d30069e035b01b080d8206c6035502df90b7a8c4e4313212b008f8042804ab830b9187e85584e1401390133c13c6080084014249274340f1c99e3438aa38b90e3086d5036c036d81b8e06e8036d01241123e88cf04770739119fc067e069301ad820488b7f4251015d80942840c447f110382ed271e4e354725c0fa29d070e7e9cc082e8817651ade8cfe035b02df911dc047c048fa73303d2c71c90aa41cd00e6c01e95151e07944e752371d0dca86d5036c81b500e2a06f10d3781e39181c1c6a0bb50490448fa233c11dc1ce3467f01ad05b3c1a600d4406b603610146116fe8c3f02bb05924099c8c0e0c4d1ccc02482247d119e0481047f81420399e3cfa33ea1a86080290ec0925057608190bb746e3a1b990daa0db6038a81c840e4010a0032c243ec0c9217aa176e8f8f45ab8727c20488d264693a33f819fe0d56035a01ab41adc1ca846e3a1b950daa06d9038a81c14162e858c42bd015c02f5410010920891f4467823b80b688b7f456f210082bcc17690d708cff06ab81ad416ce85b242360ade8e45a2e980922942046b7a1ae919fc0682035b0345816fc895708c104004a10235bd0d708cfe067f819f81a4c06b6035a8409130e00b674236040c831d05ea8350850882b0a1514334c71c0248c100108c28460422a116186b7a706c35d4124538d89c5708122251cd2c433fce07c71182ac468ac2f5435d938cc06840355055886b7a1ae50d748cfe034081a080d84069a0363026d90c4c89df187f1c560e2b8710081244798693444f8e2a41ae82ec4100109229a28023022578114c05d84206235bd19fc19fa171e0f8f42b4069d02ed41aa90d080d760bb50af6104f0400420e04c5844b916a83410d16837421b601b5e0e2e0bc88678cb4ac10011ade86ba467f01a081a5c0d160258222fd108e503219fe0682036081b18185c313a2cd819420d7286ba46bb21a040d040684034d01b180d5409b74627213942ac4213c206433f80d040d26068b04091112e11860974703219fc349a171e10610f6d064019dd0c5e0cdb06b516cf16aa176d056816cd04004248a67f935081bf3420502058118c08c704978126037ec855405db217690d70986d4d12a445119fe05ec0368866d8244a176922161a4609229be5424a012542a3a86b84d12a33fc14fe069602350225c252c23d8244c11a450746c7437c49a9a2841049145db2196937aa85cd077b040b5222886b84c36a33fc0bda06b2164f04004248a2ed9375284be04bf01ca81dcc0bbe02f0854751ade86b8435ca1ae9344a8cfe067f81a040d040d26069701b440d340d7f068b01b18126c8c4e45d306eac375e0783462f019b50aa40479022b04b083260303d08705e8a149c6ada14ac086f09b10491432d26d150a6a05360537039981d3c077403d403d7c0f620f670da701ed9372c0f0e452b05a88d43c6e41149c0558435521a101aec50820f429b8c0dc5258e06bbc2ff822285082370e0791461f163482a6813f809a01b7507ab258d1176c8c3702f22180c2c9c8569088a01b150bb28681059f035782c14100509248bb74a1021ae91aec986d434101a1017ac06c60355018952f64861a029483cb9098c0541026f237790de086d5036c01b500df006fe038a81c840e021a33027c217a9214005614324812c8148e88572ced052c02ac25a150d528cfe0341035dc0d8c1032189d049145db219693656151d46b7a1ae130da91144d12a33f819fe05dc02f6817b0196e0d26069701ac830cc9606449b22c9d0aa4153702cf1660820021245088604450d901420832d2359c0d9c0cc6430e817485a3c2ed930da85dc2c410400429206c41081004090d8981cb514ce07414d1685da8bd521ac92f4a5f3a35be19f70b42a33f81a4c0d2e034c01a881aee06c90d8006bf51dcc07a14d43814b878743bd81e8e8a5f359b0491449b22e982a3a86b8435d233fc0d0406d10363031390c4a8c3e030e830dc344a9ae943b92297c0a5c641a30da90320894059510c8a053d0d70a299cbb4c5c310a601e82355819f70b42a33f80cfc0d26069701a601a7e06a206bb86ad835101acd0d6521ed92f64903221890fae4816a584888a41245126c8ba602a4011e009608458045785475176c8d764c36a1a100bb806aa0267068950ab08516429e89ff820021245176c897e026003b981dec093642a4011e028b4124514ce05320d4da3b981dec07704b42a547519fc0d764d12a34980d08053d049b21aa8c78c67dcd4bc1ae119fe06b22f6d0bb64b42a33f80cfc1a88078b83c380f0a951d4d12a61b52228853d0633817b4c3345050d42c5ec92250431225565476176c865a42f102f180c5006290315019800cc20e7e03ad01774177e065e0d1806870d3941ae134aa16ca09229a3e44931a688200a2edd09fc04e044dfa134809a2582a173e14204b24835bd0d728c4e467f01a040d6c0d7f05bf2303d11ec0a560d2907a582350176916ce86b8467f86b586b7a685c5bf42898092294204b24835bd0d728d764312a33f80d020684061f019f80d4c06910355015302828055844a389168a10235bd19fc0d26035b04091174c047916fd06fa037f01404290c100510fe043d104f052c09b2065089c504928c36a180888a432d90e400e472d7f044a08c30db6038c101d8d0a065a832d22e7c28408d6f467f0359c0d9c17880b430b9f0573850810b7a8d6f467f06b68292829dc2ac435bd0d748cfe034101b380d8c615e176e86d446d7a1b690daa06d806db01c781c8c071808500678c0cb097a1432ca1918b43c65e5176c99f842f102f181cfc67ae33e697b64359233fc0d70176a33e2872a337504004248a67ad088617aa4cdf17ce8ce0a67882f740bb646272593822be8600210d101a176f0bb6432d218a40c54075a05cf810010bb08d6f435ca33f80d02067e0693034b81ace06b606af01128081885740ce58225c81241245339084ac0b83040042ba022bc0b4484b042c88211c2c1c15a00bb496130b2d164e42b481b112246165a08008bb6432d21d101dcc0ef6077f810100bc2151d46b7a1ae10d7286ba46bb233f819fe0681034101a101a4c0d2e06b381ad80d9206ce034681ac80d6a06d10352034580d8c06aa0627218950c0a0c0e030e83319331e05680b2d10332c2f0491444b824d9174c17a2422b0160033028aa602aa012c10cda8634023e052d8248a196932288cd702ac21520095806450b8104004248a2ed90cb49904425f025f80e540744077303bd81dfe0404040702ef80bc2151d46b7a1ae10d7286ba46bb233f819fe0681034101a101a4c0d2e06b381ad80d9206ce034681ac80d6a06d1034281a681afe0d97068b01b180d540c4e4312a1874198c9936043b0303d3250049142caa16780b380c5e0336a15500aa40a7f029e81941126c88de0258216f05b3c1818324c85540293026bc0cda86450c94816550b2c8b3702ce02d7c2dec12452f440897126d0491432d2136132168897045f024d9174c1914466b815610a9004ac032286454164e8b370b810b5f16fd066d42a9014f4096088de02db2164416ce8b770b45059542cf08bf822604e9829a029980f0686060edd17bb45ff062b0c7dc14d014cc07c243030788876ba14d03ed42ed90cb498d442f1018a00c52062a073f01d68c75463c0248415202ac4371d0dcc86d506db01c840e4042ae304a04004a8ea35bd0d708cfe067f819f80d6c06b50c6f187189ea04608bd68400823694218238902f824925a542c2e84a14378a25d809005de6319c5476265c1bf20e5084400e5b0e8642200e8f85db21ae10d7286ba46bb233fc0d020682034201ac80d6a0685068b01b180d5417aa0bdb018952f64186d4302017b40bd80b2742cb216340b3c18ae020025ccd08c0840610ed0400420c05b68200214900aa81892420286278313e856e0a8ea1ae119fe06b2022505968c36951d820022ed90cb486280315015b4173e05d8435c233fc0d6406b52f59183d0c47a6094bdb41245176c865a4c3ea12681cfc17aa4358a1ac91acc97ce467f033fc0d0405ec036701b100da4616230dc840045db219690c52062a03ad054751ade8cfe033f01ad808188b9f057785bd8b09185685db235bd0d748cfe0341035dc0d8c5f1e30c81825164f065a42c6858b92a3a8cfe035c21ae90d9c0cff034101b440d8c066d0bc406258248a2ed90cb485da46b7a1ae10d748cfe067f81a081aee06ce035a81b440d8c11280312a1874186e176042f6817b02ca805b242e60cc68200214d40e620e6603a683a780ee80f4f03d403d7c0f620f6607b383d591d8e97db020626099171e05da43db235bd210a40ca304486b2467f81ae0a8ec2ed92ff80b274b17233f80d6c0d770894040c81e1c87b6422002e7c15de05d8435c21ae919fe0682035a81b180c4a8c3e061b81e452ec084fe05eb017b02f04177302db25f15119e1758448f231f811dc1702176c85ed0bf5216442c240bb64bea05d810bc889af06bba33f80d100d6f06c3817610c4a85a008c10bb642caa58b919fc0d7702f2230dc0c4a86c646c721a080d0806ba068b85e982ec419f90d068cfe034201ac41b0e06be2cf90c3702bc0189508a80d874a260b4685db21ac50d648cfe067f835dc0d8805e4461b8625820021005164e962e467f019f8081884220413a27f88a4c31390d8c8682035d151d828d052d820022ed9158c0564164f0491432d214d814dc15622c0e32be0ada0596420c05b5820021245088604450b2b1789117f0604067f81b1062741158230432d90da88daf436a81b600e3c0e460334a4280bacc1924878c1504098c04e0428925e306efc13f8bbbc1005087c0877104f04d0026304de86d706fc84dfa31f8bac416742cac18746634100509248465023302478743c2edd1b8e86e5436a81b640e2a06f102f5213484dfc1b640dca247e09a026fe080085480527176485dba1b510db490b2436a836d81bbc071804dfa17f42f5410010a480a5f03c32152008f0051942582109826742ed90bc88c0f46bba33f86bf4138125ea13aa18de19661bbc96720de305ee09d30956094304004248a2ed91ade86b8435d2581919fc0cff0341017480cfc0d2606b3835dc0d9c0da6034b034580d8c062545eb856d90bc88454022b0543c17de040c449b2118519dc84162b7704004248a2ed90cb4861d061b831180bb48d6f435c21ae919fc0cff0341019f81a4c0d2e06bb81b380d6406d1068b01b180bc88cc64aa3a11282a1e08970b2a2103108c089364a9b81548108e12c20b2016b5025d17068819044a078fc1860131e04e0497a89d68b6f85aa108008491432d2115808a8151d46b7a1ae10d748cfe067f81a080cfc0d2606bb81b380d2c06c1068b01b18081889364a87811850c4a95d22cd711284b52835dd0d7a86be467f01a040d080688034a01a0cb51c1874186e0c460b6a244a12d4a0d77467f01a201ade150308c10bb6432d257ec0bc885ec0b5da12452d0a8cfe0693054750d7086ba467f81a080da20d160b60211582cda24da2b4a22fe0cd290a0032306588b248625866325a1836742edd0bd496334b44871585db2180c0c0005e446bba1af519fc068106b781a50227054760c0606000bc91685467f059b8ad4c44a121ea4f522d1411822d0c35de148e96641bbd0cb6438aa38b90daa06d8038f03918214006694647065885dba37390dd0965b436a81b601bbc0e2e0270226fd131e41722a1e11860daa04d120fb06390bd50cfe06b7951d865b226fd1bbc86d5037c01c8409f085500cd30bb64b1701895164e8c3702f685e48b0ba11791bbc86d51b7f06d5036c81c841c7e42b2227a1b1a14fe19b622181766176c94f14312a2f5c617436b80dea13ba0c22313a0daa1bfa09a013761b5c375a0ba4331a08f212c20c3c0a9613cd04914a15065a8200a37390dd086d5036c037781b5e5846176c86120b150c4e889c05d9867f035bc9f743098b1f430fd198c8d86467f8d9e86c3a1b1919fc0682069301ae82270176a0bda313a184c056c164f16071b9d0603189d0aaf089c258e4313433f868fc435c693433f81ade50820ce219a6108e103222121896176e909402f52138120f81c561ade0d8702ec21670312c17b0336c33f8b10c19691a6e069e036701384198c861e09e50d6f0bb30bb646b7a1ae119fc0cff06bb81ac80bc88c260b2b04e044dfa134884a4165522461ae22bf640ca2292209e0daa06d806ef036bc1c5c04e04413a13282f541c542f541b5438f419691ade86ba467f01a080d9c06c62a430bb643000180c0bc891e61aef15d00af985da8200211502a1e040c421b0461820021245176c865a46b7a1ae10d748cfe067f81a080cfc0d2606af8359c1aee06ce034b034580d8c058e0312a2f5c0bc885f802d0a1748174c04540a8783319126c840c4230a19b0082c1296176c8c3e061b816801e4e84fe02eca35bd19fc0d770819017910fb28603053383e3908a804560a8d210f4a8142fbc67741548252c13400a9a09bf4a7e04f685db2196917ae061402f2233190bf005d20b4915560ad5844f845fc55f82b4a176a1abe0d6706bb81638a8dc100109228bb6432d235bd0d7086b9435d233f819fe06810341019f81a4c0d5f06b3835dc0d9c06d106bf834580d8c058e0819011812a368415061b81874188c040c4607a3319084805ec02d122e98126c84a40cdb04004248a2ed90cb4954242250225c1ade86b8435ca1ae919fc0cff034081a080cfc0d2606970359c1aee06ce0368835fc1a2c040c449b240c808c08847021202e98096085a242d2215480cea0592061b833192a2019b608008bb643000180c0bc88d77435f233f80d0806880341822fd08c084150433040c85db230dc188c05e442f685968248a225c2a5a8c370623054e519fc0d260a8e093683588176109228bb645d301670126c8694434081af40bc885ed164f0491432d217610ba40ba6049b234990d2a8cfe03420361c0da00625430a0cc68274044d853f04e885cf85d885d305d88a7d8bb682002100509228492433f0349808188936420a01288a85c17b0607c100109228454022b11ec8413a1b591b5e8dae036c01be40dd0108b29d705a00bb10452045703c9d09a209ee44dfa41f037c42d190c4a85f805eb85e483442345d19fc0684036703638176c865a431323139186e061d27ef04520457027bc793c47a82826888f0a702149029c214241dad04ba26db1424076b212e8080085da46b7a1ae10d7286ba467f033fc0d020682033f0357c1ace0d77036701ad41b2e0d16036301638298e841422370401424925230104e86d4436b236bd0daa0dae036c0371c1bfe0703039301c081c2e06e80a59a253812ec128609248bb64a4e0247d092088cf04a78128512cc0480025a016980fa0857e02c4a2c5d159e0bfe062721899186e05b645ef05e48249218880bac0b8f03eca19f426188a570527814a808a0078d43d221e79094289fe221d040042110103128ae147845c781f6526188a570527814a80f1a87a443cf227f8134c054102630275925ea137608a0040142492512c28c88ae60216010b815ec091f43e82371d173e06d502d0a373828828c3e0250a2a7c793c2c5d08c2843503c6a27f80c1a07d949862293c0a5407a443cf2131880c41249129c0ab6055f025d8094288bf46e7a36b80df20e1724410cfe1acf0401424921c0d0e0a86d5036c81b501b9c06e5083508278200a12490bac06d406e70375c1c4e08274250a10b815ee0af602ea04b689ea219f90d008683467f01a040d080d8706cf81af889ac17440ba050620b1884904382a1b64372c12e4a11436d838344e948b5414f0252c2e7c2ecc35bd0d748cfe0341035dc0d9c06c627030936466321a550d081b4221a610020974136149c104e8027ea940b04ff078d820a840c8a0493d489f7093685db219690cfc86804341a33f80d02068406c38367c0d7c112806272189909fa0f27430e018780bc88612198d13a5076b24f7827de078d49d093d489f405da82e885d98248a19691a4c06ce08b0093686b7a1ae50d748cfe034081a081aee06ce06cb81b189e8c12490bac097604bb812851b9c86d5070781c40173c166a08008432021a840c89e4816650ae213cb03eca4b4c98641834171e4eee1c1e87084384a1c290daa0dae036c036d80da80dce037201b881bde1244225b0401499c8247d092093ad02cd2383d0e1086d506d701b500e08082742170b178200a1249268484a8036a81b501b9c1069104f13a10200210d00862103223cc19fa08008adf02cca383d0e1086d506d701b501b9c06e4038204e381dac85da46b7a10d008620cfe2205049242e3016252710897604bb84a18200a247d0920842e02390827833a85588292138088191135820024db41dac85da46b7a1ae50d748cfe034081a080cfc0d7703670365c0d8c130c03eca299c21a61e3614cc0531029a01e350f3c87d94303018c80ca48d97434081ae42ed412450bac128e02cca1669159e0571056f84cb40bb48d6f467f03498126c84a205cf21c410e228712471321b541b5c06d8036c81b501b9c06f8070b01b900dc40dee24e3049242eb0371c99ec24d908d4245a0e200b9e44bb812a0248410051b8e86e5436a81b640da806f103828209d137e885e162f0dae0dc9049144ab02498253c12af02ed235bd0d7086b9435d233f819fe06810341019f80d6c0d77036701a180d6a069106cb834580d8c12b2096201e3525fe1304076b24c300fb2860d25e7065a4819031390c4c86524328a33580ce4331a0800891642452235811de103225a607d9430684bcc1dac852903cf2131813ae84e0437aa36b86efc10010802849145c78118108c2845204af0255c08ac044d43e82106025b68ae6057b0209d0da885b642e021b540c5a0c7e038f0caf858ba4a582d2c2ed90b6c85ec02f2217e017de170208028a4f029501e910f3c84c604eba1bd10dea86d506d701b501bbe082744d304dd824924aad14ac0528052b83b590f3c87d942a0813b10de886f5436a836b81b9c06e40250a25dc93fc13f41e4e845508c10524095381e350bb48d6f467f035dc2250464e14cc052e076b21e910bb48478035ca12290d021a460bb4840046b7a1ae919fc0682033f034588b24441070b435bd0d748cfe0341035dc0d9c06c6226b0e0f438421c250e1486d506d701b601b6c06d406e701be01c2c06e40371037bc938c29580a500ed643cf22e3c08e012420ae204c8047384218200a1381137e84c804d308278200a44b5130c1235076b249100f1a925b4292014a00a4c0a5703cf21e910fb2899602a082e3c104e84ec424082af848fc124523fa112804dba460c0d32869a42302118519fc06810229046641a4c06a8049b212900890055848a382a381e4e84fd13df04014249227f8098c098e0533013b12214082742ae8128511fc091f4246a171823b410050924920403c6a27f8098c098e0276244280f3c8827453b015640942852902110255824368cfe03440118108a409ef0793a22b8229a1f4208008491433f034981a7e040c449b211a0089004614344a1a291a2c8cff034081a080d420691035482839121e8558428a0500852b047f4225009b7434ca33f81a4c46720800849146bba1af50d7c8cfe034081a100d100699034a01a0c08c08461426c24664084c09364224040c8218012e8138e11e2467f115f8200a21f80878209e080284914249234981a6e069e06bb8138422ec078d4894046701dac887e021e0209d0da886d646d7a1b541b5c06d806e381bd01c1e071003700385c0dd011af44478114008c284a14344a460d12ac0976067f814900aa80526052b824d90d2c07a443eca23fc171e048e446784a58248a12490bac059942cd245a515be0b0e027e82e791e4e8937025101174126c85a5022a8152820681f4214ac118308c6046082492255808aa04a14793a13f488542ed90d7286ba434081a080d3406c622f9049142ed21ae50d020691048b2122908d40957126d0bb643452345d0d020684034d03638136c89b746272189917ee05f00bc90401421e821fc13fc0827436a21b540de80e0f0388045a5111e113e08c305d602cca166922140adf173d04604230a229808921032174e331a1ade176a1a2e454a0800849146bba1af50d7c8cfe034081a100d10069403418118108c28449044b111888941135857b05a58206211e824541288250c2638270415d82c2410010d32869a467f01a040cfc068a02062229c23043459221a176a0bc88cc6435ea1a046cfc124512de04b8126d0bb6432d231390c4c8c27030a81791186c331a13ae855c09db10851a9d069d467f868985db2180486fc1381137c84fe09ab0cff0d650d6f435c233f819fe0d5f035902c782cac22fd08c28846081909364453040c88680d77844b859486b7a433c35d4150825541ae50ca286811b2f054e214306820d750d97434086b982a204ec836321a08173e06ba0bb3058c436a8703820a0827833f040c865b217580a9c04b64523a19e02ea432d921400659432c231b8191e19a60d7c86840d0706d8072310a085dba1b6921d40db6038c05ea8238011c4804c32d90da88daf485921b540db00c8f038f039180cd28c6e0cb306040bc90492448fa124111fe08df094309b6486884d9867f0d87851f865882410171048fc219c10dc1032105c103219fc35be19fc068206bb81b18834417a909a8098e104f04c90264017a909a8209e0d528c4e434106c685db212e40ab08d4e435421aa519fc06810341035dc1b2e06c602f2219450bf4189a0da88daf436a81b600e3c0e46085006588850065985db21a781aee05e445f7017e4279410945bfc1c04214015860a821586196c867c067b8669867f8d9682640132484841b6071742ed90d440d770517219082f241005176e898e04c78209d0bd486da46db0718836a8715854f84a1834f10348295018c4841c1a046af4179119fc35de0c6406524507a365919fe1a860c8619460a4a145a1bbc26fe0daa377a09d08c4e434ea33fc3624313917bc194a19fc1b2a0c6217920e2a86d51b8f05e4430e0189909e48d87467f069e826905ea848fa23f8250c40e05db426fd107e042d104f1058176d0585456b040c85db219490ca28630032085e4826a05ea85dba18300c1417aa0b0a8584456b815d42f241001176c858542c22413017ec040c456b85e485db219f90d068cfe034201ab81b0e06be02c221899189c8bf605ef85e4881e862686c3862685db216150b08856a05fb05e4831323139186e0c260bc90c3e13cd04d1137f0bb645ff818082f2436b81b6e10860922865a45cb85d885db2179117ee04da44db214a0262c12450cb48660033089368248a1f141eac24da176e8c16030405ea860b818242f541204134c091f426ea1b950db21bc6176e86d4436d21b541b6c0dde038c01381182e17aa104e84a146d7a1b60374410010922867e0693010311eec24da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16020 20115 == neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16020 20115 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 1 (by decide))⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scIncC 15 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b86 : f 86 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 87, 88, 92, 97, 106, 113, 128, 144, 173, 193] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b44 b46 b48 b53 b56 b64 b72 b86 b96

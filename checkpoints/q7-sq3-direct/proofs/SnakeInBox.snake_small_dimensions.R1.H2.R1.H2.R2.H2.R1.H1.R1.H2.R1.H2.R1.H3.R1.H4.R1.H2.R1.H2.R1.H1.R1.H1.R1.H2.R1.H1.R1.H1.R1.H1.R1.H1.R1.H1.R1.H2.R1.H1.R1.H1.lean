import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114910844559503) (leaf 97316510998665)) (.fork (leaf 114910844559501) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 128105521160359)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 121510062301325)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327403610181) (.fork (leaf 64327403610133) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 118211661586583)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 66528440393817) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)))) (.fork (.fork (leaf 141304358985975) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4342025)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4243797)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4424193)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x564691fa2a580eb0077603ce83cf81f760fc607e714ae10a3c0a3e051f814800ad852ce45bd8176a77e41591a47e8a9603ac01d680eec079d079f03eec0fbc0fc607e703f3ca570852002b602b580f60d0be03c621528a17b42e2a47e8a9603ac01dd80f3a0f3e07dd81f781f8c0fce2945a14f8a3ba523f454b01d600eec079d07dd83f181f9c50b942ca14a6c0f60854a03c62176816f7426e13de0c5e294ba176a928548fd0f1885dc260a82deca47e8a9603ce83eec1f8c0fce27a5b7e1a91fa1e741f760fce2924142e5119e523f454b01d600eb4077603ce83cf81f7607de07e303f381f9e0b7b293981ec108805267a171523f454b01d600eec079d07dd83f181f9c525903c6221fca4cc85d5a137523f454b01d600eb40776077781e741e7c0fbb03ef03f181f9c0c5e6caf523f454b01d600eec079d07dd83f181f9c0c5e6181523f43ac01dd80f3a0fbb07e703178989d475aa47e8a9603ac01e741e7c07de07e303f3816f73e320802856442fc347ed082404cc026801d381d3e0ed703b681e780f4007a607a703d581eae51632895a1310098a04c604c7015a815ae1476478721a891a8e86a4434501a340d1c0d570358835b81b5c068c035b0369c0d6052042909a21fe88ed45204a74079542931482d0c501e01290487a28a390c022066d48146f548b8621528f4782eac8fc82a501524224e079543cd323f16f6c0be7144c8f2e8200b471d08200442074b03a780eb2075c076303b3ca2c60564446794781085c51e5443f811000e98875144c702a1e89c43af916fc4f8c15198c0fe82b54774a1808594a3b5056444c7145227bf54755092a05da05bdd0938aab513783a6347490c51472aa3960751429302dec899885d5225cae3f862f02dec899885d574b751c4477b01fba8a3ca0400ac8d18f28dda14800ad8516368b0145847f3c2deca0be516028cc0233ca358876103bf03f5c1fce910a43c8341d81b3ecf950f6904a168d3a12a41d2e85daa12704a14336338eda3408a9702a601f720bdd424d0baa469845d7017680880078d1c113a4c820022fbd081a04cd026701d341dac079c03d24e67824a815919c76842e28c3a14800ad80ad6a035040042b222fbda2ee840d0266813380e9a0ed603ce01e9016f64e6742628131815af4576a2dc8eb603ee03f5c16f64f8c2841a176010fe1fa2a2be087f043f11978870c439521a703d9918bc0b7b27c6312482b2215b2884541d83da42dfa83053f5d10ff38ee0942ce3b42171453510fe087e21c310e54095486a243450355c56524f8c45bf02f9e20e5417d0f0c0e9703b481e3417cf23f20ac88578075b81de41e7e0fba03f681fc4a274898e02b601e399e8d42eea2100b7b9ea50c5e02002176898ac4c7f2618024d9093484fc44fd21068084c4c4b081d040142fc2133009a004d103a703a7c1dae076d03cf01e801e9c5114288e0795a1a707a2a88d135803d14165016f64f3c42ea8a245092b3d32a222cf9605bdcf3c829302dec9e7885d502ed03c39132e087e205f85018200a15910bf0851e051f028fc0a400ad62872a133009a004d1026901d381d3e0ed703b681e780f400f4e03caa1e611e5cbd27287581e8916fc505642a540cd82ca011000a02854a27cb02dee84b543810eb207dc07afb41da32f5437916f74252a1b48eb603d8a2dee84d410050944cfb7285fa104008840446044703a580ed0075143aa23a99a18450c05e0221100132e2938278aa2de808e086f1489c98ec82ba0f010869c3afa9c76842ea03505d505bdcf1583f4a2dfa7b1d0d387dfc1289a16a84b09c774e3b454b01d600eec079d07dd83f1816f6509b42ec017681f7e878c42b233edc0a4c09971b31044d86d8007e1625ca28f8147e07c4605c8f77a78ac4cc83ae01e801f764f91a1075093678acf3c83a6ce7c820021591a1108816022101d79a1168520a1155089283b075084f7b7f482b23420113de05201bfa21d700ef007ec9d47507b43ae01de00fd84e920f635075678aa3a580edc8ef742204e3ba7b194189a0e28e96899904004250b3edca0c6cf4244730239c08e80efe078381da58648853e262b4c6783b74ebc875f03bde7594165282b41591131c056c074b81e380f0c0f1703c803c3a7c6540b0a06c50492825940a01e1e87b103ca01db80ea00f5f9da904cc03d0434e82b221480a08084cc03a703b5c0f3c07a026af8f0ea74e0100117decea44266813380e9a0e9e076b01e72733c15910bb20e9703b481e180f1a0f0e281403c3d0a4135820f480fd7127613e5c3c851a60a04a87dc8cbd04006810a1028102d0d3a9cf8434e42bc01d700ef007ec2742cf94a7e9a165016fc500a27ffa13300e9c0ed703cf01e800f4c0f5603cab3c5510fc05d91e1d0a9603ac01dd80f3a0fbb07e303f380f60cf15443f017643c653f5910fc4ff227fd21ffa7f453fa117760762077f01e940fc407ec27f48791822103a581d3c075903ae03b181d9e074c42eccf1582eccecb85f7a19b18d304fd727ee219440ca4067203b303c181e4cab0f0cd5438621ca9198c8cbc4e7c9d250ffa874f07b103ca03dba1a74a83c9f8607b103ca01e540f60076e03a801ed01ecc875107af8944510fe05da05bdcecb8220021f831f2075e07f383efc1d7c0fbe077b81e8416f646989d6505f84336a303c0c10067803b201d940f020f4f07e383f781fee0fff05bd815919f3c852002b613c550f6cce3b443f011000f2485d90feb4f8c21a701fd59c76c4cc42ed021fc3c9417660bac1529448c1a3574453e4416f64f8c9d474f8f02ed078da71da176008821fa208008564426281318131c4f7e43ae01de01f760405020401e359c76842e22034f6e67bda1dda7bd53dc828ec86a246a3a1a280d1a0dae06d38514916fc3a580ed2ce3b443fc37e8bcfa23981d2c0776077f01e041e0e076e43b4a1528867b0df20ac8857803ae81de41dec07de03f713d49131c147643512351d0d14068d06d70369c4a7505da899885d527a2a27bc9e9405da260a82eba4d141764555c878e42173ba6843fc431a7a1a12560bb417683c7538ed9d648441279e93a36762d3a343a6410050bf084d0026883a7c0eda0f3e07a713c746fe8c34e03d1214989d1a0f0e42a50265c0a02870547072383d1b8c06e606e781be41bcc06f8278f8177083642e18748a3d1e085c4f1603cab357c54660f0e443f87a2a1a718f98200a15910bf0851e051f028fc0a404efc42680134409a40e9f03b683cf81e9c079843caa3cb97a4e4efe4c7ca21f89da83c3a0a0486289d014ebe276993bdd0eba07de9c774edc271da3bbc0fc80fcf03d821e311eee87c4676a03efd9dc485742740218a0861207e145db022bc170c058421234e80431410c24859c07e145db259a83a633b501d7c85c52022b23fc0c500bb65c7f2cf882eb042e276213b2d0ea2874c42200b00d9d7e3afa9d78cec55601a192882ea04409d6507919d2507b043c62110058068fbf43254175824a90d3a75dc1ed674dc100549824eb3420801da01d7c875144cbbc04a758ce8083fa4ea38314138ed1dde07de03f203f3c1f7e87b047bba1528132e18b3218487e1862fc17582b233a489d3687b142900151018bc851a9d0c19b2869c05645bfa214801eccccee6740210b86f4694469d0a4d64674510d382dc0856442a290ae586053a1d0b28062e882504400fd1062e86f34d64421713a049cff3a0208811a5a0b8b24020c5c064a160196e082002159117de840d026601334099c0e9e076b01db00f3a0f3f03d283d3c0f544e67429001e519cc24e3b42174e57a72e339840f28ce3b4217031794de538ed9cbc05da0f0d044102ec07a1a720138ed0ac8a4e65508c4d782b2228f815ac0f2f52732ac3c088024e355088c21d580687a14372a1b981bec14891f5c21b391b3e868a034681a881b0eaa9a0ac8852005bd815910a8895c2094485644336b3591177605e002f081788178c0762077f01e000f4a07e203f601fb80ff807fe07ff019d09be8cdf803daa2ed89c2685da03c8a15289c384df3456bcde582b221478147c0a3f03e4a3dfd132e3662089b40b9a47e138350a9405c5247f9377c3fc415910f22854526f9a28fc1efe85c5247f81fe1115e0b8602c2016b50e40872146e301b900dc40e66071b044d8c59415910a400c5e02a24d8ca1a707f4a6f0a3178224e862e03daa369d0fe8868d06a3851d8176c4de503c8a2dee15ac15289bbe07f842df44b9a6c8935aa6c9c17e10b084d9a26d5b36dc0b42859002c8937110aec4dcb46e30399868c08c164483026fc0b9885044a8a072982fc21c140e500e7b028222e5d6f7a8fa20bf0b662181f23059120c346058958371827d60705039410cc90c302e5e226cb662489b216701ccc8e6746e301b900e50072c02e6224dc2e941005191e0b3f45a321644226c8631073321cd91b8c06e90390039d80dd005ad42d628e1832041c691c6c8dc603720d1810e5209060b9948fc05bdb7e182ea923f06fc28b7e05db07f484f7935ac91f837be262b0dee86fe887f843fa22de8176c05f866b3b31382aac093642c2011e40b9887284394a1ca91b8c06e4037301b881ccc0e36039102cfd316485ac4623cc1e82ea817680bb007f4446782dec2f3ed95e0cd8c99c066f850c66af43179bdd4dea58054a0400800856445f7b344d0af00bfe075b01de00ef40fde03f801014081007b14290031780a884d4003f422df80bb02c0746c32361d0d14068d03510367c28ec83fa0b284d1f42ea817680f1a88cf04cb9348508028b8602c208cfc0f788b7b031e0327d0db0868d034901ab0086c09fa485302698134e4355105e21f390b2205900825882683f5216f8fed415910cd8cd14426281318200a868a06d7036dc19ae8b7b80c10b7b428d040042b222fbd99dc84cd026701d341dac0404040781e510a400c5e02a20df251aae86ac4356a1ab90d14068d03470347c0d440d9f06dd8349c28ec4cf4066ba2dedf5c417540bb005da0467810d816f6a122080084a142b2332d9110c08870222011140e940eb70403010180ea0c3864290031780a88059405bd933110baa0bae02ed03a5d0ac8ba4424d123afd131e056a02f901610467e0752431e0cd7842e8946f48c7a10d80c8404d53fe9056461b78dfd1131c098f074ba10d817744c7f064fae9100c780ebf543c87528200212850ac8cc654473811d0100e080e03b730df90a400c5e02a201650991685d505d701768994049a345a7016f9d34c1591131e0be702f91112017deb98054450cd7828de843606d7227e909f8868a026a81b141b2c1ff442d201908e914159186de4c56263381da598ae898f021b0177098e88b4e02df444785f7a1b610d1a06ac06dd027e909f88cd7466b21848187e7fd217deb98045bd851bd511406d844fd213f10d1a04d506dd07fd1187e335a0ac8898e0933056464d0930d90bb408cf262eb316598b43b7a0ac8c34e07b32148262bc165098880b7b6fe9069e469fa1a850d14068d068f81b480db131160d12868a06d701a251a3c868a068f836dc0da90cee0dbd0cee0ac8851e029001ec80f6c0f6f261c218a0192e05c5218482ed97ae4171416f70116983a4c3342e2c8ffa615a2ed8869c91ba1aae86ad434501a380da50d9e0ac88b7b1bfa214780a4037c6476f03d9d0b8a40454314018b84ac83d9a0c284f7e0ac885d502ec02eb898268ede42901268d169c05be981b443124d522d380b7c4c0d26058f6682b221481d34c1001094284a242b2217e10cda88cf24d821478147c05200567015a415ac37c643db03dbc1e1e87ad44cb926bc93b4ca12258aa209c120c045425de812750dec8dee46f7a1be137628dc6037201b981b9e04e0027081be40e200715072b839981d0c0dfb06f301c700a500c16446f21640116c08c702d0a12c50c480c4602590156012ec85ea02ea22f1c0cf28bd70563017d514f606ce47af21a2897328689035101039122c12aa0944866d44878247897444b2865d6215b815bc0ac60fe727e810dec8dc6037c83a18863a12c6974620c54378a37991b8c06e60387038dc94261686116d2e660944859c148aa37180dc406f90733012c50ab0a4a2094485f84336a323c96508619030012dec522a85a146e3038d9858e86f9073703a180dc805710258a37ec1c2e0e7704bb217a818fe06794513219800c8a0519189f04a245f7a17e10c500622062312d88096284b225b2a1a280d9c0dbe25b3105e51a8e868d06d382ffd0c7405e62cdb05ed6cb104a1435103539dc3c2fbd0df286fa437e237180dc806e9037501bd80e900745021027f39134c04e002ba81eb996700bff432d018e89686868a03510353859e6417945e712d1036f617d6965419b61a6c0d6e06c781b381b5c052e4326223ed179c2a4445b305f58336a1b491b4c8da743450345c0d1a06ce06a78351c59e6417945e7017d517ae0d0f770104a26590a4f7d963031144258a45a0375417e1522a85a146e3038d91ccc06e4060b23759878c17e127be84e19607040142fc32c090920091e1879a20990ab00481037130d551b8c054906fd039d8522ab0f046170185149bc1005191e4aee42ce016400b22312b041327f39093a8dc7456f02a3c090206e414c021c001cf408c715424a148200a128995888dc6037101be41bfe49df44132305c0842046216782139013cc0f5e656d812c50ac52b62090218e74fff849d8251225dc12ac240142ac832d8959c07ae42a48241d440c128517deca2b02552a0010d9c868a034e01ae00da5288e0de206f6038d01d183f9c849d42d0a15d415bc057105478152408f20481031403d790f5cca2042108118811bc84492555b284d89f30dca09448bef42fc24f7d182e0614030a92a14096286fa437201bb80e58042d427212a550cbc0cbe02ea22ffd17ae4a880da504a145f7b2a19128c05ed2543a1a280da40bff43210179818ee1d020c99068a03673658a53b84a18250a25dc948086e4252da197894c44a73554221c050dcc0dde0216a1390945604aa5dc332998352ceeb1198e8bc702e481d050ba48dcf05eb8377c0bea842d4367213900d14069c035c0245e15ec1cb51cbc86e6037481c040e842a84198f04a165228eeb1178e05c905d3a1cb50e5c86e606e781c041bbe09874216a2f5c09c805f565158367909548d1703533b8685ef0aa110ba887014373072d8250a19b50ddc0700039601d00085aaa8402720331c174e85c90683019e50e8a86e9037e128ac0954a8005bddbb8685f7a35191a8e8d17034681a740d720da7048b82ffd197d0af608028c8f04132a6011b8e88c7037201c001c3c0e7a15421284c0c8c82ca481417e2080285f8458782c380b3c059a24efa37180dec29154fe721588118e091e0547812750b9449f404132371d0dd086e40374838780e58073605d3a30590c4c06250a3b05f864f5030591cce9933437202f780e58074006638ba782fc213d0085a8dde46efa1b981b9e0e1f0397014750c4a2e9e080285f8437101bb41ccca36a080285f8591b92711161e0b0e24e4a1bc51b8c06e2037683998567c8826460b2124008c50dca08e48471422b0231c08c4a636080285f8459fa2d19188e059109efa30b80c28118724da020990dc48dc6037887eb94664241808a8049d57fd84729c11364e82b2214806f8c87b607b7ba5782b23268d0a4037c647b323c3d53543d9e16f638227485056442b6051d991f88be72f3d04014251227bc91f084110473011d811dc08ef023c01d280ed80eee03bd03bfc0f04078403c28207c12bc498621a7077c82b221650925e0770451f925490baa05da03b521528127c86f646f721be11b8c06e406e78381c0e2a0e570398839981d0c0729039f0383c0e38113621a0017e10cda8efb52e02935c0b08495702f4120a9489c85cd432ea19e50b200adf030c051410cc414f20bf0a4d702c2120a96f0e17360ac8c8fc249a214f80a8a0541054301da90ee88ee642e2923fc17740efb4caca16100dec8dee46e301b900e2a0e660394844d80b9ab8a212272197015be28870a79052602e2923fc92040b7b5d2f05644292017149230857402a501da9131c05da247f83bed27d286f14379237991b8c06e40373039980e520e37039c02ed9a41c17e1920a85d502ed065650dec86f846e30373c1cae0e660707844d80a088a07426e830590c4c0590174f48fc247f924050c511ace16f64045606305be2184901152384159115ae056c2212147682b2316210a3c0a3e051f814840ad80ace02b482b5816f645c3246e215e01d6e0779079f83ee80fda0fdf2218a17680b8a40454314018b80fd2c430857546b242ca11d590baa05da2465323480f8007c222c50788a463a15c015cc057404cb8522577a40f27548307ca07cb916283c4c17e191048631031812260914648bd23d2a305923fe4f9e0bf0866d42f80329c0caa0ce70793a152886aa1fce437b237b91bde8dc6037201b980df20dfb039481cc01bcc43480c738c2fd17ac059e172f04014232811888f4a8f2742a510d543f9c8826426e02c3cdd8c12890f24854a21aa87f390dec8dee46f7a37180dc806e6037c81c381c2e0de6185fb2211118e08d714cf84b18251263bd4c3ca9884ac8487d03c903c9e43b410050a9411cf21aa81411140e84dc2db1040142fc219b50be0477c23dca15d415bc057102a402a38908a48082410237180de20de7038281c680e500e5f046f2115831cac828048705c49104c89df06e3a1b950dd086e4037301ba40e000744039b03059161c05a16425a2e7d4c1c19b5130eaa8405cf019e5196c1736118e04620c922277c0b20483c426e02c3c7bea140a0802a9804413211580dc48dc746e301b901bf4071a037a81cb00e6405a1424a120a90b9405c812ed066d42f83b0582c882778092405024216a28781bbc9d60146d0401425121b880dda06f9038703a18104c859104ef010b5092404b14c73a1bc91bcc86e40373037580de80dfb0707038dc8fb91f32080284a242fc219b50be0081e026e01150161e17030b892237913be06f14379237991b8c06e4037301b880dda06f906ff81c381ccc0e8606eb037ec1c2e07290398038dc182cc7cc4513a168518f60c2f0242819e517ac0b974258a2e7d5424100509448826582c224390b2209de025c816854a848502458702e58143e12654322bbac8200a12890cdaa9f904132c1610b2209de02d0a10b54a848502458701248143c12654258a1914863a25da080284a25ddd8920c39e2870546e301b880dda30bf5efa0f7d9324c8b0f04ef8209908c4042d4c7381248258c1005094491364318039991cce8734439b237180dc806e6037481ba80de20e1e073d037d80dd030bf42cf11e34540a89de027f47878200a128915bc09ff028011e08104c8454021022379090a447e0cda8c8f0231064cd23c88d0e0c8d054a04cb91b9177764770489b2a815167c0736427f01ba42066f12649061cf14382a1c191b8c06e4037101bb40e1c0dd6185fa1674166e4761426e11248200a209913bc04620216a479111bc98e708bba12340a34639608008bef6395215e415ec0bfe075b01de00fb80fd707ef01fc0080a040802fe01ef10f8ac42523a111c5c3c6d1cf10a9007ce639e8f0bc3f551719f14cef4c775a07ea4b952a0541b3c8d9f468b81a340d2a06c80349034fc10dc2c79449b21924548882228e4687a4088521b390d1406d20893c62d820031c508e02881703c083c1c1dbe877142e2901158608076942a50265c17751b92080084a1420502218088a0764040301714808a8628062b83258224e86d24345035f81b1e0b0602d446b3a367819b58dea8cee03d501f981e4e85c52022ac14c0c5044305c9346df237523d3c0f2485c52022a15280c50443005dd10af83fcd1b810f2c8f2f43c321528132eeebe239e114b0e78a4590cd44171635b412850cd8854d02a701e701f8e04a507c3a3dd91e2e854a04cb8f7dc540a0a0745dd11cf8a1891b188c5c8f4f03d501e5977a63bad23248f4682a402a388c5c840045f7a1334133e0799479b299ec8d70868a06b70196452bc1a880d7075fa808a8628221802ed971bd0e18872a43a7234a215280a904696232f11a608d400f1e43d083fb81ef68f9f6197118b00b8afa2208008bef61a7218b8099a099f03cca19653cbc17600bb43c7a0fd085d88cc7467442ea817600fd00c8f02f8119a80bb005da078f23fb81f1c8f7b44cb8a96d86aa1fce437b237b91bde8dc6037201b980df20dd606fd837981c9e434815228c2fd74e42e1e8cc6466f47e381f988c4f197e8cce466a233421ea8869c3fba1e9e434e0feb46258cbf466461a723d3e32cc1fd632cc1f700fd0aa12230eac07a32e21e70869c3efa8cb2078621a70f1e820022fbd8c5c840405fb01e850c5c463123248c2800bec988d4345035f81b0c40a1581345c60b9521b391b3c8d9f436821a281a2e068d034701a880d7006c506db01a540d4c06b206b7835fc0d900dbf0349034fc1b0ec2268c5e065819af246b1b75462c02e2c0458893a5bb91b4e868d06a3ad26824a850c408008bef630da15e40af407e85509016591b0cbe7d1b0f040045f7a17e1132e45f202e2917dd869c862e02668267c0808080f07a321e591e5e88af152db18044f2e079944db8c1492436861404efbee683362fa891b3c8d9f468b81a341afe069206c38dc0e04d41e841f1c8f7b6022a18a152dc2d388b8c45eb4314018b81f1caa5b1ef70cd74657017140800c04542020203c0f4287964797a5ca90d9c8d9e46cfa1a281a2e068d036281a541a6e06a60349010d40bcc45c94259019640f32847e04db82ab878b8096f4224bb8582281030954d85cd21b74868d06cf972a85f7a19b117f605fe0328019440ca40ca60338819c80ecc0f0603f883ffc0bf40f9643e0b163c0cd48db7436e236e90dbc868a068b81a341a3e0689035101ae00d520d6f06cf81a84541a0bee42fb23e9d0a9009b722c981fd9544e0f2644cb8486d09c804ee3e2304a15de98eeb43a741fea0baa05d802ed01fd91e4cbbaa02a5430085f7a19b1883a859422b322fec0bfc06500328819480ce2067203b303c180fe20fff05bd915d10a94052689ef05644793226380bb405450fc729ca50cd4862806dba1a280d4405ed140090b68200285d48a6c455522ab91579102c0b7b8aa7040042b2250c48a5e840c0783914fa19ec1d341dad14be1d6e07798a5f04004250b150d110c044522a5a1528177514d20ac88e9744c701768860c862805db10309724c15912862452f478390c910a7c054a02a401da50ee4898e02ed10cb9ecc41d900f0314be8a6214312298452f87673a5e8783c32482b2250c489fc84c4026302638131e056a0a3b21a890d1406940358836b816f64448228e0de708a0c5e7a08008bef42bc015e415ec0bfe07ef01fc0080a040802fe01e350fd4854a029302e184dac3bad1ba1a1ef10baa379828df0f3f03d501e194950079647a3215280a4ceeb616f644e8627b31120170c3d1a1c3e86e61bbd0bba89e544e62278a2e1888901faa77550c02899885da225c913a50a940b8607fb01fe619242e1878fd11e089c6857822662176a218c159117dec4c8226623f780fe005fc2217111200fd4c4d603c6a15150a34152817740584216382d19226ca73e60bf039990994523a2f3c3031569305bb0893c17540bb444a203c903c9c0f1a4324429f02b9c0ae205480b6f21e29896e2e494d1226ddce79c10050c5011364280073cc48bc23f5473321cd91e3ec2ff031c037180dd2058403c4238580e3406e8059fa62a8513c17e10cda854a2249218d40c6c0c6e063783f780c0242c721aa8acf90c501cf30b2887f9a24821fc2235c10050bf0866d61922329c0caa42c721aa8acf90c501cf31a23291784d2c42ff059fa1f090b22082661ac224180dd885cd46e78e56820022fbd081a04cd04cf03cfc1e9e07aa222e81e190a94446842ea90b1c86aa3baa567d0564622403d1988c08628141010f690ad0851a5390058421638b4682b2219b10bb40545140a885190c50444807a331118311a8bee605881a2819f406b116850285c176c16e212b2079685a7031dd28741b391b3c8d9f43450345c0d1a06a2035c01b141b6c0695035301ac81ade0d7f0364036fc0d240d3f06c3836e966f4ee983c7418a48612840045f7a15e00af20af607ef01fc0080a04080314379883512351d0d14068d06d7036dc1b4f0cee88230ff20ac88ad70a3b21a891a8e868a0346836b81b6e0da787cf437a869d0bef433622fec0bfc0650032881948194c0671033901d981e0c07f107ff817e80fec8b7e0317017604feec17f0cd1438621ca90e9c286243cc21eb815910cd8c3e5456b851d90d448d47434501a341b5c0db706d38335d87ce8b7e80c107a103f4433ba1f081e840fd00b7b60630b7e141010f7441f30d3a0800840d079fc377923810dd10c78463e542424ed0893a1b491b4e868a034681b381a8e147605bdb7e882ea82dec874886281509012850ac88bef42ec017680c520c570667819980f4207f507f701fa41e3c8bff42a510d540da48da761c790e1c0d14068d07c723ded1aee0dbe06a3851d80aaa38006192856d83d203f5c869c3f9e2862056461c9a1310131c147642ec01e840fea07e903f403c796f8e147202a5435a82002205e1bf417600bb40f1e42a54384a16287f393a3086f946fb237180dcc0705864d0524869b04004205438082ec01e840fea07e986f7081621a7075e820021030869c3bde0fd10dc241f21fa2580ea81e1b0f437345a70db1c61681e5a74d23d1a0bf0862486bb29c886cd06904349234990d14068d034701b480db00dbb8677436007bda2dec2b6216e00e79c2ff828402dec2dc10d72188e10b6132e1cf30fe72c6107f34137008b00589286106e24372a37180dcc06f606fb07460fe742dfa0bec62103a303a734fe3102d037b410050944a8240457861c1605c84b1448326b285a7016f818f4943a0b280b7b86492af448938335d17de866c4657833d817fe861c0c9b04014a2822099535a1c120d3c86a143450347c0da406de089381965843c1cd0eafc1574b2950a28856442bb45a710c290baa4317863905ea0cf3431942ed01da6188c17680ed273ce092a04412188274e118f4430c0dbb9a249803867e53a708c7a2172868a5ba850475224e86d24345378882b221515bf0c15910a8a0c570314a49da172b75082002128528e442d14a37a91611b5c8daf436d21a281a2e0d1f06af01b480d64069a2173a2258082c0468422f011740a0c24a0095515b04b35185f8200a17e10aec1d18437ca1be91beca9e61868237180dc806e6038281c100dca07340eaf8281d08580c4e13dd3a4c5a3f212c9d0441c690e3a8dc6037481b881ccc07083abf071a51c2afea837b21be11b8c0dcf0371039981c1e757e132edd0e0ac88a7e0a73044005db2e498893a369d0d1a0d4759d5056442a281769675412850ac884c4026281318131c098f0567815a815ae0440214730a90b6e431dcf2e41001094288e7023a81da50a4c429b077d21771ba1c2d38224e86d24345035b80bb82ded08e787d990a088c7a04d30fa3076fd0a2d0ed285266ea329ac094305644314018c40c6011365503839991cce8734439b237180dc806e6037481ba80e0a0e16071301c680e400e760377038780e580df60385038f80dd041812134226380ed237c7137c0f1f82b23098d0ed2854502ed37e1986002ed80ac8ba4c5818a2eb8841e8ab602b28159839e60f1f42c208c080b4c179e12328917866bc424a185c2a03d0d1406d21293a129820021005843e0c9f464f251bc0c700641032201e210f1296e21094a1a281a5e0db72119811a1116c0422028ea103913bc50a608008401422481050415e0b5e42d7210390bea859c021082f5c104c92230210212180b92078a42e8a1978cb6410011b5c8daf436d21a281a2e0d1f036901a980d34421320f384688250a12f809549654313505646103215a039e6066c4337019f819f6388670c541ff429201e2148b0c1fa20ee9068478fd075983f407884282ad11e0d8410010ac8b0b5122c215b50a820f1660ee851bd1b5c86da43450347c1abc06d2034d0141983cc845e020a185f8200a56c108d08827045b020990b2209270278042d820024195089a144446d7210580d1456c2837e28a860e9105e83c441591191e19a3436ca1a381af6056d4543015040f148f1644db82ab80a0284ee129ca283c196e0c7f0a23056460d081e2162ea840142b222a180a82078a478b226dc155c05014277013c181a415911aee0dae02b6a327d150c0541031c01e291e2c89b70557014050a2284ee141f04004200a128509448564585a851c82b62245842b6a2a180f14c18b42248225c082804aa4207225dc084204b14a7a88268200306110d140d2f0358811a1776451322b60946f48c6bbb2824a8a721dd54df28a3b4120539f417600c5d05d654163c5e089a4f860942875003b704aa877b40d48200212850ac8c099429f02b5815ae05682097a1108110c08870222011140952074a03a701d601d6e076203b203b38100c05c51bfa215140a820a86074ba3ab90eaa890720a99030a09b4305c81660ebf45db8124449ce05f8580b024f90dec8dee46e301b900df207150733037ec3a300c164278833184a588a7a541202b7c0ea48501463b026988c7d0280193e866c467d02fb91b3e91db815b040042b23037d11cc0e96076b81dd80ef20efe03c08201c824405450ed3056442a201db910fc411c5803972a85f7a3be981ec85f92084a36b90db2868a0347036d80da00bee42b2219b10a82066e031c833dc197e74560ac88c9f463b03b7d0a820a86029203b9d0ee48bb7048381244602c0aae04db824f90a0284ee0278303c8336303bc193e85c52051833e8815a2fba1b5c8daf436c21b650d140d17034681a381b6c0d7f06c381b4017dc85c505838a71c2cb412850cd8c0d3206722ef8177e110a550fa1b390d140d96534540b70f1d21d7436ca1a380da0110a0a18b0318200a17e109a004d1026903a7c0eda0f4e079721e6110fcf4a20bcc0c770b788bee8382a383d1b8c0dcf037c81be1d39cd9a1232273c60eba07ee1fe887b288943668831d02bf9215c15910cd8856a033f0bee8367236790da0868a068b81a380da40d7f036c8fdbc64f43619514a361e160e844e17de8dae4345036580da43a7517ff04350b3304004250a1714808a4072444301114100c408f20238cd6a03d236b91b5e86d843450345c0d1a06d206bf81b201b0e0dba066ba2fbd0cd88cf6067b832bc0b520bff4583bb8885f7a19b1193e8c9e430e033d80c72140b19af4047066b2335d42ea37e14250a15910cd884c4026281318131c056a2025a12a00f020f07202f833d864fc36b91b5e86d843450345c0d1a06d206bf8361c17de866c467b032bc17fe8c3e02cc216590b60274045a71e7f8336219c02f542f7b193f0db754528dba82b221478147c0a3f0290014840ad80ace02b482b587c4c3faf2019900bd11cc074a077703bfdf3d411081d2c075907633e7a9ffb3007d0ec2077e03d301fb41efc87b4488523f9d7f5286ce443f01a280f208689803d1431802b0d9e46cfa345c0d1a0d7f069f8361c1b743e4819af401203af03bddfd5c19b17ffc3fab43a703adc0ea487505fd0a10b87d880cd746dd236ed0d1a068e06cf81b600d880bee5f4705f6876b81de40edc8edf5fd4a21f87d8824da7b310cd646dba1b711b748dbb436f21a281a2e068d03470347c0d12069c035101aa80d7006d2069b835bc1afe0d9f036c01b100d42110a05f7217d97fb23e087fa10eb703bc83ee80fdc07e943d92a89c0f1c887e774d14311efe2ff2c0ebc0ef77d0104004250a2fbd7f6884090403010180948094f03a92fe8549ce842e024d224d90b3088fe42462fd510cb4052a05ffa18809144fec1085c087e0ffe188d9fd4bde0854b01d600eec0fc67cf53ec41f3f8cd78a188fe847d6e86a1468f81b7819acbec419af04004250a221c088a076203b203b38100c040603af23a9d7e840cd646dba1b711b748dbb43450345c0d1a068e035501ae00da40d6f06bf8367c0db006c405f7217d9178e0bd71fad8f5807edc0bef4336219e80bcc0cfa075fa1931115e06411fb7a305c7e1885b4061305969fa70bef82fc219b115cc1489437ca61bd1b8c0e16033d0179819f40ebf4326222bc0c823ee046230fb9909ba9bca0cd885480547072390eaa8eae467b82fbd0cd885e6067d019317e960bff4583818742cb42fbd0bf204ec02da014e50b308596424b0309829742fbd0cd8865e1f620335d1b6e8dba46dda1a280d1a068e06cb01b481b3e06d8036202fb90bec8bc705eb8e9d40cf405e6067d02ffd1d7e864c460b822bc0c8205b402cb215f8184c3ee01f86215d415bc057102a408e250eaa8dc61dba21ba80de20dfa023c8237912ec046204638a60109b810827dc207555dba211e47dcc89df1f79a13707df88dc60378837e811bc84620463847994c0410050cda86e2038703a18104c8679423102b1828ec14050e0a87064707237180dc806e6037101be41bac0de607278a289ad5c17e1191e1898460b24f6c319426ddf6e419b515dc05701248148982fc2fb5913be1245460b247fc94ac10050a0287054383238391b8c06e4037301b880df2070e06eb037981c9e35ab48f22a28908c494d617de866c5f5c21b390da0868a034701b480db20cf606578a8303264fa88336410010942be8a4473811d008ea0efe0403820381dee87715ecc212640a9409971f4d0335d0cd8bea1434501b3819ee2fba0d70065903b9226dc243684e402771d118336236e91b76868d03470367c0db00d26036202fb90bec843502cc216d156ac26dc14ac1dca7d108ffb7cf50bef5f3e03f9c7d00be28434501b487cfef9c619ac8db746dd21a29f15cf9047cde3e28434501b487cea3e2c19ad0bef5f1521a341b740cd75e5e197585dd83fdc0f90910a4367236791b3e868a068b81a340d120d7f06c3836e819ac8cd746570f9200f2089971f2881f6509dc121b44db8137424ca87d1430c8196950fc14c8197c2a1f432d02edc0fa29fce45570241d4d9c10014e4c30af449b29c640b3288366e07040042a501520151c3e28434501a240d443e2f5393024d90934be3143eca1f450914f89e54e42a835807079003c52f8a51b74868d06cf988d832c8cd79f10866c823e040e8336216507c3c86d2434501b381b6e2da317dd21751eae236dd0db88dba436f21a281a2e068d068f81a240d5406b80354835bc1b3e06d8035082fb9178e3e051eff21d381dae079e311b042e1288a21fc3ff8044007af81d41587cf7e81ebe075003b7188d9ee58f57c2862f7b609c84f6639e29bad0b43059102c80167024461cf14b81a231cc84c10050bf0bde2457b815f00eba0ef603f703de90bcc3ddc1fad3ddf03a903b7cc46cf76d1d9c0f07311b0bb64d5f3dd7474b0f6611774e9a27ba03c0402f3062350e94076203b23bb58c46a11080e94076203b23bd382ba015280a900a8e1ecc0f57c7b76bdbf47dd01f981eecbd801f0f188d422103adc1d9cf6be080285f85ec98f6c515ee0afa07bd217981fac8b8668b93da61e023dae9ed1875282f30f6940ee00f7f03e001ef9176c26f85c6f0ece311b3c040c46a1d880ec83d9a4378a2ed81b8c0e66089b0179971bc4fa40bcc3afe080084a14473811d009321da6080084a145f7a19b10a9a0eaf03ba81f310faa8f174537229bd0914040e4276211f00bf20a564fd289368336219780ce00bef42fc219b10cda85e6067d019310c82061c05ffa305c7ac48b86045784fa50de286f246e301b901ccc07211eb2a18d418dc522e0bf08c16489b2db0875f83be8c46c33dc33642a580eb00776311b04a245f7a19b519ac8cd7432f032b87a6c8a9f02a803cf80fbc07e407e781ec10f888f7742200f5150a900a8e03e6ab6643eb42fbd7a1207cd432d02ffd197c07d64277029dd0e2a871646e301b900e0a0e67774f040142fc2f46d09a004d1026903a7c0eda0f4e079721e550f3084401e90014050e0a870646e301b906f708e1702ac289285f7a1520151c079a56cc8f378200a128917debd004208823bc0f040785076f21dc12dc83d0b42a402a381dccad990ee93d09032c8ee69271226dc1c4c8e2746e301b901ccc0706089b143785f7af2b41ebe075003b701ec80f6c0f6f03a881ed40f5887ad5e78210b84a22bc0858070bef5e5c03d79157e3cba032c81eb979780bff460b8f390767e3d9e0802858405c3022bc79aa9489437ca37d91b8c06e6037501bc40dca047042313cc48200a17e127d2b2370378a1bc91b8c06e4037101c380e2a0e6606eb0305913ce0a7a5e6102099090ce286080285f842310215c0a3a86220b410bef430e3bbf832c815183d742fbd197c0bff460b82ed8767e2f7547b3a4f7d0b0805904d5f0bef5e4623b1c0fdc07fc07ff03dfd0f9284401e4fa1520151c07d256cc87da9e4e819643e941005136e0aae1e23a2afc09dc05014382a1c191b8c06e4037101c541c4e0a7a4298a12194da417e10cdabc73432b03b380ed00f0703f301f090880065903ea21520136e0aae052fa38991c4e8dc6037201be40de4148909f48ecfc7fb4f1391d6e075d03bc83ee81ef487c64b778f1a40cb23e7a0a9009b705570f17078a09489437ca37d91b8c06e60382838980e22f14e0de286f246f3237180dc806e603880389c1c1c0a5f4280a13b8294c4fa4767e3f5a77da3c041e0a8f0a40880f1220dd0d6ae2862f0e6080285f852918140539e2862404ef044d920240e66441323718090c0e2620353c3143a92eeb41d7e8caf05f7a2ffd0c385cd217debc2d32eb0bb6137c260185f7a18702e683bb4777f040142fc219b50c6a0c6f03e021f2908803c1644db82ab84ca40511470b2385d1b8c06e4037101c1889dc19647d341520151c3c071e068f02917de87cc56cc87d585f7a1d555b323aba777e8bef430e197585f7a1dc95b323b9e080284a2422302238111e0765075321d51088008de4378a1bc91b8c06e40387039981c2e11360c7622b780ae20a3644fd85108200a12890ae00ae602ba0ef510884088e044783a580eb2076503aa21100777e8bef4320818700a388bff470f219680dc824d5473391369de93bc19520948982fc219b50c6c0c6f03e021f2908801489437ca1be930de8dc60372038581c3c1028427f0a3782200eeeca44c19b119ee0cf60b9d864c837ca37d954820dc603730a8dc3dc4eeb475fc3b7d775a3bea08008416020a0a1682ee0c42ce7949be0c59c19b51d0eb3b66216913649339d18889b19fa8200a15910bf08578057b815f015f40afb030503adc0ef20f3f07ef81fc8180c060605bd8ec690a3c0a3e051f814800ad80ad603e323de90f64854a04cb82edddbfc30f82cb4b3cc25542f384b7c128911bc8465046385010c2bc19e833ccedd90c5011274317065500da487e943450de214d4cecdc76e63f5a47c6335e0b603b3f42ec065510fd2bb5d42ac01158090204a0581f237b90bd406e406fd8385c0e520e77039f01735624689b70cbb066d42f80cd687578bb4f46e301bd81cbe3a73449fa4fac17ac86fa448f3a8f82512323c0df2070e072b81cf01cfe3a794258a247809840bde05d3a1918198e84ee23c9172a540a81b391b3e868a034681b481b74b75e0944a996045781fa50bb028151d440cd6811bc88c70258a1be51b8c06f6039001ca01cf6093f425021244120e0fae47cf2b68817dc8bc705cba2d7918fc1976176e179f1d84a18a018bc062e03d921fa50a9405a1438d21c711b8c0dcf037c81be03a30e9ce674a8b4e1d810265dd7ec1749174e868517bf053e02a50c05d6a5405d8748504a142b2219b10cdab03145d701760748487e944f78ea1848ca2d2d0bcf0ea2063fa347e42d0aeaf1178e05e802faa2f5c0bda344d1d3ca12a91f5c8dc602a081bd81c5c0e2f1d39a12810df486fc448381b900dd20f9e439601d14154c23f542e8a19e50ada865e034301a10156e07c6452302bbd0ab485081d6021a281b6e0cf60cd306d20b2f219640c72e2820944866d581f2241c75368dc6037c81c400e2a0e57073f83a1874f2ba734258a14a01bdc8def44c30247817bc06e4037302e9d0cf28729038c0331d172e8a76467f81a0413fc2bbe0cda85f0037b01ca01cf63a73449fa4fac172e86fa448f019750dc80ce6039601cc80e800cc705ef85d18240817a581f41289460285c0071b21c7163fa86e406e781c840df004a04b2d812e42d6c12890df20e5719d384b1832102c5c2dc44418251410050bf0882645930231809202cf04c7381891884431dcf00423981dae077603bc83bf80f020f0703b723bdd0a94052604cb8c42dba8412891d2c04ac1892350d8251216380b8430eb54bf2cf2812ac091e02320c44d15bcde8a1e3c874c03b481da81e1c078e18923657863b9d38863b8179921641001094285645c552151072ec39dd1d13a1108110c044403a501d380eb00eb703b103a5d1d7e875e5c56216101b5ea33f068b8e0d40ea486b26d413a074ab30c2d428e405f54200212850ac8b83502aa82f3c193e856d436c21a344158869202170e84409548807040704368250a1289129c39875a86a255c095804ad025701329accc12850ac88bef43362e600624839875a86a12c871588dae46d7a1b610db2868a068b81a340d1c066e1c1a81a240d4406b506db01aa40d580dba06bd81b40095485f5467b819f83a4e856d42ae0293c2fdc9fd202fc830fc3f2c7e4e0942856445f7a19b10be239b6064fa32797384063c1cc00c490730eb50d4259033ec19ec06391094a1a281aee0db702b6a19a512fe061c120984aa822101d280e9c0758075b81d881d2e8ebf43af21610467e063c0ea5040046d721b610d14068d034901ab07326844203a501d380eb00eb703b102018080c0e97475fa1d79086c099702c2021fc467e04fc44fd21d49134e04d503aaa7fd10a9209ce1ba0a291c753c10010ac8b98b4403820387300843602aaa5cd8e812c4900964350d078f21d300ed4078c03c883c380f1cdf0211cc0e96076b81dd80ef20efe077d23bdd0ed2a8791dbf04004250ae4410be239111c55a11d008ea080704a382538722c8dae46d7a1b610db286da43450345c0d1a068e068f8359c0d7006ba036901b581b6c06950354835fc0daa0dbf0356036e81af6069a02c10e4740ac88bef42f60e4b4114c300f4235216d408bc393d42fc818e4195e0c274bf7233f909f005650a6d056445f7a2ffd72660669461f832f809f48abe0e7c09b682b2219b10cf8066402b6a68c0310c159117de85551c00215b5195e066405ffa68c009f485380310a2af90b6a046842850a2f85f7a19080c8805b605ffac03d09aad3c64252868a034a051bc114c901a4a32df3a721ab7ce4aa7b8ac8200212850ac88bef43362e2ad11cc08e7023a83a581dae077603bc83bf80f020f0704038251c1df48ef743b4ae2b11b5c8daf436c21b650db4868a068b81a340d1c0d1f0337019e8706a06c10362836580da40db6034a835bc1afe06d506dd035ec0da0069a02d2016080bea8cf7033f019a50a58056d43b922ad80a9209071056210b87196196e45f7a17e528e4159117de8641030e02ffd2fdc8c170613a14c8156e09a6026a81dc51dbeb00f4291022d871689d185447a37d90a5286e60e2305f84fe30bfa8291a8c1646e30629d0e1c9026706a327e48bea6f21dbc07b203ca81d440ea0076e07b32233dbe7c32dd379c138021042fbd1b5c8daf436c21b690d140d1703468347c0d1206a20362836580da40695035301a481b74069a02d202ffd70488669430e030f8313416e20942856443362327d1b5c8daf436c21b650db4868a068b81a340d1c0d1f034481a880da406950353036fc0d240d7b034d0e1990cf8056d44bf812a9313404685287a1128c2fc15913708b80002ab38248250a159117de866c5c1a8327d1b5c8daf436c21b650db4868a068b81a340d1c0d1f06af01ad41b6c0695035481ac81b740d7b036801a680bea8cf705e7819f82ca8866942b6a15740ab804be0283032fd149e300f4234217e43fa40a17444b04da85f7a19b119f40cf6031c817d50d9c8d9f436821a280d1a068e0369036e80db20bff497086698250ac220255418a018bc1127462b818a4199e066603da83b780f6007b203ca81d440ea007b403b703c3d1ecc86d246d3a1a280d1a0d770367036f81a8e3805463b81798de443d9d0b0837ff1c0008cfc3d64b9702b2412850ac8866c45e7819f80954856d42ae81eb54a220a475a4537e7462f0449d0ea007b403b701b491b4e868a034681b381a8e2d2617dd056450ba8df850a88075003b7303183362df5417dcb7d94345036b81b6e2f7a193f066c4369033dc28b691f20d9c86d0434501a380da406d948f925116caf04004250a2218110e11a223121a8a0ac885444ba337c328ed0564451f814803d641a890d140dae6f732e9742eab64e82df24708200a49342fc4b3d435342df9b34c16f8cd1c12890df24a62080089a7027d27e1c13f4840e420a810506e848a164527a139428341499874c159128a48a871588a1b512812555a0c94b00e094484714378a37180df223c24a61076407a783f1c16f6b3d20ac8b75944c702ed86f0c0c5e03d8ab9256f10868a0802a2f3817dc8d9e468b831dced441b38b9541970c5441285128c376902e285d290d9c8d9e46cfa1b450d140d1703468347c1b6c0d37069f836e80d7c129c02b2219b10cdc1d861679232fd0912055c024ca73e047f415910a3c0a3f029001484192c064a03d8ab00d10dc8691468b81a540d90045002d42e3783c6a72546ea88c5e029307b1862f01ec5132e05dc15118c37d3f9c859102c801bd90df09d3606e30373c1c0e0e0f04f70a0785c3150e84d38a5682b2217146cc436f54263015a815ae372d43ac01dd80f3a0fbb0a3b2351d28e4868d03140369c6d801e011f7f1fce437b237bd1b8c06e6037101be41bcc36d545c30dc854a1adaaa0800b701440b81030100e0ef74317051bd1b5c8daf436c21a281a2e068d036901a540d640d7f06c3836e808a20bef42ec0335d6e060596458b82ffd18ec06120a1d0bef43088b078a3b21a891a8e868a034681a500d620dae06d3892a028deaa12224f36e5475b01de01f761fce437b237bd1b8c06e6037101be41bcc36d545c301fa15424db1e6da8874d076b01e743f9c86f646f7a37180dcc06e2037c837986daa8b8603d0a18b9b63c9b20200c17e10cdab6c5431a818d818dc0c6f033c01d900f020601167ba5b1028e4150d6cd536ad43140daf56d80062e1f7f040152cd22e19a24c1591239e1fce530081bd91b8c06e21272031780c5c0f6642822281d62f8a79402a90f9f8a390c2d46d3e84004250a1591110c04440a37a36bd1a2e06b2031e01554286c1001094285645b37a1dd8100e080e04a38bfa83f9cb35e0a37a37bd1b5c8daf436c21b980d140d170346837981abc0db6034a81ac81b0e0dba0228818f00aaa050d4283219106cf00ef745c30161008e288b62c7f05644336217603a1e8cf7066ba1510538e04350b3136571b33812856974b557291505d869b7245e547b3666080305d8606330bc4707a373c0df0d96e08028e66439b237180dd206f6037401281127e89063d1505e60beb04a242ca0d9446c9c84ae1a5d07918251212b469741e326b8e0f2703c90d8b9291284c9037ca37d91bee8dc603730373c0e340720037281cd01c7e1cf302fc23c7d170c18b2536b01610167e858e02c8016440b4c13df4a14018502d7415916bf21cf3078fa2e186c340788429284fa56bee8de64543015100a8206e603c523c3d1e2c8e0e136b29d98a390c2d41e3e8b860250a15916bf40f0f54dea15106bee8a4703c4a51bd1b5c8daf43450345c0d7406c506cb01b481b7e05a41afe225180aa8056d42af018f1aeac12856b0e12aa4dacb9260a7c0ae70250a15910cd89cf31ae703c7d0f108b861300aa228616a26d60787aa6f528de8dae46d7a1a281a2e06ba0362836580da40dbf02d2019b80c78055502b6ad7550aba04be1a78a13e1a7542fbd2ca80cfe465782ffd0c841a3069e51cf3078fa2e184ac88584045789b5936341289132e349b44ab012c86b321cf3167b8c0c56b64853e0573815d415bc057102a501524151e35a843e12a2cc7fb4d6bc6b54355d0f7d0b860bcf0b4b46adcd6120a4ac2fe0a4a04566b2705c50336273cc5ff407d047b3a1f6147eaa9bd431c0bb050d1406d20b2f233e8e814128528e404aa585a8d4786a66d63208e48de64373037bc0940893f424830039aaba73cc59ee356e1aaeb58482b2215740aaa15b61fac0ff60240812810dec8dee574ba37180dc806e2037c837fc1d0c072903980d5c90a4c2f3b1ecf357044f7af3b87b3acbed71bc15916aba0fd607fb01204094086f64543015100a820dc603e823d9d0fb08e660293044d951e422b8090205e91001a12810ae45e9e0ac887e90240812810dec8dee46f7a37180dc806e60371037581bf60de60727873cc1fccb5414457017a4288c0a861f3f056447f3222b80bd2097642a8815c80ada847242ae83e3928dea8a244d334f182b2214f815ce057102a482a3c6a500faf5a948f9f85d72e9782a91c6b9a90a2e18115c04724379212040bd2924639e607d858e187d083d12d3dc090204a046f7237bd0dc806e606fd8379839e60f4745c3022b80bd2047242b909768200a17e1697484d0026883a7c0eda0f3e07a70301c181c07a244cb8d3f839e63d1e169c0b861a6d0d3e44aca3cba69ee31fd4b35053e02a482a3c0f34b1c31e6f1bae61f10dae46d7a1a281a2e0d5e0359014196374100117deb0f8427d2211c09aa146f46d721a280d8a0d9603690169017fe86420b7134d90943058469b1251b2e9734ce429f01524151e326d43cd23cdd115e23f5431e0f2e82512c7f466b434c04293011c50a0288b60382a58fd1b8c0644037c8447c3cc41289191e163046332371863f21ce6080284a242fc2d26d082004460447011200eca0768075f2265c69388b86046fa1bc50de48de646e301b900dcc0e660390838dc693a8584059fa16b90b204926627617e239e61d82080284a25a3f2104408ec08ee023c01e080f0a077c44cb812750dec8dee437c237180dc80dcf073301ca40e3807391a41873cc77dc2e180b08259a42e6a44d91d7c12890cdab44542f0017840bc40bc603f701ff00ce807f444cb873cc0ff08b861a2b817e1191e0584181f2241868b8346046e301c680e400e7605a3216b10c281902080286e2072b854604134149427d288af03792623c2d6c14f80a920a8f03e921f6947ea8638031e0161042423dfe27d68491037b262a42e94427c2114561a0d14357a39e63fda0944866d59df22a78153e055003ef01f901f9e095f033a819d81f7e899719e90d0cd170c1cf30fc304004200ad020127e86f646f721be11b8c06e406e781b881ccc0e27038e0d049103c082719f8a14980a4a07b047bbaa6f5511431da4423015910a8830ed027d224180f9a89a614bd040142fc220990b220b3f42d121858182c8624062328c382b221240092207d659f8a14980a4a0a4703d823ddd0f888a7f144501394156e146d0a37a13e90ada8dae426a814240d14a77208028c8f02f80cf7d0b20058e0e7981f8567ca08264371237199eac17e1213eb2d1422a81850240011ca0802b3d746e301b88104c89060587882ec2504323c0be00e2f03a481a20577c14f815ce054a02a482a3c0f9a87d64e79b3c8822a02c3d90841f8547ea8b8602c2018e00c780f7744578c8410b1c8f8a080284a242fc2265c67488af702be02bec0fd2b3a6059fa1c691c6eb1fd46e301b9815ce06f9072b8379808e284b14261024782e942e1839e63f5a63acb34807f701fd439e60fe659a987f1866b4338f0fe721bd91b8c04a2437c812c5123c093f437c2373c0e72cd72094284a242b2217e10a4c11cf169685e783f9c86f646f72c6111b8c06e4037101be41cae0dd60258a25dc123c04aa42aa0cdb908aa20c54483016240984042054ffa311c188c1752080285f844132118466ca8c2e027f03059188eb3c20ac885014828827781f5e8f8e42a0a34583482a294349417e1191ea826094486f146f3237180dcc06f906f79603829f015280a920a8f07b323e7d1f5eb00411faa18f04832c06a63aa1cf3197c8cbed170c331a18798cc9862162ffa599c214f80a920a8f03d72c70c7af41005094485f858fe824fd0dec8dc6037101bb40df208264258a164408c20b3f4216a18580c484f7e0bf0866d432a019540c04060507b7ac9a50a94052602c88c46083c410050bf0881e022a81618661c8602030283dbd64da05260483200382fc2c42c660a31fd059fa164027be8c2e11481fce829f02b9c0a920a8f02392bdf40f5c8f5e535da18e11fac3fd862163d9e08008bef42fc227bc537ab26142c8016700b1c0591059b0ca046552853e0573815d415bc057102a482a3c27be8c17061701850659e882718ed2108865a207d043ec2c010622e23f55760ac0690d143237036904408b1fc11544d7611ca080284a2587982099530086e246e3a1b951b8c06e4037301bc00de206f6070b01c680e40072c0385038f808e48471424ea1698116c08c70261011e465068a0f02888c06908b489a702d621724174c865e47cf040142fc27f1863fa0c164617018502c16840042b22209c63b4842204230ca305efe85440bcf0b4b42c7e86440fe723e3d0dec8dee4523837180dc810735e81056457fd21154209626bb02392291c6506854261db0f864322163f8200217e10c040ff65934a209c08aa31da42110c9b463fa163f432203e5d148e04725001a3799600686e631150ae718eba11c9375e1ce20802b0f3041321b891b8c06f607378c75c49fc15910a88040142512c7d8645430f31928824fd0dec8dc6037101be4104c84b15453b1df8573815d415bc057102a482a3c646032484ab015bd85f7a17e10fa087d8580208fd50c78063803df2bb050d1406d2191b82cfd0c2c13df430c9551838d238dd1b8c06e6037101be41bccc2fe17de866c45c301f410fb0b0045d990bef44138c769641e8ae702ba82b780ae2054905478c84c0fa087d8580208fd50c702ec1434501b141b2c06d202d2051b8dd742e180b0c045517c0847298fe87f390dec8dee46e301b900dc406f906ff83a180e520730190022e180b0c2cfe5efe979e1696af3b825121c690e388dc606e781be40df0580e080085f84301018141fec8b8618902209c0b0c31da459faa658108c071c438ea1f091b9e06e9187681be00e7407d458eba4cb821081184284ab1da42721f9682002103923a810da191ec48663a89cf359ef31ce47f7273cc1feca60157f5a59a98dc214f815ce054a02a482a3c6384a6010e7983d9d6008bd720c788fd61ecc8f9f47d7ac6e5169c2f7f51faa18f045d83dee39e63f9a3f8c31740e7981005094284a242b223f993f9c86f646f721be11b8c06e406e781b880df20dff038481c381bac0e0f0258a25dc123c31844284051c8511415b10507012a90aa8317c07b3215106302082642108118461f084e416782b4b40ada8ab612a10261d1f1c85d0055b894b07d7c3ded0a4a08af4441040044138241808aa058962b1056452a48757c1f5e8f8e42a082adc5a5a15b60bf09cf3189f0c5550b200c165232810010ac885c50fe72bfa85c920b0e06f72999d5ef2af5c45a32c4ad0dc805441445056c408dc0827048303758081c842044d31f878200a15910b8a1fce57f50b9240dec85a242d0a91944cceaf7957ae2371808d80b0f02a201b8861e6082656782108409c8c3e20bf08b86189c8418c3150168a0944871a471ba1c712b788dc603730373c2b5606f906f301be011be94fd09630401437b21be11b8c0dcf037101c70c474c3d58064323c61e425da0a94319a0bf0866d46478319927be8e6f432a019541b8ca2e2080095b113afb0ed988505f88200a17e120e6082642480231828428624284b054a4fcd0c2e030b04208200a1289191e06e2037c837fc0e3c0724039e02099096285a50593023180bdc26f63f6b04005445056c49fd410b8537a93060920ba620bd4752e08a8a63a0cda8c8f022b28e694450269c27d410050b84ba3e286e870547072383d1b8c06e606e781be41bcc06f820d930d00e8c07f183f9c86f646f721be11b8c06e406e781b881c0c0e0f038e0c2f186341be51bec988406e301b980e040705038d01b940e6805044503a16854f280b0e058789c782ed300a8251211c94d6e5ca6080285f84503a99202824128553482469501f150c1af730b2474f303182928c218615cc0c64e4c166208008bef4266813380f3a07a507a781e194dc20794585002fb90cd8a81541a306ce46cf2367d0da0868a068b81a340d1c06a2035c01b141b6c0695035301ac81ade0d7f0364036fc0d240d3f06c3836e80db2b37a12fcc03e5392159208008bef433621254606284cd026701e740f4a0bfa07a32c16c60bc89ef12730265c115e306f436821a380cdc06d918348c9f82b222edc605c89071227a2a183ccc15910cd88cfa067b02fb90d9c8d9f434501a341b6c0dba30a1056443ca2151027d414f80a9404fa0f290401437101c38104c89de0a3b0bba1fdd05f84557026dc120e2cab4513a38591c2e870c46e301b900dcc06e206f701c180e28050154e98189080d421f83a8c128150301732080286f646f7237180dc806e203848385c104c8a0f022c0510833629194502a83aa080284a2425021bd91bdc8def46e301b900dcc06e2037c837581bf60de61412023790962846104132137144d43ded0f7c89975ff5053e5d2f07054707a37181b9e06e2037c81be140dc100108d0aa2008d3042e14dea51082b22151574bcbfdc64fc1b410d1c06d933470bae5eff04014251211c920e606f144132371811fe7532123ca2c20b280b86167baff694d58c9e82e28bfcc50f21eb25378856442a2090480b082fe81300a2d1915ce071c4ad2af768200a17e15fa88ae70fe7282f10dec8dee42c7016400b220dc6037204f7d0dc4071e039081850104c85a628fd040142fc29a9c48ca2fc3083987f3941788dee42c8016440dc813df441323758185c04552861040042b2219b10aea0ade02a482a3c0f7287ba51faabe550da48da7436a21a280d1a0d1f033d033e819ec06390553835b81b5c0db70ff0234780bea8c9e4334a2f5c0c8222d7432f0299847128416029623718081c8479037881bd80842049d4b01047285f7a19b15f1a0c9e436c21a341b740cf646090bef42fc219040c88064203dc22ffd182e0c1643120311c4d2e924e1bcc9079167f056442a22e9782c70a89459fc19b119ec335e1fcc87be4292af75925184a08200a12890bf0ae3f16870ba185eb88af702be02bec1fac85a145c301c691c6e8dc6037301be41cae0de60a44811c908e288ae168804b182b2298041d7e07fa03f503d181ece87e0077d03fbc0a402edd05bd85e7c0ac88c5e02a20ba5d515089970fe721bd91bdc979e1696837180dc806e2037c837fc1d0c07290398012850ac8866c4336a19b80cf40679577721a280d7406c50369036d80b48165e436c21b650d1a068e06dd01b405e082f1a42f8859510cfc0cf702b6a19a50ab804be065fa19090ba410050944856442f8074090bea84b202ab02f5c17ac04b14dc222b1c123c0cae032c894c10fa08461048382099161e173a0942856445f7a19b119f40cf6031c833ec3a0485f54334a2ffd0ada8946025902f5c0cbc0cbe055b01f61157c85143aaf04a14251219b10d9c0dae15c22327d0c880cfa07c7a17d5158c05ed0255212c80962891e5509053e02ba015d415bc057105bd85e7c17de866c574a83c7d0a920a8f0c6301f410fb0a9bc51faa18e05d82868a0369033d80c720bff465f019a5465636ea0d200d3606ab835b81aee06ce06d7036dc5708864102b2219b10cf4063c0553833e819ec07be42b6a17d50cd28bd7032f014d014cc2389427d27e580a588dc604d3023ed086c8479037b03858144e84b202108127508a8091e530129cb509c96ec824a8ba210d1a0d9f14540b3fc5f74b7d54874071a471ba9a551b8c06e655f1068c06d3ad008200a12890ac888e6023b023b808f0074a03b601de81dbc8efb4290016104b348e36471ba1c710dc806e606e781ca41bcc06f812e021735178e0cae172da14f80ae813e9024e81dc10ed4ae60062f0176866bc15910db88d1706df81555250c10010ac8995944c702a1c18bc05da066ba36dd1b7686de434501a381a3e0689035681a842aaca01e13de0526171f8b8dd080285f84268013441e8eacf90a050401425121118111c076045c30966920f411c2080284a242b22b4385bfc88e6023b011e00e94076c077701de81dfe0784077da16104b348e36471ba1c710e3a86e403730373c0dd20729039f037980df0070812e021735178e05e805bd8b8290a7c057402a504fa40ed4877044c701768147eb63a0ac885f84282265650c30098e02ed015140cbaad8e44db828fc3b84b4881d7e07fa03f503d181fac07e0077d03fbd6f5c10050bf08b4642d122c3c161c0b1e058f921f82a50265d3bbc159116f62d98451f028fc0ad80ad607c7a1ef95b9e2dd1140a82fb90d9c8d9f434501a340da40dba089385e0917de866c467b032bc220419325150854a38772dc04893a18a40c940da646d3a345c0d1a06c206cb8351c0d8c2d2642d2017c528e419b15b5e2a410e78a5224223c28a8140a8b6c50d9c8d9f434501a340da40dba2f792da60cd909df3539066c42a502a380a9028a803ec21f41502a2da20c46a1a281b6e0cf719af0bef43672367d0d14068d0369036e82f04aaf4432d12248bcf051d85a5a2d8d429f015281e3ea8a816c72b49909cc5bb90624b5785ae6212d42b22a2a1132e1fce551187f18239e06f64e9b01f610a088a0746e303e3d0a8206e2032202adc4f280c9e42b6a1f41154c740a094285644893a5bb80da48da6478fa1a281a2e0997036706e340bea9fce5511817b43a6c07d8425523e3d0aac8d165a96912743148b4991b4c8da742f88a2a11a2e068d04cb81b081b2e06c60fe7216903a6c251c43220f8f82b22b4e85a4e864407c7ab4f90e0a8dc6037c85224239e0f1f42a2a13982b2267e80fb085414273056443362a2a1132e1fce5511874d80fb08f8f455b815040ada8cfb5a150d7746bda1a280d1c06d2036c9798940b21285224ea4af42f696528200a12890bf08b861300a96690af80afb038d238dd1b8c06e6037c8395c1bcc14890238a92fd098404c10ba505f8430481e144c023fda0c88064e46d721a280d8a0d960b2a216900bda08bf0b73145259ed056445438ac45427295564a0514528dd6a59a82ecaceb9409066d8aab29bc868b8d9e9408866d82f684c082b221514335410050dc406ed3f150e8e0683067996722a7d8b772449d0da4a4af4345035dd6714780528149c9a09428564433622f3d20b4100117de840d026681338133c099f074f01ea80808080f05fb02fe858ea2cb1566681499662c15910a7c0a8e02a403cd90f329d7e45531dc282b22b1b80f2cacbd4290819285806862e10dd08cf031701e8510dc04401601a6210311206480a4484fa43c003d1a58e62c8b4336219b858dc2ca20f2d24dd470b2385d1b8c06e40371039980e0c24e34c99056443362151419ac8cd7432c832b819ec079943262327d0a9009b70290832fd58c285320ebf2948c0a08842e049b2a9b152241e8558f28c87163701e590ac88545066b2335d197e8cae032c814c80f32854804db8948c088014120ac8ac03464f21484437418a058e0851e02920a0bc64fcb14458d83d1a0ac88a3f4909056443362151419ac8cd74cb7833d8193e8521163089be03d0c15910cd88cbf467b833d80cb0067c0ebf2327d160e0a3f05670166508a40536424b096f82b2219b10a8a0cd65621210b8540e2c01449b21e851a0e2a6c065fa31dc548875fa0bcc04a142b2219b1119e17345617821b80a8a0cd6466ba24d91a0e0cbf4ebf231dc0cb00966058305aa8200a15910b280c870322031dc1e5e8c9f451f815a415ac0796467f232b819ac8659065fa1e650a6405480557026dc4a46050144ef8277820240826422a0121820348e264713a37180dc806f903790522494ac36b82b08193208008bef42bc815e82cb415910a8a040055188ab5056442be303f401e8456aa86ce46cfa1a280d1a06c10362836581a7e049a55f58ac6d109c0424158685ba8250a25ec091004bc15a2816e50c988c770b492bdc426601e8056aa86ce434501b495abc1591574e8628064f21931147c052002908af251d3c076c03ce83cfc0f4a0f4f03d50aca54df00c771e8d2bbd15aaa15e00eb8077a07dd81fb01fbc07f003d8a9be02e541faa08008bef43672367d0d14068d034b01b141b2c0d3f024d2ad00575c857a057b05b88200231dc0b4805b842dca21380bdaac6e0800856445f7a233c5702857802bd02bd80eb8077a07dd81fb0080a040815c201ec50a4c044015c321b391b3e868a034681a581b2c0d3f05b7216e1093485ed15562960d147cacea2e542a260fd5056442900317864f4ad5508008bef4367236791b3e868a068b81a340d2c06a2036081b141b2c06d206bf81b201a7e0936424d2ad5d0808080f05fb02fe80942856442c68ad680954a694447b812d012cc0a3e0583062d50b488c770b5504a144bd812f02dd4449c560e193217dc85f642f6859510d14069e024d2a6f91a8c86a455720345c0d1c0d2e06cb83639577c128517deab1b44bd859982dd410010848aab2080285a245a321644eac415910d9c8d9f4368a1a280d1a0d1f034b036581a7e06be02dc22db94a28049a42b6a2add556410010ac88bef4266813380f28852009f30d57435621ab50d14068d034701a8953741001094286ce46cfa1a280d1a06890351034fc2920103a55e6ab02495f0db74f86aa688336217b42f6411270326256090cd88d9f4346836e819ec5e0a0ac885201579a544c0da48da7434501a340d3c0d47537d06e206f302099114e11ca224e335a0ac889ef0290051494de410010ac8866c4b950169019f405b8432721090147c052108c1040045f7a19b10d448d4643450345c0d3c06ce03610126917dc884e02c6a30d819f419320800aab343512351d0d14068d069b01a781adc0d86036701a30126c849a555502fb92cb02abd153e816650b3088360427040e820022fbd099a099f0202019b12b2408fe433f033dc52bc19b154d0062e066ba33d8326415910a40a8ca094284bc08c1040045f7a15e40af42cba0b3085b402fb282b90d9c8d9f448781a280d1a06b80356027dc0f28a4e346e3a1b950dc806e6038001c581bec07440251219b50cf4067945630aa10096284b20ebf03cd9151c04ee468108c724530bef553e816650b30861d02da2a7c8316250c820022fbd0beca4af105721b3917fe884e034501600a134361d0d88868d03470367c0d40a8a20b48972a42d9051dc6cfc36e90dbc868d068f8367c0d42a8a2080285c209f3a9095487406f1458795858200a920c31081cf14382a1c191c1c8dc6037201b980dc40dd606fd8393c548a082642310277811bc98e7090da28788bbc137105a41285179c09660b530df64c4221b980e6844da4222a8ce491429d954f301c152250931e0e0a06e5039a044d8eafc2df818bea6f61b5c86d8436ca1a280d1a068e0351034fc0da029be0bed2726537d0bb64c030e374dd791328200a747c54364fae0828229a17de8fd70885251245ffc12440df08dcf07078281d0a0884f002788a7fc413418b83f441e51088093b60fec84401edd1fa30801061c17ff056444c729f78633a180031a444d9243a752a0c62113643180399924ca0dc62275040142fc226fc107c0c1648b9049c826e01150a1fc176853e2856442a28449d28b26ce60ac88bef42a286ce525e28d7a46bda1a340d1c0dba036c918b8200a17e10df28df646e301b980e0a06e5039a0951428242fbd0da412a422e105f842822281d29e489be0278921e8200a26dc0a0284f00413212084190853a0939247c509c973b82a28cd782ee246e8336219b819f40cf702b222fbd3a2a8541061f0cbf927004a184f7819b1505c85d503380a1205046288b0a04299b84938826837b237b91b8c06e403880389cd1641b906e3c8f1c255455485f7c1611190410050bf08af702be0a6807bd411744a32943e0c840b1716dd29961fad05f84336a18d418de50e209429513144b012a95328a0220a4a087f4d5f05644336233e80cfc280b094d8c9f8270842082512a60109628b0f037ca3719466417e10cda86360637965582e6a17310d002f5a080290370945040142fc2323c52c289960a44a9a540df286fa46fb237dd167e85a246e301b900dcc0dcf058702c3c1cde07250372838fc18cc8826430201888118c05a516ef28d514ad02cfd1c6ea6954373011588efc1005094485f8464782c38161e29410258a115808e486f146f3237180dcc06e2038f01c901c6e082642d12231818cc862205bba18102d2c10050df28df646e301b980de206e50238a2318413417683a64100508ac055814580289d11bc8e164386211881b8c06e6037101be41bae1124104d040142fc216440b200826460b2138408409bb106eba1bb13f9c86e606e7815240dfc070c072b039f947d41005094485f8437501bd81bf40e16038d01ca01cec0e7b0fe7215c40a9228f002d0a16440b2028fa0258a37d90dcc06e5039a02099182c8454417505f8422b01204093a897645cf817a80b9a865d430c18f88251219b5191e0b0e05878166851c604b1422b012043fd4897643410c7f8200a17e10df48df6437201b980ddc06e5039a02099182c84900231013d0216c12891cde873846e301b980df20de60258a115823941005094486f1038d011c9167e8456022a0164481bc10050be006e203768395c0e620826424801751085a88c617bf040143710395c104c8490174f05da0793a9a5919fc12890de286f246e301b900df20e1708f284b182ed0f1f86aba1ab10d14068d0369232a8200a323c0be008de423101194104c8b8742c48420824a81714487690e20d44868a06d70a12c64fc1495448417687874115828842b983a308a5e522c86f98a042878835621a340db051be0bf0866d473303a18182c86610cf304a2437c81c4009629d180294824783f1214c20b088cfe2a26056443362a1390d1a068c03560369c13f484fc542f8327d1b5c8daf436ca1a281a2e068e035101ae80d4c0d7b05e7819b80aac865a08008bef43362184017fe861e027483279081c8daf420c010681a2e06a6067d015910aac25be0db00c9f5095019b143a6066e435d040045f7a1330099a04ce074f01db00f3a0f3f03d2827d90d58868d036c0327d0ac8854402ed017600f0c87a1541887f587a341610467e063c0f2d040045f7aa0a1099a04ce141009f683362a08c0ce014085035045948110564488521510a89c19b10d58868d06cf81b61075474613954544c42722fba1bdc86e40e530c9e436ca1a380da0614a19de06784a690cde0cd90dae0fd48327d415e17d60ac885651056280282f685f5849b2126913f484fc420d1f8b90578c9f8467a6948251212c8179c04b142faa24780ac408c705eb898787b729ca41e4c854a127409eb10baa27e553f4274611bec86e6039a044d80bb01fda0bb007f64fe3113693e002eb83f9c9fc6037b21be11b8c0dcf03710383c0a4c04014250a15910a088a0744d3013904f280fa74543019a51b6e86dc43450345c0d700d3706b78295d0a5a856504b3823ed14dc08270a770fb782b2215d83a3086f946fb262101b8c06e603e0a1c140dca073402822281d134c279407d3a1548150c11d70cd3056453b009dd94f2a85760e8c21be51bec988406e301b980f828705037281cd00a088a0744d309e501f4e855202b222a188ec49e4833441005265617e209428db7436e236e91b76868a068b81a340d1c06a206bf8367c0db006c405f7217d9193c85ed025522f380bca07fa53a002edc0a4c2666108987f682e1150e84cb89d780cd08db746dd236ed0d14068d034701a881b3e06d80362042d917dc85f645e701fe90a4c1fb003fb22ee933349d793ad42118207419a11b74868d06cf974a8334236dd0db88dba46dda1a281a2e068d034701a881afe0d9f036c01b10216c8bee42fb2327909640bce02f281fe94e58a73e03fb2844d0800882e160f04014251244d917740e66439a21cd91b8c06e6037481bd81bec06e80e8c012c5127e84a0424694018fd809be03fb47fdc200c15910a8a271f4e4b129e080106694fc7236dd0d1406a202f690b68250a2518119e270b42ec89c5466bc10010934859944271f068200236dd1b7486de434501a341a3e068906cf81a84fc7c2fbd0cd8a694431409bdd0ca00651032903b3c0f080f5607e701fc40ffc0fff03fb295753a8e07fa45c326d69378a68f82b102b1c191c16f20bd0173a0c28289e08008bef52da21330099a04ce074f01db00f3a0f3f03d283d3c0f5426df07a32176923841591150e13ea0ac88b86136b01e51150e04fa435621a341b3e957a080285260220044d91ccc8734439b237180dcc06e90378837d80dd0148902392423d34c417e14d5ea6a70623816380b2226b1430a08f8915cc13e94378a52191b8c071e0b4d04014292811c908e284540230882682fc28be860b42e18167e871a471ba37180dcc06f906f317498200a39990e68873646e301b980dd206f1038d037d80dd00b3f4a448164408e48455104d1436167f05841fed260b09452661429f09a41176c9a3a0fec07a14b69040045f7a17684cd226864266813384ae099ee17de866c52da219440ca40ecf03c201ff84aba8a8e13230fb782002159117de84cd04cf81010101e079442a401e6511ec0aa6052b235bd1a2e0691069f036792c241e741f9c96d234483d9e4b34858405c30558108aa42460ac88bef4336297390a80262042ff019440ca40ecf03c203f380ffc07f645db264685878121809c004540210248d0513c10050bf094374503a137409b84ca6080084a142b2217680cd4a55d46dba1b711b7486de4293011000d140d1703468347c0d120d5e0359035e81b3e06a105f7259613a8e04b6025a025b80ff4849942b6a959009140ab703e0a10390a0c0416142d261d52da22ed83d0c97684b68840045f7a1330099a099e074f01db00f3a0f3f03d281010101e07a143ca211000a4c980e0e348e3746e301b980df20de60258a522520d497d84ba0a59a45c301c691c6e8dc6037301be41bcc1489023921154ab0436791b3e86d1468b81a341a3e06b20349034fc1b7406be0437012850ac8866c42ed024d90934896604b3828580ada8796429a895900cd48f46467b1dec820022fbd4b9e84cd0267095791b3e868d03560317827d468907a3417692de4971d2dd415910da414520b2f21b6541584a6a0ac885d502a282ed80fec07a112de25928200a128908ec047848cf0c5e12a0a4dc92db096c90ca007aa4b690f4f07ff817682f5495a60ac88bef4336295e913de25924328819481d9e078407ab01fc40fec8fb74220017680a8a25990335296681b7487fa434682f39059c2e18af4c1c690e3a8dc6037481b881ccc07084a93056442ed015142f542569420021010101e258305f7259510d140690034f021b8b2c41b391b3e868a034681a700d240d3f0246021b824d4100117dea55d094e017682f5425694266813380f288c5e027d2355d0d58868a03468367d07f495790d9c868a0369251a829282e180b0808af05a3242452a8a1c6a0bb4946e0ac88bef4336217f80ca2065207b7217680a8a066a46dba36e90dbc868a03468347c0d120d9f035085558b2c410050bf085260a1ba281d09e204f02dcd0a47146d15564344a34790d140d1f06d701b5028a4597a080284fe0278014c5090c209a0bf08c0f030401d95292412890df20dff04c384b1825121be40e2a04b142b00a7a8b308742d089411aa0f0492a60e0a870646e301b900e200e270294a4e28c4a040085e78bee8893a47c8697a1a690d140d1f0369165f8336216d819f6193a10fe16e01e1f0b7f08d305b03f0d062e0ebd1e014369236991b4ea4af43450345c0d1a069e06bf036180d9c069d06a382fb90bc804004250a159149dc894605e7012d02cb0849842a0012310804084e05838b2e8a2b84a1831707a187eb83f9d221494493c031cfb1e4d087e1d2f0794443f078683170fee8ee204018557026dc52fc12692cb0097b095508af144f05644290246c8350a335d1a3e1b7a0b80058e0b450401425121118111e075143ab23a990a4809b7055718ee849fa1281123c04903f6704014251224fd09408482024015468b70021fc7b341005094485f8457b815f00eba0ef603f4a3f590f6485a1429302e182122871a4457140483692369d0d14068d03670351cb9e48be83fcc100117de84cd04cf010108e942418090256f20c7833fa0ac88554044b8a1682002128517de881702060239c08e80bff424ca5cb036941c240e1c7e322f4a25da0df486fc437201ba40e900745324b06f6437c237181b9e06e2070794f2831e1cab8378a37991b8c06e60371039981c1c757e17de866c464fa327919f40639067b02fb917fe8d9f430e01a35236c31dc2e7a327e176e3c7a1b7419a22a26913e0d1a0d9f2b25068a035104aa82e62161077dc1b390da0868a034701b480db2597a2a9a8689468f21a281a3e0dae45470dc61c4d146f4200212851b5c86da43450347c0d1206a229ad210117dd05f84220865650dec8dee437c237180dc80dcf073301ca41c1e071c02e6a1411140e85a1430c0313860b427bd20cc2c7c118c41f20f3c07a007a3a1e98485c945246d3a1a3448528d4728ed1cf34ce794768e7a8c9f864fa6ea82d4451490da4868a03671a24825122d192122871a471ba11581b8c06e6037c837980962846408e30b4e05db83179209412a90cfc097f0adb155317ff217350ba88bb10b08143111e4a1de80f408cfe0c4406240a3b05580240a3e9869781b381b5c04684fd305f58200a12890cda86e2037c837fc1d0c08264258a19e50920046624530c9f46d721b650d14068e06bd81591154e065902b6a6e110ab859520bd225da0c3019760ac88aa7032c819a523ac14ba0bf0a3d846e3038580e340a2745a322cfd185c059027bf05f8438f039980b4c05ae4aa521c851c8e86e40374838d80e1a0b3f4513a16409f2c8f0528ec86a246a3a1a280d1a0dae424505ee09630401425128e4908ec08ee023c021fc4752093e46f721be10dc80dcf039481c700e7205cd45c3017e1191e0b3f45a32311c0c2a319a0bf08ae702ba015c40a92049d46f721be10dc80dcf070b81ca40e7c071c02e6217350bd0065d430a818600c7c0b4645ab8a2791bca1a280d9c0dae064fa18e046f4842e11c2233f8336a3a181d1e649608b0209a22d07462080285f84268013480a4a0997045784fa50a2496d50de521d3439d040142fc21a240d2c06a2035501b141b2c06d202d208d1109a004d1026901ea0094284a242b221494132e08af043f84fa5460086f143792379924648dc6037201b9812ee0ac703870385c1bde04aa42ab014490a20863802b88327d127e86d94247013040d1c0f37451b035ec0f308ab70adb231e0a89882d8467c8cf60cc429ea10fe8c8230f271aa0ac8866c50e728cb00bea8cfa033f0327d0db086d9434681a380d580dba06bd813f140ce15b64652868d036c165e85f7a1ab009f8861e027481880139c05b842f6846082fc2323d18dc17e1191e042e02928265c115e0b8609f4a1bc50de48de646e301b900dcc06e2037c8385c1bde0e37039c054ad167e8b4642b88311c4234319a0cd286392449058e02e00b3f8336a149427d2a2f34378a31f9176c17e10cda8635031b031b818de06012d85066d429284fa5424286f142f403718d78c87b4442ca1d5112d0327d193c863802ec03ef80fea07a203be08b79424851da0cd8a2b8031c833ec19f422c11095010010942856445f7a1a941aae0d770367013e93f0e056d42faa1878081c897f05ffa105408280da744b781a341a8e12aa17de8689468f21a281a3e0d57036a013e90c3c2ffe08008bef44d3010580c200bef4336233d819f60cfa1152017d50d9c8d9f434501a340da40dba05ffa1870334c265d15141b50b2f4100108028bef513d88a3c17fe8c86030e082e03f20868a034481039084204220457888804464500a120c4122094286d246d3a1b510d14068d068f81a500d4a0d470ff02347812fe154d0255211480a4a08af1110053dc4b7c12850944856445f7a2b9c0ae20a8f02a483ebd1f3e864205ffa1b491b4e868a0346835b81b6e0d470ff0219a50ab80a660255214b1096408af1110011e4144e849d470b22478a024100108028dae46d7a1b610d140d17034681a240d6a06d206b781b540d58211107df01fd40f44077c02928265c115e2220111822698082c040e42108108844640826448301624084086ea46eb237180dc806f90379184c8371261ac372c100117de84fa4fc381039082a082e110c02ffd09d00a4f07d7a68b8151e0f9f448384a0837b237bd1b8c06e6037c8379811bc88b63099063906578c2790ea8544c442221ce509521d386d721b610d14068d034481ab01b0e09fa427e2873908008bef430c8188009d204e804e70103909ac08370830882e00f440faf47cfa265c115e0a8f0483812810dec8dee46e301b901ccc0e174325040045f7a10b843cc21d643d0087883d14100117de877a03be2544c439ca1d3434501a240da4165e436c21a340d580d8742f50639193f21d442ec07e88a89a1cb85f7a355c1b5c04fc430f0c9e8336219b80ce086ee0802866c4292822bc08700877041321b890dd08dc60374838580e6c066e033808654435c0c9f46d721b610d14068d034481b481b6c06ac06dd027e93fce13f20ac88bef4336218e419f60cfa05ffa1b491b4c8da7436a21a281a2e068d068f81a941aae0d7706bb0351c1a3c09fa427e251d840a815b60c32219203210c9e820022fbd0bf08dae436c21a280d1a068903560361c13f484fc44d30188009d2040e426b020dc20c20f9f43fa82ab8182c863e144f196b427e2188009d2211220c30cdf0cd9168f193d066c466f810010ac8a118109ea1de80f4007dc0202810200fd0a146426201314098c098f0802a1a280a4a08af043f82e1827d2869006ab836b80de286f246f3210d8193e8dc6037201b9813f48638037101be41c2e0def071b826983f6c8571144f066c509c82fb92e760d9f464fa1a3419ec0dba19af066c4338084a0425a84a142b2219b119f4067e064fa1b652f54868e06bd81b403f9e15b617dc973b036721a280da4597a0ac884c50a3b25ea81a8e868d06d3965e82928265c115e0b8609f4a2d7d311e1bca0c7c0c2e144f066c507c883a44220867041cf05b40b2d0837081d1faa0801066c45f7217d90ce004a142b2219b14204868a067d019f82ca88c9f44bf929b9069066c8336283f90d14834a0942866c45f7217d941a0595208008bef4336215e40af407dc02cb236191b0e868a034681a881b3e06d80a3b0560864fc544d0868833217de94764b9821a891a8e868a03468355c1afc0d8606d701a301b4e196b464fa184017fe861e030e87e58160e165a1b5c0cfa193f097f067b87f81288a335e080086ce4a89a1a2905cc2ab80a9204e014bd087711bd173b03362327d2cbc86d24345033d81b6e335e3f9c95a6167f04e128610431284d0f8e42910f7b8697a4764a71c21dc8fa4367c5f741c101c3c04f60a3b0cfa0cd9049a4efb85f6820022fbd0cd88dae46d7a1b610db2868a068b81a340d1c0689034e01a880d5406ba0362836580da40d37035301b201a7e06ac06dd01b4013f484fc48850133432de2027104207ff040a89b29410f04500b5104a14b2a225fd033c128517dea0495025881a511cc0e96076b81de40f020f0704a7068c03fe884d50308018481dbe9b8445e3817981df48997045781494407c05d81def205442f8810010942856445f7a19b12ca88cf702f3015740ab804be02d20815d0bf204ed44278b6f85f7a2ffd187e19a6080084a142faa25fc09549cfa020721068083025be17de9b290cd904a145f7a19b10bec897f0d18081050ca2335e17de9ff443090cd782fc2323c170c0584043f82ee808e486f14379237991b8c06e4037301b881ccc0721071b81ce016be98b2459fa18f8188e319a080084a145f7a1024110c044503b302018080c04a404a7868c017fe84d5030803098135c061203a9216a037088755429283afd0bc808af047f07ff81d2e899704838152419ae85d51001817603af42e1810fe04a0423926ebc6f7c24bd14ce1232080084a14473811d0125e1da6127e9400048f8826820022fbd1b5c86d8434501a340da406ac05ffa13344fd41c081c2c09c6144f040045f7a2ffd135e061202072273cbf7415910cd88d7a036c015b519f6327e18ee05e6064fa6ea8da24100117de84cd0cd309fa8200234dc1ade7eb612fe17da080284a24250224fd120c0481048f0124081bc100509448e66439a21cd91b8c06e6037481bd81bec06e80250224fd123c04900fd884b182c2152b8246823384c3c1005280c128a11fe209a193c85b40b3108c708e30a5742962106847dc10c4cb3c34bc1b5c046942db0c9e82002105826cc295d0a58841a09b304a2425021bd91bdc8dc6037201be41bf604b1422b09768200213f1082c13ea0800840e44db1f8786db8669894f165882ed061343354283851bc1098207410b44134389d2a2c127a287410020ac89e00426201314098c098e04c782b3c0ad40ad70fb20327d1b5c868a035107dd50ecc6d3208009f704205020580ec87c323ed88ed603ce01e90a3b410013ecc877803ee01014081040163e208fc73e19066c4314019c008008bef4fa121034099a099e03a683b580f48040405fb051d90d44868a034a01ac41afc0d8f0367036b81b7c0a170327211400bcc0cfe42d4a16a916cc05f442ca98c7820027ce11d6c0778020281020200a868a06c781798da247cd50ec807663e190bef433627c410ca20652065303b3c1e0c078407ab03f380fe207fe0793242d93a6e06a246a321a281a2e0dae06db81ae40c9c864407cb2291c18bc0f6e443f07c51239e85d50cd50a074cfd0139014dc3ede3e18878107fb9e5c834506a28f83a3b381e0e07e607fd9e5c8a189f05857f840e8250a19b13d0885d505f3017c83dac8bbf03b081df83dde0c9f4893a1760175c0c57036926dd80d141afd05a7a35f858342fbd1b5c8daf43450345c1abc0d96036901a540d6406c80d7e816a5169e9005422827b600a0c0a17461302ffd0c84058c3a430644045f05b98200212853d120c9f49fb86684334c0daf436c2345c0d1a0d6f0364036fc0d241aeb0f2e2239c08e80475076b81dd80ef20efe0403820380ed29eb742a481dc90cb214b217de85f84336a17c00cf40cfe4657019640bb00664065781dc91dee8436053782ffd120e087f0773a186409408491037b237b91b8c06e4038a839981d0c0e27039481cc0182c86794587019880ac205ce453d22f5909c80aaf027e014c5137c1dba0920209a0ccc1127467f21b490d1436fa3cfa1e7f0f2e21d600ec479da0eec0efe3ced04a145f7a19b10bbc0bbe05df876b42fa4799d3cd60c9f42f302fbd35d686c94dbb21a380c1a06e119fd0daf468b81b200bcc6bae3cb887694f29215280a92076e43b923178193e85e6032c9b848250a12a90d448d474ce7a1a280d1a0dae06df0369cb8c4100111cc0e96076b81de4100e076942f30100509448bef42fc219b50be01e10064fa6684289006d842fa21a3417ae0dba0dc2233590cf40cae0657819640cbc0bff43b921864197c0bb7048383b9d0922049e437b237b91b8c06e4037101c540e320e57073303a181bac0729039801751182c867942b0829e9085808264593a21ec161e04e202e72108109742f5a0c5c1127462b81b4936ec1b8b0345017d11afc0dae06df0193919fc8b66032c1dc08c488bef8200212853a709d680ef62205c081808e7023a1df68a1d8d3f82b2217680a8a0499434f234fd0d14068d036901b60ebdc10010942856445f7a76d9094804a5025302f383b82840d02020203c17ec1a2446cf2367d0da08d17034681a380aac0d7f0364036fc0d240d3f036c833f9193e85da02a2831780c5c06580583016a912cc044c04370936821e010e4413423d852b475e4edfc2c185a7c159117de9a244e7b86e2d2890860e030681558dc1c75e409428bef43362769d0bbc0bbf03d20442928908d9e4dc5a345c0c1c06c8169f04004250a159117de866c4ebd21d340f38040405fd068910d9c8d9e46cfa1b450d140d1703468347c0cdc06a2035c036d81a6e0d3f06dd01af809549d7e02ed015143b0c0cbf0cd504a142b2219b10cf80658032c815b511fc75f20ac885403aef097a09331127193f1d173af11d6c02ed172a8200212850ac88bef42670267c0f3807a4025521570091214da1b3c8d1702f301b20da242fbd0cd886510329019c40ce4076607831d4783730e1f8200a17e1148c05044503a277c13bc5b9a161e209a094486f9070381c541cae04b14493029e90ba8859002c884f5837c84b1863f8a278200a10f810ec209a0942856442ed015140cd48db746dd21a280d1a06a206cf817d917dc85ed05e704aa82f31d1082a51d288200a1bd90df0994046e30373c161c06e2070781c700b42850442c8826fc41343db90ac88c5e02a20327d28b419a60c402dba0c9c968e16dd06e24372a37180dcc06f606fb04fad2a4e128a37168c57289105d803170327d28b419a20a6c3b9e39e085d8031702fb9287c327e08008dae436d21a281a3e0689034d0103908b811a609428dae436ca1a280d1c06a203681458843f0f6e84e78139855f42a9c2b6c73d037166892375416a60c581448344911cf0894970682002128509448bef4e4da1034099804cd04cf01d341d3c0ed603b601e700f3a0f3f03d201e941e9e07a903d501010101e0bf603d0a1e19344886ce46cf2367d0da0868a068b81a340d1c06a2036601a541a6e06b206bf81b200d9a0dbf034901a640db20c9f4327218a00c880f2f4e4e831780f28886f052301104395484490e5581e59394018840c44812a9096404b1426419a78b46856482b2216a9160c865805d7033f90aac0aa7047d017105c7c1285128c14f608a1054a062f07948db6a18a037561c824e49a1e350a940c5e0f630c5e0e47072311e4c854a1edd0e9742a507508e43a15280f680f5f03b718d483b483c5c0f201966462b9b8b85f7a19b1379c8bfb0328019440ca40ca60338819c80ecc0ecf078301e101eac0fce03f881ff81ffe05fa03fb23c9918bc71a60ab815b62a9a11a61edc8441020021591386286ce46cf2367d0da0868a068b81a340d1c06890351035780d7006b20364036e80db2066a4327217540c880f96428302918387607c14e07842d9387e040e42108265c23540a074cfd013901f6e855c14dd0400444f064d1106e16aa31081c32424081328094086f84ca02373c09ba67ee382c128a094284a242faa2fb90bda05d505d706fd80c9c864405b303e59148c1c0546c7a1b290d140d1f0351035781acc04aa4283012c8381e07c14c42070310962849004ef0164408cc04c8284b056442aa0227c286c1289310817064258a383d0990091e326f04004250a6bf40b529a28434501a240d44040e425521084113e07c14b832265c8d5410010942856446d7236bd0d140d17035101a980d520d6f06bf81b2009549bda4227016a9106e08360296825bd0a4c099707d3a1550239e07c144db94378250a2c180b5484b5044f865e40f82852607d3a265c136e11cf286f0629062b86f0837160bee45d702fbd36ec0bff4d15a1b4936f06bf608008bef42bc83ad80ef007dc07eb86d111b1e86c843450345c1b3c0daf05f7219390ccc62ee1bde93f143730de68da50400838ea1ba4384414f8dd4c51346d7c15910cd89b8d468b81b201b4c1aeb0da20449d0ce20672078301fd91e4c8bba0667815100a820a860b9d83db91f6e8fa7432721104120e06440d000f9686cf0333c5f742fbd0d9c86d0434501a380da406d936df1b7a1b5f1b7d05a7a1b211a2e0d9e0885196585a3865991b3c8d1706df8cfe8345171c895a06ce85f7a363d0d90868a068b81b481b5e0bff4321064e82b22327d1b5c8daf436c21b650d140d17034681a380d4406aa06b381b480dac06a6036401b541b7e0dba06bd81b40221405f545f7217b00bda05d50d7586c58366c1b440d771b4b878310b68d9c9b4882110211c2dc42eb817de866c4d949b40820022fbd0af20af6169f04004250a67e508e8047504070251cd73c12850ac89b2e0cd904004250a15910cd88807020286c9c36588a9702a6056d85f7a19b133f28651032906698200212850ac885680d8f012a9089c096f441b05aa820022fbd0fca0bff42c0816a908300cce184f04004250a159117de866c45fb817f00c841afa42010201c33f28a9702a6015380ada9afd42d882d9c0a3006650310a6bf80a88275e0a82159208008b4f420c85a98200212850cd886700cfca11d008ea080e04a39af08743067982b226bb10ad00cce19fd0bae35cf04004250a2218088a16a60ac88bef42ed06a4018ee1a920cd086698193e93f70b30836b91b5e86d8436ca1a281a2e068d034701aa81abc0d67035d01b581b6c069506bf81b201b7e069206dd035ec355485f9032102c180b548b4f42d882d9c356e0621427d0199010de0cfe4234815542284159117de866c461f819a50cf8056d4d18021bc08d2045048c7a14542834159134568caf0334a33f9197e856502aa814d90a0a1a970276227e9119e10da0bf08e660737030590b20313e0c88051845b38117808a016a60c520c5734570c770d310159117de9a7642fc819083450864e4345036bd0dac0d170354835fc0d900dbf058302d3d0b6206290310a199019fc8aa702aa89b682b222fbd34568c1e03090327d27ee0dae46d7a1b610d140d170346836d81b7e0dba067f215940cd28536197f056445f7a692434568c1e03090309833420c9f4b30836bd1a2e0695035481b201b7e05aa45a7a33f916ce0aa702aa8114109b084f808d3056445f7a19b10bf20642061b830fc3450864e4345036bd0db086d9435d0345c0d1a068e0354836e81af60669433e019640ada84da42740273855f41591154e295a0a5214c217de91da345105241dbf0d7e06c7836b8160c67f208008bef4b952175433f29966420202fd80942856442ec02eb80ccc05e602faa17b43408868a0351012a918ee0556067f236fd0dc086e1468b81a340d1c0daf036001b24d00c35f81b1e0dae058319fd8248867e9209a24fa18ee16ad0c9d0e0f0a090a46326b040045f7a67bc334484ce04cf0267c0808080f05fb19ce829f066890ac884cc074f01db01e7e0f4f03d5017600bb4054402a082a180f42878643ca23cd90f328907022081244127c86f6437c237181b9e06e207330383c226c052629e519a00d4504a142b2219b10cdc0c7702f30327d0bea8dae46d7a1b650bda068a068b81a380d3806a206b381ae00d740d7f0364036fc1af604aa42ab033f90ada85d802ed02eb80cc80b06048b814e02d5a0b4f4c5c8abe88db1136846388de835621a340db00c77193f142f333d06d24345031dc92841001094285644cb7831dc0bcc0c9f42faa36b91b5e86d942f681a281a2e068e035101ae80da406d60353035fc0d900dbf06bd812a90aac0cfe4cb90103932e899764321016300cc8062142750275855f41285113e0966252d0bef46578bff82b2233382b6c11380b548aff30bb066e0cd90bff461f0b6e832c86698200227e909f48846021a040e8b6a063550c9004004893a1b490d140d8f02f305b012e3816ad420c96fb8200a128908ec08ee049f076a8200a12890bf08af702be01d741dec07de03f4a1fb80b4285da038d21c710f1c8dc606e78265c0df206f8220d05f8437b21be11b8c0dcf07330383c182c89df140f0dcf037c093f82770a07844f050c8251239991cce873446e301b900dcc06f10380037d831ce04b1424909878c7b85f8868786798200a17e108c408c70911864240a0485190c8ca2c3c161c487e32268dc6070b01c680a2088d7168d0401425121b880df208264258a1150090a0510491a04208200a12890bf087054383237180dc806e2037c839981bac08264258a305908a8058824cd04400f450c2f144f07054384237180dd20e66038e83059161c16860ac463a20a0895150a210de64c33a1b9813be543e09629489022b08de8200a128908ac04b1437ca1be91bec8dc6037201b980e0a0e1e03728209913bc17070a0518b8224f056445f7a449d0da4868a06bf0363c0d9c0dbe0c63262e10c840648318b05c6160d0c5e1ecf05e602faa5ab517dc971c0b4d218380b528556022716d78b5581798b6042d9c517c1b490d140dae2d95046002c685b88c4493e98200a17e120c60b4642d1230590b0c0592104d04582acf0dc61caf0590182d040142fc219b50dc4070e0743019e5158c051d427a03138104c85860b43045c0b3516c982fc230592e42986d1ccd05b945b7210942c6c18b00c542ffe0dc81c862ace16860bec8bee42f6965486f7935886f32619d2e5086e60279150f82fc21be51bec974446e301b980e0a073402822281d09ba44de0ac8898f0b2f236b90d1406890351055342cd411aa115e5b8e0df2974446e3027788c9437180dcc06f106fb184c82fc21bc51bcc8dc60373039981c1c180e182d0dae43451685820022fbd12de85aa45c701844b4fc323c0be006f1039302e1c239417d90bda5eaa0cd08cd742a08cbf8a1e05f68ba40522411bc97a30bd205f413026182e0c1c21a281b5c04a242b22449c2cbc8a3e07c72231c096285582fdb040042512159117de86a206af0359c0d8206c506cb18208200212890ac88bef46d32369d1a2e068d035a01b081b2e0d4706af81b182164850502d2012c8096288c707c7228f80c880a2f42dc21880109e16360944897702f6812c50ab0603609ba1412080085644336219b82fda8dae436c21b650d14068d0347035380d8206c506cb01b481b6c0dba0368016900bea8b6f42dca33dc0c84112702c6a21380980856602ae032fc334c10050ac885da078f212040bd2097646fd237ed1bfc8dc603720373c0dc4071e06f7039180b4c049d4250210a00a94082647b3216240a400c5e05af218e064fc2fbd2f8885ed02fb21b391b3e86d04bafa1a280d1a068e03211787833625eec17dc97b20bd5059510d140db7067b9782825121b392ebe868a032201a881f1c90b24463947c83692369d0d14068d03670351c17dc8bcf21650dae4b9da1a28b2a425d91bdc86e41bf717a00ac9056442ea85e5d0ad8147643512351d0d14068d06d70369c224e597a09448bef4bb6a19100c840f8e4463812c50964177e43672367d0da0868a034681a380da40dba036c82ffd195e056448938335d15ac597a0ac8866c45f7217d919ee05ed0b2a242c9176e068a06a3a3c791b6e068d02a28369c224e335e0cd8975f05f7217d9179e0cfa02f6859512164868a06a3a36b80d1a16d90c9904a242b221b390da0868a034701a880d8a0d96036c816900b7285ed0859212c8096288c707c7228f82d3c327a095485ed0bed148927d30fe643fa03efc291244ca080286f946fb237180dcc0705037296e782f3173b8a3b05f686d721b650d14068e035101b4028ec2fba0bcc0c7705f7250f8326415910ad814764b958c9e8345069e89fc06a282f30bee822b04b18200a1bc51bcc8dc6037301b881c1c5b9e0bf09223060b214112320399a0d9c0dae02faa2d9832742fbd0c9c864202f302ffd0c1a33fa08028502426e020990dc48dc746e301b900de20e1e046f2287851b41411140e89df244704014382a38391b8c06e6037101be41bcc5baa224e8c57036921a281afc0d8f036702d3d17dc8bae160d05a94a268d9e822007e98893a17680da4937d17dd08264a448115046f451e041342099137e305a08801df22912237a148c05240f710440043f0f1e82a502a3878b412a91a8e868d06d3912784ef082685832171867f41b9070bc2fbd0c54062c05ffa1b490d1406ce06d705b290c905ada18ee193a0800846a44b7a24b8082a21be0ff2862e03faa2e18b28c17d50bda0b6602d4a363d0d92868a034701a880dc25a3217de862c05ffa1b490d140d8f02f302fb90b2a05f545b30b4f8250a1a880bcc05f542f682d9809548b4f425a81b2519fc868e0dc30836160d06c506cb01b480b485a1a09428bef42f682d9809548d4743468369c17fe860e02f30b4f82dca58406d74155450bc12850ac884aa4b2a015582cd82fba2cca2fbe080084a142b222fbd0d1206a2036283658081c85a40b2f2211c16de8daf42dc217b41a2e06420b2a012a91b7e0bff42ab018e4195e33fa0c90066619fd04004250a117008ba53b6186c16360b70864e461b018305ffc1a691a3e06da05f7a327928dc327e094484ca025c04a08250a2fb9096824da0a381f2a094286a205e784aa8a75855550892162d4573815d02c7204550ab0050a1290c0471445b0231c0f94864402c202ed8167e8b46458b018a0193c94561b5d0401440f02ed82ac015bd4200a10a82b64926208e30c8f038d039bca8fc56900f2496214a3b21a891a8e88af034501a340f808dae06d3951e8200a12890bb8160103e02116008b2160f4264012c50df28df646e301b980e3406e50b06882683450d968ade058310b2256f6080284a2441321b890dca8dc6037301bd81bec13fb127f091e2851040142512265c08aa08ae0ade057bc20e60826483c237180df204b14847a12341bcc893f43730def82930291c0f6c87ca4af4218a00b082d1a0ac8946f46d7236bd0db086d943450345c0d1a068e035a81ae00d6406ac06bd856f91b8c06f60250224fd121e15cc44d3815480a8404fa450b214542b6c1591149c15c50a1aa2adc09ca0a7f0a6d056442108247c1f6c8ab70272829fca09c56c80b082cfe080284a2438d21c711b8c0dcf037101be40df01157104d1568080314710d13040043448103928de84222aa1040142c301070168c84a0438e2373c37c41591131c15914ac7a55980b081489426481be528508dc6038d01c800b588bc705f7217540b222cfe175e555e2b02158e045787c0822a856202b1415750f6d0564454394a58aba831783db41c692250209a0cd885da067d0bee8457811540f80957503db255590d128d1e43450347c1b5c06d4292d04014293016102ac005da0ab302fb9178e05ac439022ed81b8c0b3f43710164441341b390da0868a034701b480db2547a0802871a471ba37180dcc06e2037c83798211e209a0bc82fba27c810022a3295212a89101b1b4f0c86031c8bff823421b691a3e1a6a0800885e0219040e82d722d190e4286e41c6d1156104d11682913058402d721c810e428dc6037201b880df206f206f7038d82a5607924a44811c90800852603db2317810cc085f0207214940d1294710f8104a245dd02cfd2a4a84c8026504b18200a24fd0940885728030ae702ba151d86330b468893946f823921bc90dc807212917150a2917049002c885d283720dee870ba1b9038341b390d1406d20a2914ea87070a078845147b836821a380db251be0e40872146e301b900df206f20a44811c90a4a052603e021ed918bc53f2098224fe0ac8946f46d721a280a88529208f2128208ba11a60b0c04de024204208200a1411140e84de02780826825521128207410b8a68c2fbd1b3e86d0434681a380d5806d929b90bef434c21a690d1a0d1f035601b6809f889fa464fa32790c3c061017ff069a0234a11a9112c0897289704014250a159110fe0440021d021e80f2487b6441322638150e06e246e3a37180dc80702070b01c801c3c149503e02522d08da08d60a14225dc294a945243692369d0d14068d06bb836b81a8e04aa42aa015b5156c051c03e5219100c78193a28e2040045f7a1a240da4146f436c21a340d5809fa427e2135009aa040e42748bff8a29146f8457814940a248a26455709c68255211e849b445c425041bd8177412820b0816ba096412aa094484c904cb04b18200a1bc50de48dc6037201b880e42082642c3011542d7412c8258c100520e6109f104d04dc0a0911db0b3104a142b221314098c12aa0d44868a06d7018f064fc18e488142fbd1aee8d7b4a3121a280d1c04d5036901b6417fe8c86193d0d7746bd21a280d1a06d203560514827d4335d288a1b6223b235de0bea85ed0955068a0362836580b4816e217de8c56280705044503229184f74345c36441088207412a9116e103a26fa1b4a0d9c937c0da10aaf12ed068d1b750c7a0832a11341b5e924e0a1d0b0f084106d9434706d086dd21a346cfc13e9108c27ea0ab0289a0a4c14121b8c1c6a080284a247d32501c7db419c03364241821041a251a3c868a068f836b80da84556104e209a0802903909450689081d093f4216a1bd91b8c1bb6080285f8483c211c51b8c0de6473301b98182c8def071b81858127e8857167f0400429b21ae10d72868a068b8355c1a2c4fea23b436de0da88d1f1a3d05440ac9048e02400120881bc45a0258c18b45ffc1281120c209a0944893f42502123811fe12c6123c12c609f893e209f5068a1b5d06b8435ca1a281a2e0dae06d31155837b237b91b8c06e4037c83758892412440bb824fe170c08af08e505c20232847186170c16842f8219820741058207431e8249e41960bf08c8f060b231991ccc8dc61cdf040142b2217e125ba13a0427f01890226c9033073321cd916f60dc6037481ba0275213be451f028fc1f0e8f7644ef0209908a808de4463814649394159125f08b86059f01f812758863a064fa36b90db2868a03470359c1af6116702b6a46d8131c3c5e267a12f108db0f1782b222b580a8a0541097c23c5d0faa8b3e027811b682b224b8026f0938e09c781f31272c050449528151478bc2698271a89be06e301bc416f61357266f0a860ac913870ac9056442fc21b881ccc1385060b213c40a821f560802856444df826f8104c87cc4278029f83eac1a2836741a280d1c06d2036c91558200a4c2d134c1327078ba4cb016f61347460b84d5d13be04f207c3a4921083a0826437121b951b8c06e6037b037d826be0f76463b118f8251226dc08ac07cc4258a47790baa091e127f05f8460b21cd90dd206e8097c22e180fc0863a064fa463c1b5c8f7643450488d1ace459e2334133d091183dd9231e8c7a03f022e1825f08bba20e70bef44ef03e1d22de0bff49258da682fc226dc137c0f7648c7a31e80fc0919a05c303059243a4be21774452e137c04de060b213c84134159117de898e02ed015b51aee86bc46bd21a281a2e068d06b381b480d640dba066ba3359261e0bff4914018700faa8a2e02770f8785f7a4778183e12c10f99056448198141116f6070546e301b8825f08b8603f024a941e2e898e0978a15b50c740d7b464fa1a3836cc100508e2847242148209908a812531eed056445f7a26380bb4056d46bba35e91af6868a034681a380da40dba036c82ffd19ac861c193d0401425124b602b24100509448564431404b0d147c0a3f07c3a3dd913bc09df0911840cc0a0887054383237180dc806e2037c8385c104c8454046f2231c0a3248ae257c12bf1f0f0a1704db8f7688ca912782b2213b813bc07d5495903c5d131c054002b6a35dd0d1406d2224f0564462b81504224e922846d321a281a2e06940358835b80d6805dc239d05dc239f0bef46b381b4817fe861a061b8a2e82180219c207415142b241b650ada868e1af704b144639177826c8a568251217e1191e05f0046f211c908ca08c7028c849c91b8c06f9038f03998096285a6060b215600a208e17438621c350dc806e6037481c181c9c0dd7072381411170e8614030b0108109722d7a094485f84382838580a0885124288218500ab00c164258a40d039a41214210417e1182c91ff24c30dc60de304a242fc2305924468e67439a211880dc806e6046f238781bec0456050f1174822481154240a45521b5c327e231a14361a2e1aca09bc09be243f0d17035a1167830a0c16846f222d82262145a080285f846478277813be08264371237180de20705070b039bc11bc85044319214640c28144a0e1886e61baf04a24378a1bc91b8c06e4037c8385c096285580a210bde130f0bef435c01b4814dc8cbe17ff040142fc2137009ba0826460b21ba10dd21cda080284a24647817c00a0287054383238391b8c06e4037301b880dda06f90387037581bf60de60727847d0104c846223fb07e046d7a31e81a2e06b20a1b0c164378a37187334237908e291e4422b022bc09628b87424682dd8216c100509448c8f02f801150224888de4239220fc08ca08c705c3a12c516ac055812ed0558144f04a2446f2147508ac056209630de608e505644543019688ec41a346c3c2ffd0d141b4a19ae8a57436e2345c6b7c1a250d141a42142c8a17463d045188b511aa8200215910bf091aa08db01411134c114e07c3a277c09dc0c1643eaa1374137c0f7643e6228fc142c8a17453f031e814ac882f08a304014251239990e68873646e301b980dd206f1037b037d80dd0467a080284a24382a38391c1e8dc603730373c0dc406f906f301be0104c893f4250210708c442fbd0c3209df05ffa3e1d1b4c8d17035a114e83828a07837123718382c285d193e86b2468b8daf864fa307c66bc1a286dbc23fc886410050bf086f646f7237bd1b8c06e4037301b880df20e6606eb03798104c8c16430b1124825121be40e1c04b142b10a3687332371837b42ffd190c0c9e4517236b90d14359e0e0a905f46e306f9827202778229c3e1e094489de02310281d11bc9136422b039990e688dc6037301bd81bec093f424684b188968bef82b22115008aa0f7643f0228fc832c1591147c0644145d04014378a379920668dc6037301b881ccc0def0707044d8127e84a04503a20f810ac209a2266209a0e0a14061b8c0e66226d04f2182d05f84318818c060b42778280c170481fc359d0c88068a06d70c9e864f2327d0c84063a17ff09de140f0dc60dc50bef43148315c5ffc128908a80420446f223fc118e12c6080284a24382a38391c1e8dc603730373c0dc406f906f301be020be093f42502209911fe04540258a130446f412850cd885de05df05f5849fa1281123c04810963064217ff040042b222fbd10fc087f0811a1480215e10d5020721a251a2c868c468f21a281a2e068d068f81aa01aae0dae06ab0351c0da810b2485b02df818be0c9e464fa43710bf2061004fd227d914fe064409db056445f7a2ffd0c3c09f6427e215084db4100117de887e043f8408d215e040e4344a1a311a3c868a03468347c1afc0d8606d70351c0da810b245bf0317c193c8c9f4832831d8216c0bff430e841850b3085d6160f04a14336219c40ce412aa09428fe707df04aa820022fbd0af2057a03ee01fa1200a906143450d86829f015240a9407ce43d8a3178134e27ea080290940250237bd0df086e606e7837980e380472420f0b468200a1070107e0472483d0b468251211c908e288ae023084b18200a41fc127e8def437c21b981b9e0de6038e011c50854168a08028428042b811c50b448de643730e378200a1bc40dec04714214093f837121b951b8c06e6037881bd81bec093f42502128908e48471425c01304258c16f818f4327e170c0585168d0b7e062f8b2f8200a12891c1c8e0f43730373c1bcc06f8049fa12810850048d046f212e0258c247c09e0093f4280a1be11b9e383e08aa04820250217e10dec8dee46e301b901ccc0dd6060b21628210410050944847142392231808c80455045702099096286e543730df682fc21bc51bcc8dc60373039981c1c05044280a18900c62305a0bf0866d431a831bc0a221f02080084a147af81ec40f68040e425521a310d1a351e0bf08531452f218540a528c1643892373c39ac17e10dc48dce4374237181b9e06e9071301c480e6c0529060b2185452fc1001094286890351010391fae12aa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17122 21217 == neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17122 21217 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [79, 86, 97, 106, 113, 121, 125, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124

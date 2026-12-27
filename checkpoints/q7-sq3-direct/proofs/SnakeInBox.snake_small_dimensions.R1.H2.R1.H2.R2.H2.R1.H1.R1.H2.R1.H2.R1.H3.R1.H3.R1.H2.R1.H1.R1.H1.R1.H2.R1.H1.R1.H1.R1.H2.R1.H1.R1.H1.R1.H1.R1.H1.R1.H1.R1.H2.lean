import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346057)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128106595147913))) (.fork (leaf 128107132035269) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 121510062301325)) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158293))) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003799)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661971955796) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2f31a259c0eb2077103ce03d390f5207acbae7092647ff9796508ca049803aa81dc01e0c878503c45d738493219711ffe5e21451f028fc0a400eba03af01de01e7607cc07cd03e9c0fa887d607d701f600fb25e4429b90f9e82b4168e81e36de3d033e178d8451378c60a8c0a8f0845a37a913ce0dbe283edba4836121a041abc051804f396dcaf1522d38b3c2843e04f38161094d03c6e92228b6e05b3016c01e3687d043e92146013cf7346bb708b4e2f0ea1d62ed0d68301ffe5e0843aa03bdc1e0e878603c4972e516dc0b6602d803b791dfc8780428c02798b984a2894362afc14b23d78190ff375a61ffe5e0143f121f940fd175ce1ffe5dc82efe218a8bae63fea1ffe5dd507fb83fec1d9e07e107ff8267cbbac0fd76ef21777509e204f42e6123da9bbcc8a7f1144a1b090d0206c8b4c90650033e5c8687ff8144814740a3b0793a19f013cd719a0ca0067c04f303ffcb8d80f276d20db4482b4569daebd975d0bb98537204f3175590fdc8f2e42db5c8a85b714dc80fd809e6b9ad0fff061381da41f8e0ffe03fe2279cb984ddba03cab4f7c1fb48b662c8f07f185b7018307ed41755baf45da442f4817a8184e0ed6078703f1c1ffc5d6603caa279cae22568b051d14f7c1fb4da8a2cf25b46aed121e9aeb4d767d1e7e0f5abacf04016ecaa10441dee078603c497598a7be0efb6cfdd9e187ff9762c1ff407e103f103ffca6e459e947ebb759ad20d7618baf65d73431501ffacf941d840ed40eda076d975f113ce04882ebe97214763c1616eabd75c875743f3aeb9c3ffc10fc075403ac03b3d0ed2076c04f3dd5687ff975990ec20ef7079f83efc0fc28fc707e75d6884f3dd5c84f3dcfc84f35d5f84f303ffcbabe558b461381da80f0d757a0f555c320ffc5cf31fef0fff076701e081fde8ff6baad56bcba575d4f43b301e040f4a0fbf03fc01feacf8c1001ba92881a076f83cf81eaf72ba0ba8865c6e95a2ef818ac0c57076b83c3c1f9e5d3e29b90fdb82b4019f0ba5c8b4e05b7016c04528879643fb21460195c8d9e436921a041a1c0680b3e759e144cf810facd641001b9f88409040b03aec0ec007682e6123038b9fa0ec66e841742d19fe05b62cf0a216814765a00021f10a8199f0076443ab311640eca90f343ae216a41a2e8a27047f5686833e171b0b4741d5a0b0006242e80971b00eac8b6e021f598e867f816d8b31c8a3bad45058296cb05d46e77a2eec0f0807e42e7981e51a6e45a3a0fd9537203f6372290b6d5ee6b9d485682b0315c599a3a1752080089266e6b2103008cc08ce077b03be9b984dcdd03b722db8a10567860a30437d068f0245d169c59e1442d568aae6a22a5abebd7315b9a00fb7afaf50a20a8157d7420021751152e0a9a2e6430bd50cf96e9ab3c2885a02c24276820021751aa5c0fff2e44972d508ca075403b883c1d1e1c5cb829ef8efb82b417215a11f41ee1ffe5ca4476f83cf80f4a0f4e43d494dc80f40dca842db02db8b9141e2ab3c28650033e171b2b325727d0ed207852e4c14f7c7ed43ffcb9360ecf07835c88ae4ba1d980f0367c60ad15f5e080089266e45a1198119c0ef6033e14dc8ac0cd9ee45a702dba47ed345ecf8c19f2e3641d66cfc541e4a6e55f5eb8d97212b51b6a4e1ffe099f2d4696785b5260f27451d02dac0b645b4647efa1fd109e80f6a6d2da8a250d848d87434081a101abc0dae069381b52d44c12200a305c6643b301e940ff15f5e0ba8dc6242ef01da2bbf410010ba88fff2dd5a12d012d4096b025b03abc1e740f3e07a721eb00f40dc2e2e1fa2d380b600b6607a3a1e893f140799451b9711d10b45a0ea1011fdd6df7813d01e6ccf5e46df037a821173fa6b3c2885a215021b790b08506a06df037a81d36108b0806959b9146e051a03cca3cd9b0fd619e18345beb2e08b7095169c05b005b303d1db7861e8ab3c2c2a0436f21610b7888dbe027a037a81d36108b0806959b90a340f366137161f8b10c85312c44a456ac49c1e65146e5bc4427a170081e8e85b02cf0b0a810dbc8dbe06f503a6c2116100dacdd0b562df6b0a811b6e8dba436f21b701b760dbe0382038bc0e100dea070303a6c2116100d2df796a3079b423f80c8908e2b3c2dbe4a231085a2cf0a2d380b600b6607a3a1e89124c865c6de181e65146e5a432de3a23f80c88254046ab2355d1ab486810683034381a3c0d9e06930369c1af609174657211b816360630024d22ce9171e331a1e6cdbc4427a5ba5ad310f2f849321971b4ba847006338353d0d5086aa4340834181a1c069206d30347c1b3e0d77048ba32b911f40641059b81269198c8b7a0b23040044933528110fe0440a8ff5079a9410b06a43159e145a716e79147c0ebb0777d92f8200224991ffe5b90420601198119c049807832ff0c0edcda0e03ba21456857c24990cb88fff2dbf228fc0a400eba03e601f511e36da0e05b3016c00f7287d043e921454a1445b661ffe5b6d076781f841e4e85182cf8342344512ca88436121b150d020d0e0345034780d0d42520800da0e0845b5ca016cc05b006f3a37a90db80dbe06ff039d89ebc446d026aa1310b69ed36e2dac220580cf96d3a0cf8040042ea36d1d0a980a9b03d8a1f79b4e83e1e0ead6a4ea6dc5b4743b221d951d6c8eb76b8d075c9fb559f0ad9996cb01ffe5b142cf0a2d3816dc0b6b02d903b3c1e0c07d403ea83f7d0fe8867c026c96b6509f16ca619748fff033201db00f1007d92d498ffb83b481e141f5d5f5e1ffe5b142cf0a2d3816dc0b6b02d903b3c1e0c07d403ea83f7d0fe8867c2d77214500f90cf5e46df038180e136c460ecc078107d3d7d787ff9678516dc05b2076783c180fa807f4433e01364135e4e192d4aa13280a6a443d42772227c186e0400449322c180c50cb7923170a60d0d908444022301a041036849a435c02b18171c98aaa0c68c0e1144a18280d848d87434081a100d3006a106af036b81a4e0d3f036a16a24135c4c0446239112d14ed69fe124c865c47ff81ef90a2c0c67029296a741ed4d72446df01ba01c0c070904d796acc88629f8806cf2367d0d020d060fee21a941b4c06a8052f10eb80f90a24d0265013f109dc8472061b812697f3e0a67198d040047ff83038451286c24362a1a041a1c0d4f06cf01a1896e00cae440da31fc0c88083f03e4214d4887ad0a9045d045aa739a8a250d848d87436221a040d080685ab030fff2d2d8f6aad4722db8b51e5a63b3c30a96b4ef0f1eafaf5a8bafaf0b06a24d043e1e3d043e0f2b0926432e330e1188e5a7f453b029980a640cc648be849a8493219710a808a4f029401269198c8b8fa4db076203be01fa2d22c297c11fc4cf9435e235e91af686810683034381a3c0d5e035303568122e85406088d718858316a287dfd7d782002175112d4096b033e5a5c8633c1158583559aad1a1695d0f520fc7b41f5a3842b416900b4a48f3fae19040042ea23ffca7b68a9602a602a681f7e07e1478f22db8b3c2885aa0e7579a45b70f1f82a4167e8806c3ffeb5043ffc12ce0f3e03d283d390f148b6e021f59e18200368d510354ddaa0f3683eb416885a021b010c410b65a2c03d003eded07c10010ba88fff2d08a206812ce04b4025b01d640ee20f3a079f01e941e9c87a903d61678516cc0b4e02db01e890cf805180fc5142010f328546b41d50790583132588b7d7d7854796368845c1d86cfc410010ba8da05425a025ac0b0857ae080085d4624121530153541ce16d459d7615021b79ad3f5a62087c3b7a1d36d8d80e9d087e03aa81d780ed40edab3e50691a13909e6058359ef833e507ba9b7d7d7acf0a21680cf85082428c4a6787ff81ff01ff60fef2ceb8fd7827a02c1898781edab3ae862a03b601e200f5807d907e701ff813ce5711b2fb0926432e23ffcb23859c0451f014800a440eba03af01de00f3807cc03ea21f580fb009e62bbf819400cf856bb2a6b1617078dc17511ffe59a845df02efc1dae0eda078781e240fb40ffa44f30267cb29c8dbe074d840340b0259ab6b4d15ee03cb419f0af7058c60f2d05d4432e23ffcb31e8bbb02ef018580ed0076a03c201e181f5e0bae07fba279c0ca0067c2cca951cacc9c12c8aefc1e52af70058403ca35f7ac6f419f0b25c09e62cc3a21f80eaa075903b0d97d87ff964a0b3020f0607a701f86cbed65ed08ca0771077b952800b094fa6080085d46c9895dfcb2c2896a2cb9a2a3a619d5a650a24596f051d078a8244028dc0a34594e6527036f884b08dea073703a6c2208bfb805d3364f9fb5410010ba8d93c454b82a6815364c33451d028dc0a240a8e078f23dd9949c05842ca7236f87f70594d1f7506deb247065c4633811c084fc0592435ca1ae90d020d06035c036981b3e2ffc4663219c06574249d447632ea080089266be221198119c42f32b4ca1448af6a8a3a252750af877783ce81f375f5e09e2099f027a164a0b24a8584ad71040044932102aa41d6485a9dc3cbe0e420e76afbb040042ea354bac8ec1462846d5282bdb41005124e85802c7a2119408d2046a046b01d500ee20778077b81e180f1209e72b4596428aa423b9e09e8088f2a3083b791474049046efa1bc90db806e0070f01ce40e0241cd22369637409ac87764775212e8144c4224afcb065004f3024990cb88fff2c69a28f80a400522075d01d781ddc079c03e601f510cf856bb2c6f03c6da9ccccab2b9446808259585c82eaa1359602e55ba1bd48deb46df01b801cec1f8f6236bf0882ea23ffcb1868bbe05df83b5c1db40f0f03ed03fe90cf858c62bdc879682591617109e95906080085d447ff9616d0968096a04b5812d81d5e0759076f83ce81e9c87a8033e15a381e5e84f42b94161700f1485182c5301e65146e55d36b9c240352b9911b6124cd8602b3fa14681e6cd87e2c43214c00a62588946830357cb1268da6436b21a041a1c0d4f034a2089832e233190c621b5546a7a1aa50d020684034901b6232a419710d500da79505054046af2357d0d020d061067a78850d51614a124c865c453b01498149c586d46aba1ab11a0c068406930369c1b6c049a4663218780c84a5a6124c865c4b5c0283d0934864223df0629436421b250d020d061067a1aa110842a38ae708c0e0292b5dc851d5851820022499afc65853440b021fc08800768a8fd56b7b08308db449555d34806a1d311d348e9b474f21b701b760dbe03710377c1bfc0dfb036f039d80ded23760ba8865c47ff960750c2c078407d782eb81fee867c2bbf15f780f2884b2051d1574d201ac94127db81d311d348e9b474f2cef00db80dbb06df01b8892228ddf06ff037ec0dbc0e76037b0303a46e41001124c8fff2beba1198119c08cf077783c190cf856b82bfd81db90a3050af6c00a15180a34222b667b23bad45128ca7036132a050d020a7606a7a25cabff35ca098783b9a99ec8c0e2b9c54ed8244012c8147455d3621da1d311d348e9b43a723a790db80dbb06df01b800dc40ddf06ff037ec0dbc0e7612d601bdabeb4223c96f3324a10fc075503b081da80cf9571a09e95aca88da571342b8a15148a8c855a7fd95711af89446d21501425409aa84d65f84133d90974228943612361d0d020684035081b201a7e496e2b40078cabdbb41ed451286c24362a1a041a1c068a034304634160d2a7a133e577aaef3099f02c257b1abd7333d9ad368c0eae2b088f25bc93226649419710a240a3a223fa28dc99ec8791652701e3145128c6703612361d0d02068406cf036b80da80cae623f1e1d8200a17551ffe054e054f01f380fc007e243ee35c44af020f1f4259010f8147405842bc395a6598791376201a874c436e038fc15be8c0e9a13099f2a8dd77982a3577c82c215cb8b1242a3c8b595c7e0cf953ba0a30577543f203f3eb8f417510cb8d736462b0315c18b4066003ed01fe8176c0f6e427a15d9c0cf95d6610b442a0436f2279c1b7c0dea074d8422c201a5699428d016101f2cd74399b35728267b230380b0809e72b9c214681f2cd743266ca46350862085b034021a092d3406810683036781aae0cae4244a5408345234590d020d06069b034f81aac06a204d715c7114ec5b12ad32c211888505d4432e35c850c2809e7033e01610189e86c846cba1a041a1c06800349548982a30422d1bd48dbe036f039d888db110613cc5711a9410549873909e702c24cd1828430434507c11c00a4b426e11fc064421eb058595810dbe036f01005ae20175614ff5c360e000721073b447d858356ab8200a17551ffe096e04b781d680ee4079e03d303d3d1eac0f5b2b70a3038add8067c29b908a250f428d8743420349cade28b6e05b303c59a11a3d1aaddc56df451d55d482c01528264b414488878d372028c014580a2804b203d0a1e691e6e8b6ead89067c29b9507cab6ba19e80a900cfe067d94dc80f42d5d586f30650033e14dc80f4289e72b4595af4acfe84f403cc35b09181c56be428c014580a28443c43cd23cdd087c277f09a954a002c2120e510b5225a160d30e2096557520ed54dc209e846804aa84d52827a5685820021751152e054c054d4d3987b5a1150111e4c3c445fa14f0881e1a2a0a7c159d46d321b550d020685035081a80ad09205ea0fe16858541043e1e4f0dbe074dc2d587ff94dc87ebd0e71fdc4147a13641942b3fc36dd0dbc86e1530fa1b701b7c06e203a403a6c1cef04a208a8480a6211559a82c253d582002249908cc08ce0915115d123555211dcd0454261e214f00a7d54720a4b0462aba6885a2aef959b91d740eee03ce01f301f3407d603ec14dc81f3c89e722d6a1600abc2dc5a0800867c2b31a20681e7c537203d02279c8b5a85802c85043e0f1505d4432e3589d177c0c56062b819801dae0f0f07e782ebc0cbc537207eda279cac7c45ad42c0010f80f2cd468266ca1a291a2c8d174340834180d080d3e035101ac80d8006d02b20130f07b741390135d58f20a30043e0f2d09264493a32b9087c42a043cb21b790b580dbe06f5158b8126e894f2af0049a820023ffc093805be0b3f257ad083415560ba8d61945dd81da00f0807e429b901fb113ce45ad42c0058911b2e917999b356032b0315824ac248fb744f381616af154dc8ac14a289436121a040d1409e705834d3aa840d261820022058a6e43b1a0800840c29b90efa84f3157f1152c0760077b15280087c3c7e080089266afaa205810fe04402819547e820022499abd4840c023302338a104c5ad428c01229a15d29968b5a85802af112165451286c2434081a2a69d52a682ea52185144c293e9b8c259c0eb00770079d83cfc0f540f5a29b9019f00f42843e2a500f16aae2a259c0eb00770079d83cfc0f540f5a29b9019f013ce488c42c0152829ee410010ba8d597440d012d012d60eaf076f81e701e7c07a807ab94dc80cf807a06619a160013ce0926432e356710d02069206d30223cab3686a246a3234181a1c0d160364835bc117e8c4f4453815f00c3c049a42bb22dec66341a84111e26ea92a68c3f26028d47aab7155c013ce067c2abcb55eca6e407ec076303be81fb60f9e058314261451286c24362a1a041a1c068a03430463669d4353c1abc0dae069381b501a9d2e6a2d6c51791f6f55754b5b03c7985303edea6e407ec07ed81e41a6ef4bc2152c53720fb905682a7195464aac08a9603b003bd81f3407e407e781ec909e40584033e552284932197113ce067c2aa8214800a4407cc03eb01f601e36c16b5144a36191a0c06a48d01092642ea21971aa7a861603b401e101ed6cc3342c0058910d908454261da1a04111c069206a391b8024d41001aa628816076b9050145128c1a036121a040d10068a02c24d9c820021751aa568a9702a602a6a68b553bc133e4c3342c01549509b34306aa440f1769bac16ba1bdcc96822a130f10a78053e053f85a8550ac1610996f42fe08008926433e01460aa1e8816043f811000ed00ed7a90109e72a8422a581dec0f9a03f203f3ea50410010ba8d4e62a7f22a5c0a980a9a07e3010140bb141060ba8865c667b353c10c2c078407b5a16102c488d974687132aca8d00d1a99ab54ed47b72161261e48a250d8486810364152811dcc85842d4507cc03eb01f62a6b41390a9a28eba03e603e680fac07d8033e1536513cf535a1e36c16b460753a7828c133d98be8a28948b10d5e820022499a94e840c023302338119e092f077b01e101e1e080e2a0a019f00edcd472028c133d9181c0c0f1144b11090d848d8644f3836f80d020d062857a35781a6e0d570357016b016ac0ca6026401df91dfea5400775a14d64d3d5275152c076003f203f3c0cf8549e44f3816126685502478fc17510cb8d48845dd02eec0c280768033e0279ca92454090f294c3342c00313da8d006c846cba1a041a1c0680068d4cac820022499a82854512a3da205810fe044004f381610952c88bf669e2289aa3803c780cf809e72a39130cd0b0052e929eccd0785178306a683c279c160c040042ea35185152e054c054d4d3883492349d0d02068403450341c231b33660ba8ccc0265b9425d111e50ab265213399189e918d461d0341d0bc2868425b92293d644c1001124e85d4432e22ef818ac0c57062d03b5c176c0796433e0146099ec8c0e060d130cd8884858006df037a81c0c0709038c8279c09b209af0447942ac99480c4f461b9508514bc0535029c029bc1f2c89376061a12700b8a2c896a0c21a100d02069c0356541982a52277d0a48089f04dda22fd135c92600d15444d419f068a06cf133659a6832ba0ba8848820b5b4fe1181c0baf05db10ba40cf80c1a29fcce0082ea34fe1177605de03d501f900ffc065020b5a19f0a6e40c0e060d01fb1a180c2e929cfc442845d14fcd0ed8078803d65373a9f3a259c0eb00770079f8279ca7d085682446216029ee54f66684d4f7c3d0d4f41152c0760077b03cf813ce53de03ee216169b8415a00b0853da033e4d09833e08a251b0e86840693cc96a84b258d10d848d8769d286c58328105ad181c537742002249d0ba88cba440d012d012d4096b025b0279ca6e407a06174911091b7c06e806f5038180e1207190398039b81d36538a69c5824d83ac409af29c90223c199c89ba46678296c0d42854a4340a002a1748267e9cd41a040d080d0e03450349c0d0d254a1b7c0dea038c81cc01cdd4e2e88848dbe06f501c640e600e6e29c5819f27134249d1974853802a52d31d094c0ceea4354c689a01444246df01b940dd00dea037d01c180e120e26038c81cc01cdc0e86074d83a9c94e4cc746634133f20e94267e9bad4dc83d0419f009b3389a1f9d32760ad14db2089226ee13cf34f613cf2b02144e05150f71040042ea23ffc0ca0067c030614d0912ce04b404b5025ac096c0eaf03ac83b7c0ee2079c079d03cf80f4a0f4e43d401ea41eae07ac29a6a12c80f1489e702c2810d8af5d4d200f14851805ad0279a8404122013ce058528ee13c0114f450660ba8865c47ff94c7d0c540c56062b819841dae0eda078781e241eb40fcf03fd03fe9a65a079642590279c0b0b467a0a300b5a09198c0011b3c86d0436921a040d080d0e03400345c0d2205859a0305d4432e23ffca60c876803b501e100f0c07aa03f201fe00ffc0bae02ed032f8197e0ff7698481e510a300b5a04f3c42082590279c0b0b461ea5f052fb297f14c050ecd4baa1ffe52f00767d2ea87ff83e9ca5e01f521ffe078129780f0682440146016b409e702c2945e07f84228699e752616972a12c80eac076e078d8279e68c414500a2c23616916878c8493a32e9a56a8a3e05230291c1d760ebe077781de40f3c07ce07db01e39a59e8b4e02da016c40fa28fa644f38161693154b3509e33b3ea56c07d145ab8279c0b0a116f25c42a5590f608512028a01458186e0f8643dd2132809dc87084384a36ec1b7c0dba0f8c102284f3cd2884f314ac00eac076e078dcd18a95594aa508ca075403bc4d18843f01d5668dd49949dc852a4477b03e6a68c54a5d1ddc0f3b07d701614a538491165aeafdb85a7016d00b6207d0693107d28200224999a3084660467011a00ee0078502c294620922285b402d881df91dfed26f2938910cd0a2805160775a1dd1a4fe526ea3b505d4427a03b992efa06294b1501b210d928681068301af00d743fae0aaa9ae18517821ba0c2c28d8c33d0846750419711b0c8d87468301a100db406d408f08cc683b601e200fb33462355a18a61df40ec603c823f681df607a103ee01fb81f3e0ec707cf012c813ce52412927b4238160c482890b3524829262144a8bbd3ebd169c0a3a2693c16b82c0134b510b40a3a20b5b48c8169d3ebe151c05480806a3a6d1b7c06de291b93ebd169c1f1894eb0514028b07c600f8ace681eef0a2f028a014580f8a8f774493a32e9a43085b902dd01d980f0207a507df81fe00ff4067c290f92ac07eb53d791b7c0e6e290d13340793412c816dc1746a2ec067c28bc1479d0a84108b425901bd11bd68dbb037001c201c0e5204077d03f6c0fd807a007db933403c841830a3ee8edf07ab81e290a300b5a021b07f75099404d904d7933c621ec1751a3e28bbe078781e590a31455ea3ded1791e3d51ec639a22d683ca547a916b547a6a3d0076e95330518a323040068c39476910340f5703d021830a3bc8b5a9fd5078a678da2d3896b6bf7ea34c0efa07ed83edca3888b4e28e8941ec9a801e424512860a03612361d0d8a86810342034380d1406c8069381a18998746e2a350a289430501b090d8a8681068701b200d0c51b8428c04636274c1e419c4c852a28d8a36f80dbc1f189cd10cba438c83a6c0a948535053703d99199c8ccf97415062428c517782ea219710c18519645df0315818ae0f0f28be819551b3c86d04d6721a040d08086689d74d2028c5a12200a300b5a28c78906d225c1001124c8466046745c9a54ca1db99e368b4e9a5905d445dd817780fd8cb6a430611cd1169c0b5a25ad879485a702d685fbacb5d0f2d0b5a852d4b5c1d8d4e800f21056827af236f81bd40e06038301c240e320e9b084594550135e516643d403d5c0cf9449a0ba8867c28a094499177c0ed7078794509a1564c3c07b7213280a6a0c4f461b84ee980023679245928e2124e8cba4295012f80a94cfe3429a814d809b00937427121385094450be466b0141588daa5521c3551330f2d05d445dd81da00f08162443642365d0d020d0e034001a481a344cac03ca22db89d04843e2860230380a5404be02a533f8d09ac8535080da136285f4249d1974d0d24292015040a540a56052b826bc126e8cce44a7833789879445e16cc1e8a080085d46885a12d012d60eaf076f83cbd099404ee461b86c94627d43c8a180076e078f01d58124cd0fd274103c5d887acb790af10227c8212126a124cce261144a3c5d0d84c43d65bc81a04113e049a434541098200224990a304d06267a9438045124a96286a21198119c0ee662e4310f52bc40b4e252da227e0c3410010ba8854c054d01ec5887a84ca02772227c186e057e48320c4f91448463642cc249d0a94cfe3429a814d809b00937661e03ad81dcc0f2f03d8933401e2ece824607142fa71341db99c4d3a0a9a77425e124e8cba425f0138509c484a2066b014151c348e1b436e036ec1b6e0dff21502256a856c5c8893622899144a49b048bc1b21870f0dc6124ecd1342650255809aa85114a998dfe86af21ac10d020684034001a40231b341211fc0a5f08cb0917a326485982c24cc282c24a5d827a443f85ab046347e1cc4026278963285834cce85834b6e82d608a250d8486c54340834381a3c068608c68246d11bf148a087c1dba13cf41eea0f5418a87388dbe036f42a0a684a2c1a51bc2a3e839410010ba88a9702a602a681d7f345a160d0a6e9a2e040042ea341a1a0d284b404b5025acfbf4161212253d6e7fa541989ee33da2080085d444b3cf70a2404431a7e421220a0b4875403b883bdc8858118d8ad9040042ea33fe1152c0a9702a602a68153605e0075f83cfc080a05d805db93ec10ad0502b281f03e1da080051a27af236f81d36100d27fd45ad914822c18db1d40c5124c8584154127c2440960629444703659093486850298126282c045ad832e233191b4c868106b58161213fc19711976500d2807a19080a62065846cf21b410da49fdc434081a101a1c069206d301b280d225013421a81610879a1070111b16f9849324a291234893b248d0f87428d4ffd849321971452085b003ef219043f10065846cf21a040d780b3b42ce223e819cc4e6e09354ff9442d130cd0b010a3a160d0b169fd24ff567720ec6a7f5010018a1a442c2488afc39231a48fc27b8888949ea21faa9e361e820ad04fe5268b93d3e488c2d989a2f3f861974a6f59ebd040042ea33d6d12ce04b404b5012d81e7c05d902ee0883d0f449f8a054302a3819f6100d45cf81e651d36874e677b036f80dc00e769e614fbf44b381d600ee40f3f078b33dc492228b6e0f434d1727d713ebd152c0ef7078f33ec116dd3ece201ac940474da4915fcac28e8087c40f09d0516b67a6b4fa79f27040042ea212d012d4096b025b01dc67b653dc49f2849116544b3e6588629f8806cf21a041b4c0a3a27cd028dc3c650eba23fd3e5916dc05b10fd5079042d80792851d0ede8200a249d0baacf6a4208811a408d408d703b883b799ee20efb45b70247d1bbe86f0436e036ec0e580739072b82c188900438c032c219651dfc8c7f12cf831780b32855803c02ad005eb4161638fc12d012d4096b025b03cf89e001e2a9e364f4f2488b3d880f2085b10a9b33d703f542db80b60229267ae0792836f10a824d5ce59a2a7c10019222c50d22160fc3916cc05b008c6923f01fbc847e229a081b8200217511ffe081a04b3812d012d4096b025b03abc1dbe0f3e03d283d390f5205d902ee01e819e4c078a428c0883d151c100d474da1d391b7c06e0036f039d89e5042a02619b26ac3f1ec46d05b3016c07e10fd5e0b001f099021048805b713c010a24051603cca10f89d04c3a54543033ee77b410010ba8865c47ff815a09d988cde065d93bb912ce04b404b5025ac096c0eaf076f83cf80f4a0f4e43d48161481ec0f2f6781117503c5412209dfe0a3a3eef0512028a014581e6c8799429a93bd83e301e8584270cba46dba1b790db80dbe071783a6c201a70ee9dd48582274221879214c3ffc9dcc0ecf07834ecfa76893b8d0b0b2a5a0800892642c2918b89d9a8466046701e048b90491143b7216d00b62077e477fb0e0d0c820a778215076903c2816148c5c10c88c5b4ec843c281ea41f8f3a969d8a8582093a4e84832e33af8198c8da6434081b200b0a18a60a504eb9675b21e040f4b3a961ffe0f0607a74ea58200217519d6084b404b581608a0cc1001124ccea5423302338125e491162e401db90b624e9f1dff0585254b057880c52a45a8c6b42f89cd1065c42c292a5824e84e842488b18b80b684d360314a1b210d9286ca4340834180d080da6035d01b40198cc5bb42002249908cc046803bf218c0d70c1001459a1752087c0b6e82d70efa076303edc9c90ce79442d02c1a1b5d05ad169c05b10a9b21fa99cd4443146cf21a041b4c06d99cdb0a4f3fb9065c461f8fe7e70a429dc160d394a0baa86de037881c000e200e760aa43396993588484026602ff822f09270123d05d5436f01c001cec154864d622f59099840960c5286c84364a1a041a0c0da606d78197195144393198d0400432e22c188c5c4e2720b5a2d380b6215365a34b0e0d14ee0a7a2545018a50d9086c94340834181a5c0d3e06d301a881b5e09ae0663226ed87fc0630087c0206d529496c9791b085a90b30c0e03060303c0c144e1145b710bd41df40ec607ed81fb01f3c09e61144a361d0d080d2705834c9686632190414cd2eca9c00843e0f8c23be81d8c0fb707ed81fb01f3c06de5144a36f80d84c5aa4340816000d15350a9b70858026fda1f300fb136ae0ba8865c66e0a2ef80cc00ed7078783f6d99f442e904f30223c98760f6e6221236f80dca06e806f501be81c0c07060384838980e320730073703a181d360ea7263a2127059128684034d01a700d580400663db31750d020d16469f03418135c06a204dda26e90a480a7a053b014940a94897b429a810081f2c84c82cf1040042ea336ad152e054c054d03afc1f8c04059a5d040162d5324d41b7c06f1037f01c001cec444221c2a124909aac9ac96d74d9304f393664451286c246c3a1a040d080688034501a840d900d2726ce1354a6cdd358020045a881dcd325a1ed6962444478365d1a1c045434e30926432e2139088848dbe037281ba01bd406fa070301c180e120e26038c81cc01cdc0e86074d83a9c9a8eccfa2174931d109384d6e433101da00f0809e70447858910d908d974340834380d240d1a532904005144a1b091b0e8681034201a200d14069803508349c1a7e09e726aea2018080c086f21e709e726a713548135c04004447826ed9864852504bda201e649424990cb88a3f029116c484932197114f4051626a42148a225c26ba225c3be81d8c07ec07cf0279a6314216813cf34ea82d6885a04f3ca94a5574a9988b1068aa6604ceda5b6046087e3010140bb10a3a0d8496891b0f118d4244810c410b6068256dc10ca84f3c28e877d4a94877d2161496ba0b570efd058596bb1f18436f288801b7c0e9b08068fee1a2f417510f980fc602ec05ada17ec1d780ed40ec742c2ca9985834a96820281760160d0a3a09e804ca221ea383d0e1086dc06dd837f80e74446d09ab05840f84cc96a52dc911834027eac341410017e1cc11a123709e78bef4cfc024930748972307161bbecc780de5096688b908fe2e6d06122315c2a0a534c911836127eac6c3419f00c19231e09dc889f061b88e188ae5329099cc918d434021a040d1406c8984d05d4444790dc4189e846142fc01a290bc2868102f6034f82bd696a2135d0461423022238088b0cba124c84542370043b845fd32dc998022899985053c029f029fc2b3a96a1036a21b590d080d0e068381a50231b0c962d16118d8c5906c246c3a1b150d020684068701a281a4e06869959053c029f029fc2b3a96a1036a21b590d080d0e068381a50231b098a1a8e86a44340834180d14068208c6c6148350a1a890d020d06034003458231b0c06091009e6033e02c1898f2cb7902b40223c99124c92460d473fa63da1a040d840da611448578898bacc102611cb6f8200229e8145e4c7b434081a001a7c06c21144913a96bb8aa16421011d6c4d741a28988f317696ce1fba0db806e0039c81c065c4c249d197489376539229bc837236594c860174519b63a332539852e86dba1b850db806e206ff039de5c4c8a250d84868103450223c080088bf4230a108086628414020a931490d020d6b03644c49869f026b8137486a246a3234181a1c06c906b78313d0af909fe0800868a035081b202d5c88bf4627a1144139c4331420a09ba844781150187e432c117f228943612361d86f6437f985942f28b5b06c246c3a1a040d0806a1069fa3c7834081a101abc06d42611930402a04223c189ec368117f0926453b014c809348446260c022fd09ca09cf04dda52c8627c34591a348d06068701a881b2e09bb42730c4f8493219710a500a4f066321269187c08a6045fa26d844cc928b189f0fff2600213d097623daa1ffe4bb107b5311091b7c0dea070301c2497500fff030608a251fae86c246c32361d16d605b20340834180d080fdf43fa21a281abc06c806cf034bc0d5c06da069381b5097ae04d5426b2c05c09940996222301f217e3c1efa0cb88701437001bc809b209af25e4015019770cb80029402479198c88f60453c71e832e23ffc14bc4bbe066332ef10a600c4f43e4230dcc6c43ffc970b03520cb88cbb03180fc7429a41971211c85290663219040c3c05c619cf42fb430510dec86fe06c2434081a841abc06c8974b092744af012c049bd2e7c211c853202a0214a02524313e088c0a4f045fa150109ca26ee0cb8852502a02299814be0cc65126818c4248213f25dee4b8946ff21c050db806e006db81bc933ad2e1c2eac2d5e38fcc05c44c0135a0a62044603e4222fd113f10f6124e8fff02928293c0f7c908e44753c8b83492349d0d02068403640361c451218a60ba885ec09bd08e689e547b30a814859631316d68453ca9b8825c43597df019f00c18b53a0c5407fe9561040044932102810fe044003b403b5c4904580a96b6860c952d4b57451f03bbc1e752aca958a4afc24a00183096760a3a02002175184d4416b454392cfc96780ae625a092d090968096a04b581e700cf9091295a724460ba88bbf959d05d442ef12b3513d52cba0a3c426a20d7908d484ca8dbe038c81cc01d364b0205731074913d52c1209e8316c177b92a2d4bf80ddf437821bc50db80dbb06df0371c1b9c0de706f701c701cae074403a8039387f70caca4200a249d0baa8cba45bf01745172c05ca049ba22dc199c88eb18efa56fc81980b3f02cf0104917ac899b085942352565c26586efa37990db806e2039c83a5e0bd4216895b2caf86557900d851d12bcc3e30887a256586de85bf07c611b6e86de436e036f81cd605d145cb01728124e8cba46f5037bc1d36429f449ba333911d64a9342bc07c611b6e86dc06ef8395a00ad2b490f500f5707a3a18300b551032952f2b2295a0ca9795934acd25662f61a564cf612564c2b9a564436f8188d06b60c1924460c184222654c4ac0861381e140f520fae07ff4ab5a542258090d848d874362a1a040d080d0e03450349c0d0d2ace9532caa52c0510c884c50faf03ed0183254cd033c74dc58090d8486c54340834380d140686086412a7023041b090d8a8681068701a280d0c10c8023030cac230cd66408a50c520bb10bf6911721660b543bfe0b541f4a0ed00ed782c70f9e90b30927465d2331c16fe429545cb024dd14b710e64bf8f4e20c83042a2a6c8a4a1ffe0fd747efa2d783fa520e52d16432236aa331a0cb886c246c32361d0d020d060342035781aae06d4081207874284525049280d17a11de124a124e8dea070301c240e320730073703a186d0c24de0ad1296e8c5d277a0800ca61124d040044932160090b28466046701229230d10262d1616d69073065004f30267c94680b061b8b0e620949c8488051d10e5592884a2a902d09276522236f81bd40e6e074d840347f700ba66175bf2f8200a17550dbc0721073b111b48722057042b8afcbd0ab005598543118d8d8d414e23130463642bc160093004a235b8b128a87310481660a7013d094483b9a2a448d97427a034381ed68d1a022a2a15832e327b0943c866203c249f782002249993c28db74370a1b700dc40dfe073b927e1119c08cf024c0203824ec41592204b11b40d9086c946cb21a041a0c06850349034f80d500daf03589266009aa84c4150b826b81dcc84ca0775b26bd2a04dc5a40b520592a4486c846cba1a041a1c0680068d11851231a49df8ceb0f0f1800236790da08681034201a001a2e461448c69277c3cb449d86e2d2776147505ae231b2176080089266204a1b210d928d964340834180d0a0692069f0356c0d3206a20354036bc0d62499824cca2338119e080e24dca2d580b580eff43bf2a85c135c0ee664dd219449366c9432325c938a4dc0656a09e876e85ab016b01dfe877e64d783bad9356853506df49a78643902d914ecd772822c135a0e000e760fc7b11b608b4249d1bd40719073703a6c0a949e1c0292024dd0a80894f05cb014d119bd0a56542f21fe08008926451d028dc0a34498744670233c101c07744775aa85c9286865106438897114ed02da90b2c64c223fa1e31876649514633c2cc854701520201a874c474da1b701b7c0dfe036f039d892be371624b6ac0010da0c46d0342110fe383d236424941001124cc81660ac82338119e1f8f6236910fc09aa8ee642620fc34218c3bae0ba8865c430b054890d90c46d0340910fc09aa8d4707b5a131008a9202a2dad098a0cb88fff1a861102516b686c8432201a040cac8da60318833190a63042a926b24ce0cac863192710a8e82210a8e0806a1d311d368e9e436e036f80dc5089a1aac0da620681074836f3084639d4249d9242492746efa1bc5210a86dc06df01d30201a445f2175b3ba8249212454cb033ba622fb08460eac379d0de886f6436e036ec0dc40ddf071f81bb80e3c0e9e024921245201a445f21c6b3baa450219e8151c05480806a1d311d348e9b474f21b701b760dbe03710377c1bfc0dfb036f039d80dec0b0691f145c80edd040062040206d8a4514160ba8865c646c2315818ae0661078783d681f9e065546cf21b410da28681034201a140d000d17036501ad013ce3cb2236323f6d10b4118d03cb311b40924c43f026aa412e21c41001124cc8c5423302338119e0468024c01dc01dec0784040382038816e89e722e407c603b7518b8916018a60ba8865c6457218500f5407e40312a1b210d948681034201a000da009e7239a01fb1916007945fca8c5b05100f4260a30118d8c2309e6240b23cec1f3448a7078da1462352c7c600924b16c2154107548f6e046c71bd08ba2361a12208e380b062445121f90ee00f3b03d548878200224990cf8488c427a01e6122d210da0447920bc314c8a762d55189886443bd81f3407e404f38a85c0cf84409436421a040d240d3e04d7481082ea219718f9ec864430a018540f0809e7062731cd00d908d9743f621a041a1c0586034001ae01a344614442d05b5814744811427a10dd47b5c2798900e4809906106c24b4a21a0408a47e4a2aa20680230a24a78314d211c829c0400423021148114e484a434081b200c50a306436b234382d16069490750400434001a4a41d4100119ee159d5643036990dac8681068701a280d28046042290229c8a78206e2d16462c4acea36990dac8681068701a280d29098a6e2d2086117e86c94210022981a0c433163bb849a82002587586fe0454219f30cc808450cc6902c853e0aceaa85c1b4c86d5434081a140d4206a004d716c4a204a1b210d020692150bc80ea0e4416b849332031aee424998cd0aa16452795b8861f84ea877d210fa3e9415a00800c40c442d0217810cc47d2040da1a010d048d07434321a041a0c068406870353c0d9006a406ab81b500d8a0a3a04932249d0ba8865c4ad4a28fc0a400521029111a0109e8416b56ce8d6b058004108206b024dd855004924248a1f090f72846c047b0241c144c40bc02842fdfc3e94249909300a3a8e7b09e723dd221688f8e44dc4f8c210f885a517d60ba8865c430a019880f080c4e43642365d0d020d0e034001a481a35098a1474473a1b8b47b0828a014580f8490220f7306b1434283658314c17510cb8c73b23c8218500c2a061603c202eb80bb407ec4627304f888be413d436421b250d9487f04340834180d08067c035101ad80da004f407b5ad9c98892427f42c70659a39e91da815cc168b033e11dcc82d6c775622f813d08f08c78389b943941ecf0400449324368111e2a164314a1080114c06c9440da12691a0c04140527a3b2827a0a85c7b3424997f5e41c8427a03d9921b44765550b2293cb97c29fc14f4099f23ac2febc08008ae6231625a2c839084f4150b2d7711ecc842004e70206d0828a61282d6c74c027a014500a2c0f66607a23ddd86d6902246df0fee23a4d117c8c58c54e073704411174c8b7702e2919a109c833b56334245a61b2518b12d165b5a0800c723124d47348e4d092746dba5c8d25ca86dc0256316882ea219710c280784062721b291b2e9acd43420343810cc0d67068d091a42b641001124cc1ab423302338119e04688d0d067c47090a6705c784aa82ea2197118ac0c57062d019841e1e0f5a07e782ed813ce46f14289029fc160c470b23630655842d11c14852ec6e60cab06ca08430f6ea37c221b82190885e034021a091a0e8681068301a100d140d3706abc6d687edb0c7d09e80f6e444781150530618a68d90885a051d1166021900fdb42c211b78827a867c0657a1b410d0806ca0314213d0187e3dba187e053213ad431f427a03db9111e0454061f822fd253c313a111e08bf445d8115059128f6e42640127009e82c00206b012451f2c88f64a8105840657a36790da0868189d905d4432e31a590a2446b4462b019841e1e0796451b81f010cf8065961ed30e1c6cf4279c160c05d4432e31aa10c28078403ca231398cea06c849164611a35123bb81e36c5f446af30e1e30051a708d3a067c051b9053c3c651932305c1001124c8466046701db97f8717220800892662f8a16008c90885a234221198119c08cf0234012600ee00ef603c203c3c100e080e816f4675233ea3c6d13cf19ea1ebe95e3022a09d684f3919bd0f2c918d434021a040d90067c0c5305d4432e218500f2889e72208118d84f391930542e0f176332229fc14f40629436421a041a7d00d609c8067c0314a1b210d9286810683034f80d8009ae1aee31038409629bf493c88f18adac24990cb885404298014c409348cc645bd866aa313118d832e219a418bf112e13cc04004493318fd08cc08ce024c01e101e1eff1a0cb8c63a231a219840cf918b60ba8865c430a0198886e2313a48d249d68c548a7f053d024990cb8b6758c5b15510d0143710c53168b8ad7446c4c3f461f078d918982bc518520d008d07522721a040d0806c8036a23068493219718c168a3f02911186184e61a028c288d16468301a88b624100108c2961c08c106ca46cba1a101a1c0690068d45f78493313a50d02069206d3056748c028d97499703439a6450e04314435790d6086b1434081a100d0a0680034801a301234c5d81237425c1f3d0926432e21480b6e513688ba68926432e228fc0a400eee078da279c0cf8051802a0235790d6086b1434081a100d0a0680034801a30231a3f0e448da2c1808008461423021058a4dc10da20641001124cc5c64233023380f080f0f03b72ff0c13cf17220b0b07f60a30450d122f45a1453f029fc14f4051803cb01e501e3e45ba03c821615240499c4d66c10010b0845ad427a113711e2eb5dc44478a85908a209ce0a5a21050992d16a91b7c06de8af10719073704411174c8927465d309b5226086783d5305d4432e3164118ac0c5703cb2279c8b2a918d434021a041b3c32be160c44e94340832bd89d81b420ba8865c62b9218500fc8079444f3915dc8b0c45800fd90585062721b29359a8684093f1ae2a233219f02a043fb847b5a36f809e8446b2150429088c6a1a010d0206c802c20c4ea2ac83c7c13ce067c22b5110b00b081f0989d5085a2216043200f208584093b1151c0cb0879152cf8fee10f248dbe111001c841cec446d8723453d44f3846350d008d07434081a100d9006d40ace82c18314c36f80e420e7622a32ffb188da055a0ae3067c87290401436f01c000e420e7620a98104988da440a09a909e68a730926424d22c18843d14398a22068103490161227541001124c867c0a81114341236891a420c0105811b4450e434081a481a7c049a44d7012a02bd2117a080086c246c3a1b15880486810342034380d140d1e069381a181234881b4493223dc89e2126a0d00868102c244e9858344e9868f21a4544920681068701b480cb2a243447505d4628021a4544920d0e8817092642ea2246d1234846e047b812690d24868106cf04a540cb085e142fc91c584bb89fb820022499127408da0a4d845e83420345e180c578a13141001124c868a068f0118508c0891b448d224e8082c0847025410ca827a07b282c20223e121410050baa896e04b7812e009720770079d81ea81eb4041005e783c5913ce443c225d11319898e04f48803067c8981067c225f913008802c3ea224a079aa216118da25d81e698858118d87d50a564609085a2243312208802867c21f5013d00f34c49442a08295c14ac113046df01c000e200e5b07478269915b644a203d225b6046b03cde124e8cba4ac7024dd172c0ba64735a1b701c1e074c04eda333912ac229b0b4d448d470d2500d0db80a6f029a814e14d7428192b428c5e023610e2432cc18488909121688681e862d58269a09e807984583045a4b5742c191afc146878d429394a8415c50ae0c478420f017da150c100588e809a7442b841282eab11b40ae2857044d3a15680c0a2f5a539017560c950b7e0dbc8dbe2136a44c10a707af20ba8865c430a019880fe08794433e43fb9fdc236f80dbd0316161e09ea043dc29286dba1b790dc286dc06df01b880e900e9b073b841f8196ebf70196d0508421304c8826e30ff84bdc29dc14f443fe2cb3040142eaa130012ff0e020dbc0700073b0135583ae135a0a6a56620a303c5a0f0a0788201b08eb129d04014248aa2000854267a0eb110320edc85b4881b065c432ca19617eea863079190680434321a041a1c06c806cf01b140cb08659511412098352247b0acec19f02a4486c84364a1b290d020d06034201a001b360d9a034801b40237406584a8d8659a1138c4e8340928e82c0c394a1f6877e857343ff83691185842b857082c08629846f84a280cb286320318089e093fc545036141e610cf8540a160f0956080089bb441704dc8200224990c4c86c8436521a040d080680034901a401236891a446f811b891250fac0b050e320b048d7e0cb8c3d3218501965442a063106632897d0da886d6434081a101a1c0d1e068381a520ea41751177c0bbf076b83c3c6000879646cf21b490d020d0e034001a45141c24990cb88d9e46cfa1b410da48681068301a101a1c06920352835581b5e06b0034890ecc198c85310321015010a4c049a423e0245d82221422124c86310527019a916f69e2e124c865c429287f710a600531024d2331916f456460a38413d4806a1d311d3c86dc03710377c0ded0aa2124e8cba46f5039b8211685b902dd05d0851d4382893b438c8318014a1133c10050baa85715fce05709cbe8401832ca18c00c64a6fe1b3c928a434081a008c6c12c81474124672cc18a685e504f61b4c8c1a821e104a0d149169434081b09144c349d86d8436a1974879e03d303d6d3c34100184c884540423433383642365d0d020d0e068d430188cba2898b57257fc451245a60ba890ba44e7017b04dd41001124c90da21ab21a041a5c0da60867a1b250d948d06034201a580d130d3608008926434401a540d9010cf46d3a34181a5e4346045fa1110088c086f424d21085fb8c2499117608a602288126986628a4f023884a1849324368117e8446024d214c880688d47435221a041a0d046686628444117f0400440da59ec437c229c08a4432a253c313e1b0e86c54342034381a4e068686470461423021001124c8446022216c5a0912b4608210418116ce836f809228492439801cd01cdc99560800892646c3a1b150d080d0e069381a1809349087103706c246c3a1b150d0206840687034781a4e068683a9046142302111808885b260800c2e30ba90fff1144b0bd43f0c1b780e5c1f180b710f1e43064279854701520201a874c474da1b701b7c0e3f851f05ca05cb412b82c30fe38853ec2d206df01c86153c2a5c0a980a9a0202c28e86dba1b790dc2a665436e036f80dc40748074d839de095432e90cfc0cfa199d06de4972a36f81bd40e9b1fe09104832e21b210d9486810342036980da0e4ba124c865c613890ac98208861e031421b211b2c8d97434081a141a1c06b803588346815f6846146731695849321971198c8da6436b21a041a1c068a034a0590c230c1472078c10050baa857142b822ab8155e3fbd17ad427808030dea073703a6c8258441284c884540fc986b88306104f60aec1831e9ac32e91cdc0e9b3623103e46df01c8482a67e3e133e427f46b5a35b91ade86810342034381a7c06b8034d0351884c809ae0447c15c84478aeb82de018c084f49553163f05bc15d50b6e1f6f043a021e0412844781185256c2bae0d02068a4b0308a702302573e0b4d090449350448898412c82d0afebe1cd68e6e436e036f81bce06f183ab0454061f857e82002249908c08461422282238b62c3ffc0f3807cc211107d48200217510968883e080085d46124a2a5c0a9807cc02b6235990d020da60ace82798a8ac10010ba8c22c425a025ae121c13d0ffe4279caf5c5788230c36990dac8681068701a280d280461423022238adc424694a8091521a3d0de746f521bd90db80dbe037101d201cec0e9e82f50fff211103c180fa809e68331122c0d910ddf037b41d5829f055b0acec24990cb8c210451f814881ddc09e70447826ed0d4286a24340834180d000d1650df415d4811256a0806c1001124cc1ab423281198119c08cf023401d540ee00eef077b01e040f0a078804038203883f8848804f3c02f83b7212c8147408ba04f39079910b41f1846dba1b790db80dbe039303a6c201a067c0623049d00ad88a9f03bf216d20d641751816e85b402d881df91dfe8a9f033e1076415ac856012332b850a8fc49d114fd05e20802c1140bab05b4827f091a60e6091b8200a249d09228492531fc127826540cd82002249911b608de2449412256ce904220cbc249d1bd40e06038481c640e600734073703a18836ac1b8049ba29bd19ac249d126c052c7a470cba608621745198e0538208b85c4836f256a20c6439380b12fee2080089e70b45843208340127420c1215b115ae85510212881b8acea36990d02068a06b30118515ae844521f7245583012d1806df01cc01cdc04014493a7c60830235ac0248a98fdfdfc36dd0dc286dc037101d201cef05ea10b411820cf8413c209ba5a08af1046085b7ac008200217510ad88ad742a8015460b642d9c20fd04a61acc8d67435a21a040d080685036501b440cb0c0b242ea217e4312c2afe0b54d6b1f81c2af8827c19710d700da60663217200c3c2bfa08008926443f81100093209e6829135ac7e0309bb44dd214944bdc35591aae8681068301b201b4e8c1e0baabfec4308817d82b8ca99124241a291a3486810687036981b2e8c1e117e868a468d21a041a1c0da606cb85675183d04f43ab5037424941479fd64d6b1d86c17510c5292754365217b8a8f41751826685fa05fb111582ea218a1485206ca456ba1a1017f4453a7f822e9a822424de824c32de196cc120196f08eb7f7f05d5465d219200c94fdb20dbc1f185a4b05d5465d218e018dc0bd646478cce823f3f11836410d08b5122a68296054a9f8684d5823809fa84cb0265df84c7c1065d413e44f5cc5b0806c1b852ada2f5a11f6132281868a6f4195061e5b590446117f0de746f521b701b7d03860800892642ea215301534077a030f018a10d908681034901ae0093485c815f710704945c0da877583e1c22d81f1681bc124a201a874c474da3a7962d806dc06df01b881bbe06de037b0124981bc40dd0236390c86ff01d201cecafde50a2249e124ea3020475893782002175112d4096b3ffd2c00205d049182002249914ce1077093505310a110dbe036f1f18829a850e8493a2dfc0ba28b96049ba23ac6b50c1ba0de207217f790927465d237a81cdc0e9b049ba55502e8c1751816627da124e890608a4254b84f340ad869b035580990283a17b613f20cb88658432ca88e919be18960baac07f03b72ff0c812685480806a97ad0e988e9b43a722f5c0a3006dc06df01b801bfc0e7605eb245e10974222c03ba2fc21183c118a1df5405202ea297ad48ccc089027a03b991876062848c32242853d028b80a2a04f40773230ec0c5086c9468301a660344267c80ec867a0806a3a6d62d80dbe077fa96b1e40d01480cf825eb427a03b992c5410ba031421b251a0c06992033a29e80a2c097b5309067c12d02a6fd4bd69b4d5025813d00d020ee6461d831390d9286ca468301a100d3206d0032caa99012f6088f296d05d442eb02f5c133e0b062009a19f0804040320af1018a50d9086ca434081a101a6c0d3e06a381a240d20403c4244258283b7294a4450c8a7a051381324806809ae6bb90c3f022a09d782b4100b80edc84367f8d05500573018a50d9488ba03420359c15ac8c4602af016251dfe8e4e5965a3b3842d018a50d94868403480359c122c076e421f03be90aa015b2165e8b3f123f3fde1ffa236f80dbc06f11ff603be90cf80550093aa18a50d9286ca468301a100d6c0d67056b210d80edc888f02492124515dc8b7705d3a15781cd68eff436e0379d32c4fee02208877e45bb815500b2086b94ad686ba8200a17550dbc07000390839d817ac9732460f015c10aca060502092107826a4100510b43fce077d210f80878043a03b7210490dbc8dbe1fdc019f00a3012791fc9077e9fe327c610dbc8dbe1fdc01df90aa4067c2537076e448b2ff0914fefe6222661a42124ebf83197509374241041282b284129fca81249092288eb72c70927465d237a81cdc0e9b088222e9916fe05c07f033f957f590c8602b00b3b8493a5b4c2d843f904249212451b7c0dea073704411174c894702560937832e232ec3586189a158e056405eb21568209456751b4c926b450d0401421c821dc209418c87f0019661cec074a7efd0927465d21ce51cec86dc06df039ac1bd40e9b088222e990b8405c10882893788aa951f832305e182eaafdd84c2c8cb742b8215c5180e0bea17ad16390bab05d4432c21965190c55560a6412aa0baa8cba464b0192417ac8636199d040042ea219f0181e060a11b08fcbc7eae854c054d83c791f7487de47bb23e1d18ce08fe03220e37c657410010ba8bf3d5fa38fd21096c078a47a3a1e651e6c8c67047f01910195c91534a813f3a0ba9079447bf23fa90f928c670238023f80c880cae4a8b891782ea21e880fe005e14361236190d8a86810683034381a3c0d9e06ab81a19f954fcb00f228b561fbd05a802d607928200224997e443f1c44670233c1dd6a529141d076443b2a3add0eb88c6703220cae9f8b81e450f8c8fde447f3f0e82002fc41231a3f0e448da596011be206e22b222850f19118d1235040142eaa2668099826e317ad05d544bf81301aebc34380d0c4636761a0b06033e0f2bd16343ee31f7ca1e701f3cbee40fa5040042ea2fba50968096a04b5812d81d5e0edf03d403d5c0f408f4742d507ddd14fc7d8a7a6ebee604f33ec987dba16a83ef416a9e9bc1005124e8cba577b8c5b04bf83d3846efa1bc50db80dbe06f381be00e5807520727039b822608937448382e58363805d1425722dfc7c80333a080289275ed50f974126e8de7437a237a91bd686f6436e036ec1b7c06e0037101ba41bbe0dfe071781c981cd606ee038401c541cce06de070383a78092484915e9c023bc11dc3d841ec3040d80824a94f041f8213c7d18bc8005bf01745174eb71302a521490468a3e9442d501d941dfef9d6124c8efa076303d99187e04541a8121250d3ccf9f00fd48f7743e2a19107cce054a432e232e9706aa35f052d01959199c8631066f239582d501d941dfe0f7a5f338f9d0707a152a2dba1ed219748c461f33815297cbe0a5a0463033390b120ba64b6e833b809e01ed27152053a5b89833780ba2b60e45bb82939f1341529137e134a08028cba44a788c091b7c06fa0713039381cdc0e9b0753844c17b8e36594292015047c66aef712fe0241c172c3d384257217451bbe8b7f036e033390e583e3a119ba22b808c4041244773e3682eaa325c0cf286020b4d05d545eb215711d3cf6107b0c3e1d5065214a814b40cde14e1a2ddc7c503e261eef05aa07bd218a50cb886c84364a1a041a0c0da606d78c9b0663424990cb8bdef42d501d941dfe0629436421b250d948681068301a100d240d3e06d301a640d4406b6024d21124137684de44d7230fc7bf4052e47bd2333c16fe04bc06632174514cc05c554e5040042ea213e079e0bd6845bb82f6c15dc841a02b5045d44bdc1001124c85d4477d03b180fd48629436421b250d020d060349034f81b4c06a2035901ad80934844904dda1379135cbdd35e7822ddc15dc841a02f70555832e214b91eee8ccf05bf812f0198c85d14949029980c8205c5529b040142eaa32e916fc3cf01c160a649538685d14248a29680cd80b9606efa1bc10de486dc06dd81b800e500739037e0395c0e02058c05972d83510760ab646330927453d014580a2806541ec1024dd46048dbe037d038981c9c0e6e074d83a9c2260bd9345bf0f3c00ba28f7745cb016a87bd4d9650a823d895065214a81eee87b842d5024186d643dea7aba3d841ebca3f6d0b541fda0fd885aa1fd50de746f521b701b7c0ddf0249223bc11dc10360f71065c465d28c096cb28dbe02a081be81c4c0e4e073703a6c1d4e11305eae8f5a10b543d651eef065c465d23de979e08a5705bb833390c528cde036425050364c32e94bf8090705cb0f4e10ba284ae46efa1bc116fe06dc06dd833390a5c8e16070f038ec0e580dc6070d823bc466e840142eaa22b808c404125e9e219300a2285a6433ca3018567427bc24e6897f02ca8504883604019e610f38de98410010ba88a9702a60f32c7dbc10010ba8bd065e92a2a5c0a980ad646b3a1a100d9409e60c533d2244f337169b89854a8493a32e97a1488ef02492377d0de286dc06df0379c0e9809375e7822dfc199c8cde1e87a1e1013cc922a13cc05d45245292050bac97ae13ccf41e0f9297591fd5347649150f9e03f603edc1df43d0015330f778493a23bc09248ddf4378a1b701b7c0de703a603938226089375e7822df813cc3cee5bad29c3452ba99282ea232e979003659452b849d8199c8658466f0a5050bac9206124e8cba453f014580a2837161e6801fb01f6e0efa14e3a3ddd0f8a8dbe06f501be80e320e9b1cf3093782002175179948a9702a6049d056b41001124ca48a4233011a00f0834765d87a5eb82ea21971177c0c56062b83b5c1e1e0fdb432aa1b410da2868403428345c0d9406b404f386b394be218a20ba8865c5d908f269177c0bbf062b0315c1dae0fdb43f92bf740caa8d9e4368a1a040d0a0680035a0279c52a46b3a080085d45dcd8f2390968096a04b5812d81d5e079c03d40bf7cfbbc2799e4541200acd41904947c253c49bceee878f6345e1e41a3f181f749add0fbd346956a70967d2d6c2c382260a3b44ab824535342c10050baa8cba577b8c5b0788a11305040088801b7c06f10380012490922848602428996108248de74413011d8107406dc073582e9d174c8b7702e503339199e0cdb02a52d9c814bc2dd51e240f13c1eee87c543f4a319c22da301645eb8bd682002b218111e081b48640578808a422fa080085d4454d366e820021005124e85d45ddda1b701bbe0dfe071781c901cbc0e6b02492124508d808f6048381218090a0937437a237a91bd68dbb06df01b801bf6071e072d01b780e520e47020922c5c104c0476041b020ec10743c17454b82a6c1f6e8fba47bb22d5d527c10010ba8865c5ddf2bef877b68b5703b201f190f78bbfa1c962333c46be29ef1643018a1103686c8455f81a040d840d8f06d30e594198c85e143210319832b48d7c7796054a4200217550cb88cba48b68134917ac8ace02620d6902bb88b9b066d82d19199c8c7f066f019590c622c8606632206d21900da7422902afc1a0c0d0f109d05d547bba1f150fd28c6711af8195918fe06421de0a45b417ac8ace1ad20577117362d1a0a8205d548b688c2d09a48bd644cf22f7c0be0053824b9065c5c962333d1cac92281eee87ec54cb3bae124f0927475d01f300fac0f9e57ed81f417738bbab0248a377d0db80de7037c0ed0049bc1005124e89070242824dd1bce8dea436e036f81bbe06de02492104908d804765429190a68d30927453f014580a283b881dc3a1ee50f84902246df037a80e320730049ba14d80a948a5714e1a2b99b17476f9b67c1001124e85d45db822a5c0a980fc607dba3ee91eec8f8745ab8408920360ad646df090a51bd40c37049ba14d872f817340f6304014493a32e9765a8dbe06f501be80e320730074d844c1126e894f1da00d1784de4a48a0483014d81eee8ec60248a15291bbe86f0452b81b701b760cce54e1a36dc1c3c0dc605cb8d8b9095c857905778227c768612730209220fc08b236451ecd04014abea11d8807c10050baa890705cb0124552648ddf436e038ec0e50072c03a302c5c168e8c071d97a10a4567412b92198da2e080286de0378812490922bb225a2f21214090c0412423b07b8924529c7820022499102e040c0233011a00930078407878201c1df4877e45ab8ec3914fc05141a38a94994a183bae13cc93aa0800892642b40e77d102e040c04670233c093007840787819f073ec0b061d4901df9117409e711af8ebd1730e85861d6903bad2036ebc61dfeb3ba12cf86588493abbdc62d804860248a377d0de086f1437921b701b760dbe0370036dc1b9c0de7037c01c081c2c0728039601d180ea406e403828386c0e240e5f039e01c641cdceac6124eba94577b8c5b0755e049146efa1bc10de286f2436e036ec1b7c06e006db837381bce06f80381038580e50072c03a301d480dc80705070d81c481cbe073c038c839b80e0207221b6509378200a249d0cb889070242824dd1bce8dea436e036f81bbe0e5e073581b780924b92c42092333c08ec29ef03ba218a118ce06c8432b21a040c847fc61dfeb3ba2eb304014493a197119748b1a1ccd8e6890b0c09e7093b0d43074b88dbe036f01bc4460404924248a24dd11de08ee06f3a1bd10dec8774481b010490db80dbb037103bad090a042a0427838bc1cd60708073383a78743a0eff477321910715238a84278219590a948a5a061b818c4199c8628466f29f08493a1971197486e50374037a80df40e06038301c241c4c07190398039b81d0c0e9b0753824dd6cb2852402a08e8341dd6ba1d077328cd4321805d1466d8333919bc3a3302492124511de090703ba23bfd0c8806564318a39586efa1bc10de486dc06dd81b801b6e0e16071d81ca00e58073903a3037181c360e57039e01d100e0207221b6501631b1cc17511ffe0c3f022a0297c0c5086c843408351c1aac26134284217f00c88064205ada481865d2406c120c049146efa1bc10de486dc06dd81b801b6e0e16070f01ca00e58073903a30386c1cae073c03910db280b18d8b2124e8cba453f096b10a2c051406df01dd11dd68dea037d01c641d361130449ba1600120c053602a52295c199caa1645cba8078493ae5cd0cf80b061ccd2e66c13ce39a242c30e6210a2c051403e023e5911de101b0811212491b7c0ddf437821bc90dca06e806f501be81c0c0706071301c640e600e6e074d83a9c0db80dbb0370024dd1b6e0e16070f038ec0e50072c039c81d181b8c0e1b072b81cf00e88072204830d9650a6c36ca052b816306c7284cc0ac904d28898236f80dbc06f103908124972c61246161e908a733009e773110927428b014500f808f964811236f81bd407190398044c1126e8586029b0152914aedd8a24ecc002080291305110036f81bbc06f1071f01c84092484915ca4a58082650134920788dbe070301c240e3204ee48c0054a9c9f844c11b7c06de06ed037780de20e3a071f01c84092484915cb1b95882d41adb86438263c5fdc1005124e88ee118101049126e885606f3a2b790db8059644fb04014493ae53972920412423d21208126e914242801f8f9ca4810050baa8412442b33e28200a103810761732056f22b3d120e0486132c288a4b8bc1005124e858002c302c3c6e1a04924248a23d8725489070242824dd1bd48dbe036f09b80209433190c84195a197485c43c31384e5c542e368720622f41c8787f6c08028927465d2e3b112ae048214c12a6490a948cda0717a1c610db80dbb06db81b900dd80412517c020e84e3c249d120c053524bf040042ea22a5c153607de47dd23dd918ce05a8549d0541029501005124eb8f01c76212b0090438e1436e036dc1bce0412441d07e3d1b7c07190398039b931fc249d120c04ca0fd309378200a249d126e8de7437a21b701b760dd70377011e9081c243e1cbc0e6b6d07150f167707d243e8219f00b50a852080288ee1c62a12087058841242cb036dd1b7486e1436e036ec0dc40dfe071f81c781cee05d5580b82f59159ebfb208028927449ba379d0de88dea46f5a1bd90db80dbb06df01b800dc40dfe0717839ac0ddc0708073381b78206c0e07074f01049529e084f1c54846082a54e25c65d4249d1974b8955c1e8d964126e8de7437a21bd90db80dbb0371038bc1cd60e67074f015290a7037133623092742eaa32e9188c387142560255c12ac387a5c20817451cd68736436e036ec1b6e0702070781d040e241b2a04d78276d0a5c89df46030331c310c175519748c4602a52a6091c5e8cc7036e01c09150c1005124e8c46049ba379d0de88deb436e036ec0dc00dfe0717839781cd60dcf037701c200e2a0e6703a10381c135e385302a5214d40a70090f44278a6f5602e1886197485411b170d31d2b2c17460ba8865c44f38d9546d9e375342920150470523716033e0de510c2cd7726eb2b62e4d952409c72f432e911de383551812e0b11b7c0cdb0713052e8493a24dd1bce86f4436e036ec0e220e6b0733b7798493a12b04a548c0a124e852a052d0df4d11dc380a1c0f824dd46048dbe5387040142eaa379d1bd48deb436e036f80dc00e3f072b03a1c0dbc0729073b010490b1808561aed82b7d165c85f018f704014493a32e9173605961bf6824dd1bce86f446f521bd90db80dbb06df01b881c7e0742074703a980dbc1036074f01049199c88561bec02b7d0cf29145193d040142eaa2418090423024209236f81b6e8dba474303a9c419486dc06dd838fc1d1c37d8033ca3279180e114515bf05d5462301889228a060215bf04014493a1755188c37b65b17239791cbe87304398a1b701b760dbe03700379c0e040e3b0390037680dcc0e0e03a0024dd09b0047a517c012081074083b6f3b04014493a1755188c3799425601208538685d146df039ad0e6c86de071f01c840db80dbb020921c080e0a0e7f041b020e8107604d804e3218690bc40bdf6c390927449ba379d0db80dd753930927465d2ddd0126e8de7437a237a90db80dbb06df01c441cbc0e6b07338dde4676ab3b81b170174517348cde0663814b9204436741240a6b0d1acc32e911de052e466382dfcae54249d095804821bb528c0911de0dbe0713039b8362014ba6ec29b2a452b836dd0dbc86dc06df039786c5ca70e0802b75902e8a39ad1cdc86dc06df036ddba3c32e919b6362e429721cc90dc4389e080289275ba3015291c5e8719436e036f81b6e0de7049ba12084d86104a124e8cba452f0255c126e8de7437a237a90dec86dc06dd836f80dc40dd7072f039ac0e2a0e67074f0dc4c0ba28b771b390dc586e248b7f0477833392a140cde033e0d4c56e4885286c1d360e4314a1b210d928681068301a941aac0daf0335219500c620651111e07b8849321971147ed77a4c8e32ea197485c44663814e92044a726124e8ddf437821bc50de486dc06dd836f80dc00db706e70379c0df007020707838581c3c0e3b039401cb00e72074103a301d300ea40dc6037201c141c360712072b8397c0e780744038c839b80e020722049ba253c6d94058c04f30db680a94a992453782ddc6d9e368a433e2dd58292015046da2362e02e8a1714466a35301b67b68a9b220db390cf8d1ba080089265b4521105aeec10050baa8cba448382e580ba2b6945b2ca2dfc36380cce53002daa5321804124477015646d620bd651d3a45ec113cb6af42f804d68326290d88a282b1c56fc175517aca3a74261013800c222fba080285d5426c022d9081c26a342b20226c192e064c05a3a2f5913de0b2702ca02c9815be85f205ef81410138c14ba19748b1714992d8b80b888b4742a52331c158e05360c9d058c04f30d9786d048a6f119a815296c5c1746124c865c5b2a8d9b40a94a992429b02ddc6ce4363d453f829e86ce885226bb90514150b8f5e82ea219710c2a067c0447ab7182ea219710a82362e02e8aa70d0b8a0b97052b827b8307e35341b1ea14580a281ee26c8836551b2ca14906bc0d95e53048b7f5325052402a0b654833e328c8493217510cb8b647430a03dad189c90da022a0365d09348d0e04471a719b1ea29fdb16c30fcd3cc32e914de23350c86015290ba28cdb6c7335d64292015046bc0d8da0802841244773626833e0d8b46c5c05d154e1a8cd4199e0a576b6f263419750cba5b050d834199ca9c3466f02dddb0dc15640b32b61f063da14a80a02089e107d05d542f1017c0159e2b7e0baab60e4314a1b210d9286810683036bc0cd48c5e111d2166517dec11e472a19721974866c066d85988200a32e911de08ee04f701049090435ef02972331c199e0cdb0c1f817450b8a23351afa21971468c0cc64298829987af41971468c0cc6513e0a7bd4a6c1005188c0a5a106527dc953868b97022c810a408500596056fa1438228a0c9e4ea90926432e214880cf8088f56ff05d542ac815b80ab02d6617ad0927465d2a6090a94a9924667829780a6c095b0d8e029bc19ae09ef1ae1a1f410fa487c2433e016a1adc4d6cc67700a07033e02499537ea06a15122126954c485263fb912762eb333b814dfa49e425bca8920baab3b8033e0a6fd17ae0bd6482590458493a24d80938067c6b31092744a3012980948d6860baa8bdf02fa04d6824921bc10de28dbb06df037b81cdc1e1c129d10c82bad0927465d2d1890a48054104a30129814ac0a5b02520a74009248ddf437821bc50de48de6436e036ec1b7c06e00371036dc1b9c0de70707839180e50073903a6037181bdc071c03928395c0e8806ea0727039b80e020722074b8333919bc34ea42b402798160c0cba47ff8d5506a8c87d45ab02174519d699121ffe07d443dca78700a2c058c03e92d41424ec07d04633816a032cc32e91ffe0ffa43e0278700ba2858c03fb233ac4c88350503f9214580b508ad20ba8865c465d2d49553629e1c02e8a2c3c0b1805c50675833b8698e264419460d41468dc3532430a841a07b5ccee06a58d49a080089264221041a075b43bfd1dcc877451af858a80a2c8a3a68f0a8621ffe0ff7078303d380fc207be47ff815c846be34fc028b0a9896a148b361a8602d6d0cb88629436421b250d020d0606d3036bc52a0331a0d7ca35d1afd0fff02c601fd10b500fdf4597a16610ab031ee124c90da061f812690c50853224c9040142eaa31184c888c8f05eb24350183e0cb745f502fac15ee083e056fa15c50824858a421488c687ff8d2e53c380ff707fd03b3c1e0c0f4e03ea01f840f7c8fd744f30161469528fff032802d5c1fbe857217c9a2499698c1b621a63a30dc0c50a44e03642365d21900681068701a481a34575e465a1006080285d5462302c590b1088c6445781049156e059a457ba20f90be831ee1ffe058c1a5383fdc1ff40ecf078303d380fa807e103fa21ef91fae89e602c2816a80a2c249249030cba54d8a17450b000ceb1a318d19068bc09e6020022499692a348942048102809320ed712450ec6820021751152e05e003e603f180fcc07de47dba3dd933de051645c734695a3fa3bb80f3807d603ec01f410f728f9e428b190a9a3a8d1f1455a1e8268ec248003f603ddd24ec051654c5078468e307f247eda1f010a2c8ae61df48774428b24ea8200217510968096a04b59b5c87a381fa90fa407f6077fa48a917e05d595fbb1df9706abcc86666345a6769345b03f522d5c7ef416a8b92cd00c677433bc19f68d0a01e8e07de03e901fd8160c09e60493ad115128e049246efa1bc50db80dbe03a601c65a04432e9685c340702a5238bd0e328e36436e036f80dc40ddb06f38383c1ccc06f1039c0a200092285d14487a2e6919dc1b6e67710cba43a62a5a10db80e2f0735a64682d401f400fe409e605830249d6812341744a3812491bbe86f1436e036f80e98071919e4854a9341a36f80de20492423a023a8206c07bc43e3228980c883406431888d7c32b4333da034152914bccfe60cb8aa074320a39584758170009248ddf4378a1b701b7c0e66073709bc5341ccf2409248491423a023a811d633ba19de0cf405b08883f19f5a1d910b501d961974b3b8429c03339199e33df42d401f190c88a81e0ae08ade42f88abb87ef23e391ef48c67028a0c059080085540b45818a5103686c944bd034181b1c916e197490364537036f8199c8734073726f1865d2377d0de286dc06df039981cdc26f1066729a0d0a7005c019dc23fa90b501fc20efc85a81dff33b542d40a85c3da4a85c7b3c1005124c892742eaa32e91ffe0ff707fd03b3c1e0c0f4e03ea01f840fe885aa02d403f5d1fbe88eb02492377d0de086f1436e036ec1b7c0db7070b01ca00e72074c06e30395c0e880750038c816300a948a5e02c08cdc40824882602ac82798165e8599425282e1c18bc083e466722fac0a700a6e063da3da90f9084f8086d04c950a280644024d213184c0491540cad083f04f3024990baa865c465d23ffc66a88a6e0242014d4199c8f6a466782e1c60dc10da02cc22f5909348c770267027b8468c277d4663231fc187c0b8f63c50926432e23ffc0f90851403220ccd919bc053807b524368264a849a4240811200c5286c84364a1a041a0c06a506ab036980d44050a4284233192020898e112809eb865d23339199ea81e08028fff059b0bbdc62d83254424281218659632dc02a52297866320ff707fd03b3c1e0c0f4e03ea01f84663604125968097f17a7427980b02cbe21974b2fd423a012490de086f146dd836f81bdc0e5707370cc0566108b8602e0033390ceccb0e0802894e42e8a10700b440b3f0597b2c3865d2ca2d64ac0676199d0cba57d98c405199c8b86624b0cba423a012491bbe86f0437921b701b7606e0038a01d181bdc07011973814e90cec32d765170cba47ff814e0199cb2d71935a3f5d62ee0b5704a722e1c7efc1c655f5a8dbe023a01bc42494297865a088260314a1b210d0216c9542d0cba57d98c4c8199cb16762030726472721b701b7c0db706f381bc44cb0124a39ee85861950832e9188c0cce5880a2e1808e8049246efa1bc10de286f2436e036ec1b7c06e0070b037b81cfe074403a8039b80e4409ef04a721745112e156002d08bfcc186c063e0cdd0cba4663814e05f66847402492377d0de286f2436e036f80dc00dfa039401cb04d0687010ae122b1c15b4099e09ab13230f630cba5935a331c0a702fb34413011d0092486f146df0be4d5372a68342c002ddc0b802fdb17df0bf7463c284f216ea8bf7c5fc604004ba703be8111e160b4992a1081241c18c4335432e91ffe0cce5880a11d0092486f04378a1bc91b760dbe0370037b81cae0750072701c0464ac0fd758e382d5c7efca6e5170c573a19748c460248a377d0de086f1437921b701b760dbe0370037380e040e0f070b01c500e50072c073301d181bdc071c072b81d100ea007190727039b80e02072202a52297863bca9b942c00c818644e0cce5880a2e1808e8094e4226011286442162619748cc7033c09a0d0b4885c0162f040142eaa32e9199cb10145c30103808e8045a04a721070112e083704d78c81c0b4aaff3056fa2c5d17ac859a4300017f818ee09de04f72cc1856d04d68200a175519748c46063f819d8199c8ccf05c3017450b8a0b3e02d00c7c108e8094e42260112808380589456fabfccff0cc4ac0baab1df17ed8bef85fba310442eaa17880c9c853518f0a13c8187e29f20cb90f6745ab8f668475a31782eaa32e91ffe0ff707fd03b3c1e0c0f4e03ea01f84637c0fd745ab83f7d11d631cb433b03339170ec4161ffe31c7429c0be247b5410050baa8cba46672c405170e094e5837020dca8e415a0631231ba17d9b101865d2209808e831b402d3219e02e6410010baa865c465d23ffc158e0bd645eb8c63d19bc05380537019e01ed487c842d2213c80a280b17458d02d6d0d7c8d7f4340834380d00069206d3059650da4081b484723319190e098e032b218c5301432e9199c85cc02d222c5d170ec1ba19748fff063f819d8199c8ccf18b3a11d062e40b1718bc22b1c0c9c85811503a14d409e43daa0b982d1e0802883708bc013491434193a0baa8b8718370156417ac8ac76221074c530921b70090a0ddf0923040142eaa3118627e049146efa1bc10de286f2436e036ec1b7c06e006db8371c0e2807280396039981cae0e4e0391010490ac805cc05a3a2c5d11d60b87183702f5919340bfe0302014e915be85704216222bc0aac162a080284850243010491b6e8dba436e036ec1bfc07150747014e9602e193a08028e9f43a821b701b760db70378104085c30c43c624a04914378289f989141005090a05a25b55040142eaa377d0de086f254dca1b701b7606e002c3036dc0e3807220209215905fe60bd6455d82ff856fc175511d60492437821bc91b7606e0072b81d400e02306e05eb22ff80c08135608028cba47ff8c10809228ddf437821bc50de486dc06dd836f80dc00db706e3837380e040e0f070b01c501c8c072c073301d040e980dee037e0386c0e380725072b81d400dd40e4e038081c8808248cce46678c30861988b86184c215a00ac82f02458d023ac16b6894e46bf222180d08c32a1ffe0ffa6165065c54dca160061648661076b83c3c13ceb2260ba8865c47ff818501feea9b9584c216000ad005640312abc090d948b1a0342035f85adc3ffc614a87d454dcac2610b00056802b20bc09163409e705ada44cc6bf417551ffe3069184c03f5d16ae0fdf447582e1c60dc0bd642b3017302d3410050baa8c4605c30a6e56112094e44758bc090acc042905eb22318231e2fb40b1304014493a1755188c04a21836026bc60e82f0242b3010a410ae0bd64310827780a74a77d44f7231d80cdc85f40a0b306e118d231dc0b34866e457b0aba88c7818e82cd43118113408960b130fff02b4015905e0485a6458d023ac170e0b5b44a721af91afc86810342036980d94065c46632c1211ffe0535182883da909e4c12a0baaa2ea57f982c3c17ac88b70267042c87ff84ef87b54c11829d415605eb417550b98aff3180b8bd68200a249d0baa8cba47ff81214090c04125309036dd1b7486de52fe033390db80dbb06df0333c1bbe0df706ff038dc1c7e0e6b073f03a1c1d3e07150249214e911d4094702510c01c1fbe8b5707ebac05c17ac8611026b217d017d619ba132e41160cb8b00a032b236790da086810342036985f7686ca0663219c4314419710c842629198d05d14882217140b42058017f3a16197f7417510cb88c56062b86568200217510cb8854c054d01f301f8c07e6113c8afb82eaa463c15be85f005efa27a97f5a463c0c222b7e0baa8bd6455d8307856fcbef85fb62fdd17f0a3ee916ae3ede5fbe09e65fb307a245ab87a083f922d5c7edc1f4116ae3e7a0baa865c57df82f590c7c227a4314a1b210d9286810683036985f768d8e06632bf21229e8c62188c2e20461b2a83509742fc142aa245b83e3219094fe42f5d7de41fb116ae1fc22aa205d4432e21b081b4c05e146632187153941860aee417551974af60033b02f5917aebeaa08028e2f482207198200a32e95f10049146efa1bc50db80dbe06db81ca00e5807190737010490a948538033c016910b4c8b1742b20be4d0b8017461ffe0ff707fd03b3c1e0c0f4e03ea01f841ed48fd74279116f8200a249d0ba88fff02428121808248db752fe01b705e988ddf0717839ac0b42049242a5223a8128e053802e883da91fee0ffa07a701f500fc20fdf43df21f2109e405160633830fc160c235f0314219590d908c8722c704014493a3ffc192e2f4117a621598158e041246dba1b701bbe0e6b024921245128e05a102e883f7d16ae3f5e08028cba578121b701bbe0e2f0248a1529090a0678178904128200a32e911d625fc0249210491bbe86f14242815980db80dbe039601c642220169a080285d5465d23ffc5bfa0ff707fd03b3c1e0c0f4e03ea01f8413cc2e0b17110bbb95dee2f091785a331c0c900cb6432d217c017aca92405ff815290cf02f1202092121529f436e91b7ea5fc06dd81b801cb4072a2b812e13577da6728200a1d211d2e86dc0371036dc1bcc410208028db7039401cb008248b17024285a582eaa192858be2e9a17ad0739473b239dd0db80dbe03710377c1bd406e14ced0fff03fa2b9f05c268ccf1759a2fbc5db68e96474ba1b800dc40de60249223ac1fbe8b4f07eba306d6b343ffc5b56adba063783f7d0f7c8b4f07eba306c196c8c7f064b01f21144c2ecb570306f28248a23d85b08883f058301001133e2d664370038b80e34054a452f014e909c82c8b564301a1010368d1706938b225211c88272bad040142eaa3ffc5d302e9a05eb21ce50e748e77436e036ec0dc40ddf074701b84092484914209223ac09080fdf464f82d3c196c86121faf063616a1865a8200a17551ffe074843a4a3a5958be06dc06dd81b804cd82665039c81d400e4404924248a104917ac918f0475821580c6c0fdf433722d3c17be0adf1faf040142eaa32e91ffe0cc7172d21d210e948e96474ba1b701b7c06e00371036dc0e7207190380837980824854a42492124508540856033b033bc11d60fdf45a783f5d584c0bd6460f84d59718810050baa8cba47ff8b8d8092484914475023ac1fbe8b4f07ebab901183e0cb6465ba19d80c920bea02a52b6110e32885606df01c8456fc175519748bd6439ca1b701c5e0e8702a5231f80cec196a197486f15336236f80cec448e0baa8fff02f10323c52480cb642a52306c1fae8b4f07efa23ac09248ddf52a92c148493a251d600c1005188c058943932393d0db806e006db839981cde0412518185d188a88629865d233395b2e8e9b56c8a36f881b4afbd5bfab48e08e8049246f321b881d2eb8160dc0b59a08e8049246efa1bc90db806e0039c81c055fbc10055b88840e023a012491bbe86f04378a37990db80dbb06df01b881b9c0e66039c81d301bdc0750037501c641c9c0e6e074b815295372add14493a32e9198e2d344647814e04d06a6440252817085bac845c118d0c460b1304004493221fc0884adc60baa8cba466722e18129c956916e48b71c5eb418d821a819ba4de2864a132215bf865d2b52c5b788cc7169a2323c534c88ea58032d6156dbad818637018e56cbc229cb1bc32e95b5e90364243036f80e680e6e074d95d596c88b65d170cb69e0b8ca53621fa1756082485d148730db796cfa121421ca060e16b3217450dc00e6a173504014209236dd0dc286dc0371037f80e90b44a1974ac214667223ac0e98a53b09250cba4475012491bbe86f0436e036ec1c2c074c070d827bc199c8c6f140f04014209249c8487c10051974849146efa1bc51bcc86dc06df01b881b6e07280396039980e980e6e074b81049199c8b8602e8a2e690c942d68432d231b858bc19280acc169608028dbf038081049133613560baa8bd65608a1ce50e748e76473ba2e180db80dbb06df01b881bbe0e6b0733837a80dc2049254ab849182ea22eec35d61fb20baa85e2169a0b0450c6c0b8616a18a59832d4b17c21a8066e4ae483a7d0ea08751436e036ec1b7c0de703a301bc051002c6109250927465d2331c52de86760675815290e328e3646df01b880de2073802492251c2e8c1c001cecb2121ffe0ff707fd03b3c1e0c0f4e03ea01f8413cc2d1302a5238bd0e3286dc06df01ce5642c2979688c39dd5fbc1005124e8fff1600a11d011d40947047581ef91fbeacc9439ca1ce91cec8e77436e036ec1b7c06e206ef83a1c0e9007150747037a80dc204914209223d84cb0083f024201fd10f908a260583017551974ace442f10b39d0cec955258428c9f031b2c53865d2b36918fe0676064fab0850a748bef0667813916494197119748fff032d232d918fc8cc70667814e909c8099f030903f5d52ac9ab30663218711ab432e9160c2c3c46638333c58e68bef1656acc093be853a883f01005196c8748474b23a5d0db806e00371036dc1bb60de703808379808248491424209960529e135608028fff063f832580c9407c845130b27808248db746dd21b701b760ddf037729be841f8b2151b7c0716029d21390592404914379237990dc006e257f308f6032e2b20c59168684036501b50dc241a700d588d2e124c8d170693a9949640065c838001d295fbc197158fc96d64683a90ad22741001124c968b040da25d809a296b5069da12690d0808a7354f05d545eb218d858a6ac5f086a019b92b920e9f43a821d450db80dbb06df0379c0e8c06f0081b012454cb0327e08028748474ba1b700dc40db703a3037980824849142428121064fc10050baa8fff12ac299b04cca065a46df0124508248e9643a88121410ac06e008c7819b90fe8872205ef82b7c0c529aad1faf040142eaa32e91ffe2c214677819d858282c170248a3f5d4c3e0412421502158584c0bd6460f832d91d2c86e0038084d5860d832d90c0c8748436e0e7a82eaa32e9199cac1143a623a6d0bc406dc06df03a1cba7c3ffc0a70116c1ed50de655f8a1b8874bc100519748cce43a623a691d3686dc06dd836f81bbe0e8e036f040d84ab0849152c00c9f82492377d0de48de6436e01b800dc40739038083a5c0baa907e1297032d909aa860417ad0cba433b26728200210050baa8fff152f812491bbe86f04378a1bc90db80dbb06df01b801b6e0dc706e701c081c2c07280396039980e72074c0372037b80df80705070d81c701cae074403a801c641c9c0e6e03808152914bc2b19453f029e80a28051615d183fdc1ff40ecf078303d380fa807e103e421ef90a6a0f6a42c08ae95097404c004bf82f590824899a041f81355264a8c1e0314a3f5d0d92a44b46830209d1d941349142e140a5372858002ea2197119748514028b0ada8129c85d15341a22180cf02b8215c8a315818ae12760cab05d4558f8adbd1776078403e4a3df94914053515be81fb1569204d8130b87fc8227424990cb885220314a52c84ddc10050baa8b0e022605568116e0b9a420922f59090a04cc02b3042c8314aaa002bb410010ba8ab63454b82a69541432e9170c05c00667229b813de15630f710401465d225390ba2a6834443019e0199e2b32159f892285692041255112ad39161e26f242660a7bc09a484ba2969044e55a509bc90a6a7fee53dc7fca080285d54207020dc568615121eef156044f7a285c26942b1c2d2c1001124c85d54233011a04bd687744775a2f5c44ac8bd6460f0943077d410050baa8b0e02c3011300af42a2245cd28ca80824a27a463b01214162e0bd642b30169519340eeb4de5040042ea212d012d4096b0eb11b5c8200217511ffe2b0b425a025a812d604b6075783b7c0f380f4e43d403d5cfbbc3ffc55be0ff707fd03c180fa807e104f302c1819748fff153601ef955dc0cce46678a6fd24f22af0557282e1c19ae0f6a47efa14150c6404ba44a5094e44432a9587ff8337814dc05381240a1f211ed48c8704c716f9865d214e00a6a0cce44f78335c503ca6e50b0009e602002175155a88a97054d01f301f8c07e6551722b4155da24990cb88a3f029101f5855882683493b0196518bc2a7f03dca14150974506619748b860667229b824ec07c2432ca1961190e8afe0800892642ea2197155468614030a81da00f08152243642365d0d020d0e034001a480d700d1a024d2229c117e857e42302111552dc17511974aa9b45c30333919bc248142eb2a2984a729a0d110c0ccf14dfa49e41ffe06294364a341846be06b603600196515dc86320b7d0cba554222e180b800cce47dd2337915742539110c06294575a4a68364c17510baa8c5e0633831980fa0859a4314a463c0d908bd6434082fbc8b7417510cb886c206d301b64244c17861ffe0ff707fd03c180fa807e104f3049d9531418c418cca6fe0cb28658463329418236011d011d408eb54b508461037040042ea2a8cc546c8516151c8a930545c8a97054d83ee918ce065948aa859282ea2197118ac062c062d01fc90cb28d9f4368234180d0806a8035d01b2809f8859242c8a29ec0ae818a60fe08c67110d065983e003df81eeca8ba080085d4425a012d83abe1e8a160c2a22150a0a89c13cc25eb14a0a5ad84f38a89118cc92120f78863249090a7e028a014580f7207b8481b236f80e32054a429a81eb908a815e2044788bf849321971147e052103e821ee518ce89620dd40706038c8231909c289da0a950926432e2a7bc0c5086c8434081a481b4c06d9024d2a5a4663419710e320e6e1341a15290ba28ccf052f0171453de062854a684b7036448ec432e410051974849246efa1bc10de286dc06dd836f81b6e0dc70381039980e980dee038c839b809b0854a429c0276809d80cce45c309bc5129c8897020921590090a10b2124e8946029601249135e8ddf436e07029370047a8308950d828a014584de490221eef0cba473703a6c220a174647e09682121e12460802848402150277829d432e91bbe86f14842a1b701b7c067803a61f038493a2518094c5c66188c0dce070781c500e82045a029d218844ef4249d53328dbe1341a251c0b8004924378237991b7606e203a203a5d14f41bc40e8a074a02492a43c32d41269114e22fe124ea98946df01bc4092289570256015292e9a1746124e871907370152912b61746111e52d234e4365e124e910e14b9236f80de223020248a255c0a948718471b236ec0dc40e5f039c017102e8c32e90e320e9b4109092752ac299b01b7c049244a3a6838533a95183a62a4a074d4249d0e90874a474ba1b701b7c06e206db8379c1ccc0e6e06f30124909228947132c15ca8314290a4489c1acd4864162182e40ce7831a22678200a10a8487c18a119ce959b0d9109264314a1b210d928681068301a481b5e1846093505d5465d23ffc18fe0a3a13148a2110bd005ea033301da40ff8a65e148709bbc3e54249d09228ddf436e0379c0e50072c049ba2c5c172c16920db80dbb07358399cae541005124e8e2f438c21c650db80dbb06df036dc1bce0744037881d2809248491432d299d008248482049ba23a811d631fa510ca42209228ddf436e038581c3c4baa0ba8a8c81472a150448cc892742ea23ffc0bf20bf70643019000c508feb4364212180d020491435c01b041bbe86dc06f381be01c2c0e1e050fa27b914ac093744a782e580b9204ae444f8aff8493a17514f6485f902fe032180c508feb4364212180d02049143490351c1bbe86f1436e036f81bce071902a5229780a6c0535049ba1ed9093809d744531090820021005124c85d4432e22a180a8827b242fc817f0190c0640031423fad198c86c84364a1b29090c0681068301a100922869206a381a640d440daf03680377d0de086dc06dd836dc1c2c0e1e070d81445143e89ee427c014a0511e8a770329028bc099404cc03db2104913ae8826040da25ec08aa04de487c049a8200a8ab80cb287f1462f023bc0a0a84cc04bf841285b7091907ed49fd5150c05441403287e82492a130248c249d1974a65e1437216e816ec27ac137783e3d4f648c8607f3a12180922a53c0b4910c808c3040142eaa3ffc50c2896f025c83d3d201a8e9a5377836ec1e6e8e1f143d28201425a40350e988e9b474f21b701b7c06e206ef81b780dec04924248a99605098a13e365408ea126f26ef13d9232187c74a084493c17511ffe26ef03e429199080285d5432e232e91ffe0bef0643019000fe88cc642430333c09228ddf437821b701b760db7070b038780e50072c039c81d301c360a1f4288a2f59199c89ee433a016910b4c8b17442b818f011de56ee4cb240da0ba8a7b242fc82fdc190c0628521481b210d928681068301b081b1c280e45b7016c40fd4876548c90fff076781fd10b640b5f07eba9ecc7efc227c2574175519748fff031701db01ff6a6ef07cba9fed16dc24640fdd27b2464303fb9090c04914a9a0a1f82ea2175519748fff13e5a18b80cca076c07fda9f3448cc89264493a17510bf205fc031421b210d02069206a389bbc190c0f9747f72121809228ddf436e0379c1c3c0a1f452f014d80a6a093747b7a127013ae845609350b6e124507ee93d323ffc4cbc27b10767817511ffe27b242fc82fdc190c0628521481fd10d9086c942d902d7c0d020d0607eba3f7d0d840d8e12318ad7923305d482ea22db80b62248a13d387ea82ea23ffc1fde85b107f3a32192334249d19748fff13c9216e40b7407a607f7a17451cdc8dbe0378812454dde0f8f4243040881fce8f7b428b259f8200a17554ef6896f025c89e244dde3cde093485302049277d424309e0c3d2433390e9886dc4509259f428b01e692bb6901b452b15a68248a54d0288417510baa865c47ff89bdc1d9e265e137781f214e86049146efa1bc50de486dc06df01b801b6e0de7070f01ce40e980719038089d154ea68bef02fc8190017ac8628466321b210d928681068301a940d5004f64d4306224447092742eaa3ffc4b40a727028b024dd0f7c8536050fa14450a9484fe04cd1f8c87ff89cd07ebc249d1ffe0906024301fd1190c259f428b01ef920448dbe06f501c641d362727126f09274248a377d0de286dc06df0379c1c3c074c038c89c4c126ea71702ea2197119748fff02f0a96810d848516034081ef90d900a5603142152919be0a6e4c8b05d442fc82fdc485299c2080085d4429b014450a9484c40292018a50d9086c9436521a041a0c0684035c01b081b1e0daf06b3817850bf20bf71249299f415ac8ad7440da10811d8417514ddc919a1b7c0719074d9557924507c5865d2331caea414512fec175117de05f9031421b210d928681068301a940d500c874dc504c1082504f6124526de8200a9b30493c17550cb88c86032003319199e26975356a9b504d56124608028927536109b241f1c84840483010491074047408a41f8f8200a9961090a0dea4209236f810747e3e124e8cba46dba1b790db80dbe0717839ac1bd40e9b066729ac81f1c85ca0483859ac2e8c249d120c0a6e049ba25182a54175509248ddf437921b700dc00db7039c81c044d422f5a0b9405640b4d040143088135909aa84ba02608130036aa0412426607b88200a32e90f8a87ea4243012451bbe86dc070f038ec0e58074c06672172814dc05a64288a215c567436f80dbc6d6a19748719073703a6c0a94910f0ba3040042ea217e417ee2429056b2105456bc12494cb0124611dc047618fd107e196d10c847290fff076783f5d21902b5e0baa8ddf46f321b700dc40739074ba55582eaa36dd0dc286dc037101d201cee95560ba886865227234380bf258ae120c980e080289274242a6058200a249d1974a62142c3098fc082484820242824dd128e094602e8a15290cf02e6a2220174621be331a1bcca63343710306c1d2e32da124e8cba42492124511dc0474049ba255c0958054a42e8a336c2e2417551bbe8de6436e01b880e720e9705eb2307c65b4114857fc17511b4c86d4434081a100d900d870d6786288493a5b4d2bfc17551b6e86e1436e01b880e900e770b1c8cb68587903e83a509561183632da14be275e0802892743a623a6d1d3c86dc06df01b881bbe06de037b01249092284124483811d049bc23fc0a605982124e8de70a8590eb8643a5a08493a36dd0dbc86dc06df0377c1bd404924248a23ac120e24de08008866056ba15b115f4082f117d0400449323ffc119c08cf03b801e041e0c878503c40201c101c049612a603be94b8025b9428909751146c0eeb52d02321d206417514818a5a042fc817f00c5086c8436521a040d080d56034801b404a520a0e0775a14640ee8a3f04318865982d802d9816dc0eff43bf21db90a306b764b3a900d43a623a6d0db80dbe06ef896910922a5ac12d0296a046be19620a2805160775a40883ba4321c190c0eeb42430eff83b7214604b40a2494ab325280cb90c860320a48182ea295440c5086c843652365d0d020684068701ae00d8206c206d301a240d2006d0068d017854af8255a424401961145e0514043783bad4a86118210de088f08c304850825049248822251c898417510cb88bf712ad21900198c8ccf064303ffc1dfe85c9057fa227c08a80ee652b3a36f80de2049142430321c775c249d19748dea037d01c641cdc0e9b0667214e00b9410cc02a52787049bc1db90a308a1a0baa8e7603a502f59196c85f00cb506dc0e73062942ea21b210d0206c22cfb05684a4d05d54380039d80e94252e083f02f59192c32da113e0454129d0ee6850b229dc284c16990922872c436e0ddf829a8132820788dbe070301c240e3209db42a5226bd0a58101b230505d5517ca41f817d632de220c174614ee8a1a49028cbb492705d44314a1b210d9286ca4340834180d0806c2034c81a880da005e15289214480cb0865951f82321c0c6288fa49728a7a05178145812f6088f09bd05d442eb02f5c11740629436421b250d020d06035d036380aa005d54a8f81df90b6808ef1277a124919bc0ddf4379288e80db806e005ef21ce40e0204ba2a390cba42da023bc2044a4ce0925065c525c8920519bc0cbb1249a49e446be0658432ca19040c840632063303bfd1dd6927543bf21dd10b5c0cba445d010d80edc848604778408909228dbe06efa1bc10de48dea06f781c641c9c0e6e074d81b701b7606e0066721ca00e7206fc038e0395c0e880701477905d4432e2175847e08cbb06678175119748c460314a8ab80d94877e434201b400cb0865945fb8321c190c06310a8aa3bad1dfe877442d702b981174043603b72121820448dbe072703a6c199c85ca02c4952c91f485d482ea218a50d94868403680196117ee241b2a2b040044932920110fe044003b4248391af86598af108bf8ae806c291a323c38200217510cb8a464430a01858189c86c84364a1b290d020d06034201a000d440d670864015b115ae8abf040da20bc083426ea08009acd4417846182f0a554436149169225c55d9080085d442b482118103684141226218c85ef4432110cc0d074d6681a10b43435991acea429434081a101b4c06ca460d068052178d07855f05e18200217510cf806294a8aa49d50d9086c9436521a041a0c0684034001b080d4406d0121c01785154e565e080085d442b102fdc1036865844178106814f4137a0d020684036401b51211c1a100da889e61acc8d67434081a101b4c06ca0ace86288818a55c11b7c08eb036f01bc4443c8b920ba8867c11f7a1758246a16fb11f82812c369a86810349034f81a8e240b42fc849d832c41001124c85d4431421b250d948d06034201a640d440d670368019610cb28bf702fe018c415ac8415040da25ec084023f1480828a9908924eb613ae8a9a24268aea0ba8865c51a308f0d197623e602f0a89e03fc61b0a24f2040042ea219710c529209036421b250d9496fb0340834180d080d36069f0351c0d440d67036802b590cb0865944230337c17b6081b4413852d1478e92a40527929d84d709ba849323ffc094016fa0cb88cc64da6a1a044474065948b010718493a2dfc14ae05d14b8ca15290a6c232a126f103148a30491835104de830f239582ea219710bc28bfb432901900198c866a4573857e8200a175509248ddf437821bc50db80dbb06df036dc0e720dc6038901c6408248bd642a5245ec41f48d18663410010ad8a38f441785748361410010ba8856c456ba4154105e05e14230a17e81a3492a50c512362443306d350d0205d4432e21b0846e0056c46b3a1ad10d080685036501b440c508658432ca337c0bf288ea080085d4493c820bc0bc28461468ba34690d080d0e06b38365c15ae85fa0c511acd0c530518028a0f1a86cf21b410d02068406d301b29183c30e8314428794536326e0ba8865c51a3033190c8a234a02f0a36191a0c0d3706ab81320285415400c52927544331acd8aa88da68200a175519748c46020926db90854084f06170276d135e8a5a0667233b919b43118465c1746124e85d5462302e5c12b420ca04d7a02385bf058984efa13b90850116a19748c46118ba16310b941e1c0adf83339129c8589444d015e00b34863a063b8576c0baa8bd644c391788200a17550b308b2f45f508c38129c841c02bc0aba865d219b014ac31ee08028dd706ff0411823d418a10cb8861e2125229d2261048517350401436f01bc40922849242411069832d232d90be031fa20fc135a08028836023d22df844dc249d0e088705436e036ec1bce06f0038c024dd2e901246124e84a2025281249174e91060de31b5a0923040042ea219f00c5286c84364a1b290d020d06034201a001a7c06c2034c81a881ace06d01153219650cb08bdb1165a2a5c0a982b5a080085d442f0a2fdc190c1515477f81d942df604140909a18c44bdc17512832862945ed8458c364489e031442a7c456822ae4314a55d07f5417510cb88c56062b832bd0cf849da0cf86d8e080085d4425a025ac0b04067c0306141982002249909bc84dc443f89ae84d78383c0e82808e18fc196a1b7c07002bb70cba429c033a819d604ee45d324398707c1fc916cc3f6e0f208b660f230fba45b30fb782ea28a240cb286584633115f82ea21828181e178644841dba18ce32ba1bfc576e0800928a448d27ec111bc56661b761d421cd62e9e0c8206421f1d0a5b43ef061e198d05d4432e289b4198c8da6436a21a040d080d9e06c386b3c32c417510cb8861c066f8178544a219620b7819aa0cb88d4706d303319187c0a6613ad097e17ad065c43610369911541001124c8466046784fc832ca6dc027e4100509ac84d5441b900f8aa7865c88aa06c282ea21b0809781786124c865c429084f6831889fb82ea21a4523908d0e02fc81b4832c447e032e41001124c8466046709178775a14643ba427ac28442e58b2ec17510cb886c206d322168200236790da486810687034d80d2204c842110109848d43198db9428dc3ba48854663443986f3c175118be1acf0c4d05ae02d807e9865d21d300ea47de62e0a8b9625cb0dd64890a1b8016fe45260da0868403650279ca91446602f0c17510cb286584633019002f0c236c4fb41001124c85d4432e2259c12d4096b025b03abc1dbe0f3e03d4017640bb820cb424e087e10a340a37079b21e65419e9ba64339210643ed0b860cdd065c50cf01e6513cc21d350d2087450a480a5b0296087a4198ca0d01b4d0cba466f033391d348e9b43a7236ec1b7c06e0038401d081c0e09af10ec83cd9433e833e0baa8c4602650831909dc86010c430f2f429293bc82eaa19714348054a4717a1c650db80dbe070b038780e72070004f7086c4198ca13043408833c1e6c84ca10632143918fe08f6032c21b491a1c0691048d2216809a49fe209ab092646d32369d0dac86810683034381b3c0d57034a0196109348c7f40410926432e214d442c021981e6d068142b90a5604f321918340836780cb0864206632369d0dac8d0606870355c0d28833208028926432e2856827780f2f50b80331940f08da646d3a1b5910b406810683034381abc0d9e06ab81a500cb0849a463f815012d700a5e079b215293f8284ca0717a12f812fe843a124ca16002a5238bd0db80db7070f084c10d0206921067812691e6c8a67026507f7109e485510a6a0681079b236780c8419620cb88a761096a854942a88681425f20020fff0f2f82a5238bd0db80db703810383c1c3c21304340878843ffc0f364797a1328427886d0434201b2809b209af0277230dc313410050cb08c7f0320814451e8e88f60487047f90824885a04bf9fc1832e21b201b3c47ca08028926432e2331940f08da646d3a1b5910b406810683034381b3c06a406ab81a500cb0849a426c831fc2d700f36495e24a581e5e9d66026507f050a94897f0717a1b701b6e0702070783878082489af0db58511832e232ec199e1ba603cca29580a50092642eaa32e913cc20d1079b283584104868103490356c0934a0d902a0229780a64054a4797a38bd099406dc03810383c0e72074c06672837d097c04c004d782f590c4013ba3f82885a10308196518bc063041b112431abf0505423c87a2865d23869280686dc053715a79067a1a05041424990d240d560b5c049a84f320c3865d21c641d361f670a950e170388027b850f41971410aa0871058229d841668681104e033190dac851a051b834381e6c8799434a20a9832e23698413e331a4130065c4663282710d02209d4298a0998493229d80a4c1e21424d21a0408f80d1e06cf0527048bc82710d021e2141330d9e032c219080a343cda124c8da646d3a1b590d020d0606870353c1aae0694028d028dc1e6c87994b5c027d911b6126a374c0a370f33207941030cce429c854a835084dc82c21ffc8493a38bd1c6c86dc03710379c0e7054323ffa813a0cb88cc646d32369d0dac86810683034381a3c0d9e06ab81a500cb2a02b0cb1065c434921a510d020d0e0364036780dac12000c510926436821b49251486840687011b00d60069102a02246914bc04a902a52500c0a688e2f428121418b2dc8125160c1419432e219a493bc2499124ea0254292029d8404c8580101f21a040d242002406309264493a19710d900d9e03142196119be0cc6436b234380d281ff002a5238bd0db80de7049ba253c930c24992672091a424d25ae09b24160500d480780b08807613be89db460306218b5c07ffc79b41600a0cc506514ec052804932249d0cb885250527818a50f3286c8436521a040d08069206d3078840da0049a466323cd90cb0894f0320814d4126e958e1e8f0a5e029a8788479b4132850f47fd032e42c18ff047fe8797c1360ff941971283285280314a1b210d020d4706d31b528fc585d586d30cc68493a32e914bc0a6f029c014d4126e8f36437b21b881d3c0cce46679e228945862882f902ff85eb47e440f4084362c8515021e5f11710a81092742eaa32e90a5404be0fe0a29bc0a700535049ba379d1bd486f6436e036f80dc40dfe070d0385c1cec0e9e08bc027bc199c8bd6463b0a0682eaa152928060e2f438ca1b701b7c0e16039c81c0009a49178026b2132817ac89ef02f80a0684932367925148681046d96798340834181abc06ae029a054082eaa379d0de88dea436e036ec1b7c0dfe03840387c1c2e0e760269227b812fc09be050f22f590c0213ba0d02068a08c105b005b31f3f82eaa1c001cec544a2a20135a097c5d2e18ce047036e5065c434921a510d020d0e06cf01b580cb2865843181f788278813d01e5e8b060f841f5f833c8cce83208cc68f9287d68391e09e605831f66865d2377d0de286dc06df01be00e980719025721529172e0a5a199d1f62427a07d7d3e103cbe36b89c954ed59e17849327c2409348a4f0d8606298493a216813ce0581043d010f83e308db746dd21b791b7e86dc06dd836f80dc00e2f0393039ac1c3e0e8e06f503a6c0e180937480686c9037307cf61e8e9add0f450cba462307c98226095f54537815290b129f2c02e8a2e58172e0f4746672333c14ae09ee3bef0cba466d82df8199c87a2466f1b63827a15f58493a24d809381f1142a4040350e988e9b436e036f81bbe06de0f8aa100510ec043808251d5a45cf827983ab66d723e0e84f105830249909e80f2f4f84012692aa21a4a0a646d423e040f2f42791b5c874d8555088247aec3dd81efd02c202798f23416c40b680f4743d1275983abe091e4378a36f80e32054a452b01e65374c09e60deba1600eadc279c3db485b105b703d1d0f409d6602c10100510ec04380209236dd0db80e2f0eb18152914ac1e6608029ec5043b010e008248db746dd21b791b7e86dc06dd836f80dc00ddf0717839ac1c3e0e9b03860247d11d478da080285800f5407af4082497050f5e275987a3c10e4f53c7abc493c1005124e88f60eac07a21091c09e70f50a16003d4c1ea80209236dd0dbc86dc06df038bc220884a60a95087702c287a08200a75981e8e9705043b04128200a32e910ec041246dba36e90dbc86dc06dd836f81c5e0e6b037701c201c0c0e9b0f47214e021be797a124e8cba42a52129814b6052c3cd51e824f42027983b56756e0b0009e63ab71e6402c202798124e8cba4f2801e65374c1e5e02a522518094c0a5b0296012491bbe86f1436e036f81bb60702070781d301cdc09af0667278700ba28cee0c6c090f8717a1c650db80dbe06db81bc4ead4197114bc0535079b27885141c868106aba1b201b3c0d060314219611b4e47fe197488ea052b012491bbe86f1436e036f80e9807193c730cba4248a377d0de286dc06df038581c3c074c038c839b83c6c8a5602a5278990a70437e124e8cba43cca27b8374c1e2642a08129814b61e1c02e8a33391e8e8ceb0ef78287c79b4152914bc0535079b255440cb88d5606d30283d0c84331a124e8cba42530296c2b061746124e9dbe0eec81e65374c1de70248a377d0de086f1436e036ec1b7c0de7070b038780e8c0712038c839b8126e89ee04a7829bc2f36854a4efb83d1d172c05d145bf8136429741971166c1def079b2287d307e8c7f066f1217832e219102eb28d9e4340835581b4c16c3141f04014493a23d83ab01b23049ba379d1bd486dc06df0377c0dbc04924ded04128200a249d3b9688f60eac06c8c126e8de746f521b701b7c0ddf036f040702494249d09228ddf4378a1b701b7c0de7038c824dd129e0a6f02a526c94314c249d0a2c051403cca3cd90994103c429a8406c1b7c0dea070301c240e32093742a522418230484592a65092742d882db80b680b9f02e703d1d0f449d670ec9214580a280799479b213280a6a1d960d79a1b701bce1b03126f09274eac024182290552235b60628461b875983b181cdd0f330927465d275a0126e8de7437a237a91bd686f6436e036ec1b7c06e00371038bc0ddc070807530381c1d3c054a4eb7014a814ae1c9444d783339121e84ee450d86798200a15290a5409af04efa10a0277429bcd81c7588d6ec29780a6a1b0f1e6d1ba637af051603cca2958e4f411b011d40799428b1b7382c21d578200a74d0248c1210e354249d19749c95449b074fd169c16740ea3a377d0de286dc06df01d300e32110448069cf98200a1245092488eb023a01e89082485a8393f04014e91a40350e988e9b436e036f81bbe06de0e95a74b8092484740475010490f32851638e705b105b7016d0e9342479092288eb02d882db80f448f474dc107a08493a32e939ac0799428b06e983a249c730e87812451bbe86f1436e036f80e9807190e7c91048e7b873a83a0e85b40deba1e890e328c6706df06dc90de2414608028927465d259d00922841246efa1bc508e806dc06df05c650e980719025302e1889141005197485b10b828104908e804924b8ca377d210a8b86036e01728ad3c1005124e9cdd0b3a0104908e804924b8ca377d094c06dc0b878376c487c16d00f448c67032ca367d1a0c06a825bf08ea052b0727839621cc4447b073280a94871946df01bc43730124a14bc0535079b25bcd141c85b137170cba4e4a224791b7c0ddf4378237bc0e320e9b036e036ec0a948e16029c014d4199c89ef05c3055804a7432e938e6091e46efa1bc50db80dbe073301d300e320e6e02a5214e0199c8b8602e922e9d0b622e6a090a3d1e0a280f36429a815290e328dbe03788408916dc6daa391e71fe080286de03788104908ec247a080289274806a1d311d368e9e436e036f80dc40ddf036f01bd8126e894f0d9d22d38da64703038601c614e3901e652f36851602da044c11b7c06f10248a1214e33c71bd0b681c660f45113046df01bc420440491479b212140a281c631e8f05b107a3a6e18314c23d809086c8208029c3942d882db80b680f4743d125e6d38900412423b071311b7c0dde037882479389e1548121f09274537812b0d81c249d19748dea038c9c408493a32e91b6e86de436e036f81c5e0dea074d824dd14de1b0345cb8152914ae333a0802913046df01b780de204124249211d811dc5e6e080285d545a7044c11b7c06de037881c841cec0491424927070082488ee041d81e8916ae07a042b8a5cc8a8841005124e8482042b01214126e8f4746f3a16a00b5406dc03d121e811cd60ade42cb0ba78200a249d129e093746f3a1bd11bd486dc06dd836f81bae0ddf06ff038bc1c7e0e6b037701b7837c68b4e0248a1249174e9bec442b012141e8e85a802d501e890f40859615bd04014209223b80f448b5702d401e811e8e84862e2f04014dd181e650a2c1ba60ddf8104937ae04924236023b836e61e8a0cb885b102da03d1d0f448c670d6d819650c508d9e46cfa1a041a0c0d5606d301aa0198c89f743390337c0a480a0f02a5214d479b41005081c1baf42da01e8908f40c67048f2196511ec048406cf23cd90d02053006ab0a0e8248a40d811ec0485079b23d1d0a60175948a98a0e831886d5536e0196608029b99428a03cd9099404d2429a825fc35e6848408251b9642da06e203d141005092284924811023d808ec0f364209214c0090a0a0e47a3a355922a85d660b621add1e8f1adb453d1b0c8663218783144249d201a874c474da3a790db80dbe03710377c0dec05850dba024dd129e6cb636d46b7618ce065944fd2367d1a0c1aa20802842a042784f0842789db828b014500f328f364475055210908247a358618a6080289274463a1191115e04582acb0f2f45831b448200a231d08c8884f041b0412828b018c4149c27de198c8c3e21a308a60274255446a3c1b20314c1245092484820483810491e8e88ee02d407a2861f818a10d9086c94340834181a8e06a2094b229d826e41005201a874c474da1b701b7c0ddf036f06cb4092284924d9501208d93416c416dc05b4354d04014248a12490904407220d25e6e0a486c3211ec0907048303d1d1e6c975943220454c284c249d19748957029c812451bbe86f1436e036f80e980e6e066722dfc2e8c5d650c88166a1b3d0926436421b250d020d06034901a8809348446201d05d5465d218a535b685140d76a3cd9099409060d79a1b701c3c07460288a33a80c02326e1bbe0dfe07178247909a485000a9505140d6e0f3683b401e102a4487f0436526b350d08086605530359c2b6417510b24865542a9115f8d6d862982651ad7836526b0d0d0806412aeb1aba0aa4236f81c0c0709038c813b93576152a0bf21786304c1002080086c843652365d0d020684068701a001ace0d1a303b065c436421b290d02068406d301b4022bc331a0a5426be09040996022c812b909e08df64370070a86d321b510d02068406b30341cc7ec1b210d948681034201a001ace63f61a2e118208028cba433d033f8150c054405470152019f60b9e0c7e0279c34e00fda03ee03f6c1d8c0efa07cf01e800fdc0fb703d0833390e988e9a474da1b701b760dbe06ff01be40dbc0412441f81208095c889f022c810a01ecc8b06061f869e5181c1356124c9325486d018a109348d974443834381a3422fe0800840142ea232e90b041a5c454b02a5c0a980f3f07e383f38199c860c074d23a6d2e680dbb06df0643c3d8c18300800840142ea232e9347e896704b5025ac1e7c07a903d6033391d348e9b46dd836f80df206de020921208095c889f022c83cbd23b08c3f03642476c27541001197499ee44030201c10cc1a180d19a3d681f9e0ffe0d098cce8d0fa1d311d3486dc06dd837f80df21a2943d501f90d09c6475326c8516028a0576c33ec9a13444f81f11120c12ba19748cce461383fad33249936428a1985831501ff81fdc9936428a196d8200a1d311d348e9b436e036ec1b7c0dd706ef81be40dbc0412424102479095c847a444f8116409f019fc43f923db9154c4a660ba8865c4cfb218500cc416141ed7191d4c9b2145008c09947468ba44d0b0d41578b9a4100108028926465d2161433a48440022101d600ec0076903b601d95199c8e9a474da36ec1b7c06f9036f01049090404ae422c83ad90abc11d8461f931c8200210050ba8865c465d26708335c862a062b0315c1eb40fcf07ff01955199c99a31b3d0401465d21dc01dec078503c403bfd0efc8cce474d23a6d1b760dbe037c81b78082484820257211642af63b9a08008401465d26671184e07aa03f201ff82a448cce436423a6d0d020dbe034001b781036883f0825191d4c9b2145032da198c0cc70664833208f3b0b6e879887d705b743db432e932bc333a1f3416dd0f650cba4cc2833390e9886dc06ff0576ccbd4175519748c460617030bc178c05e503e52132809dc995f1c1f05d5465d23118199c874c4caf21b700bc80bce03e2237f81cf604ca2b2705d5465d2311818b6062e05e3817981f2e90b7048303dbd143e84ca070f21b70acac100108028e9a474da36ec1b7c06f9036f01049107e0482040da12b90d00889f022c81a040d1406c8045fa18a12bc6044621950cba47f303eec0fe20f4603e801ef12bcc87c64667224181d348e9b46dd836f80df2190b2a910401465d264281fcc0fbb03f883d180fa00cce4c1803a691d369759032c236ec1b7c07c6463f81be41c3e06de04830144508248428095d0401465d23fb81fd60fbe03e901e90199c96dd074d23a6d0f688dbb06df01be40dbc0412424101164257417512eae0658432ca32180c6405e1436121b150d020d0e06b301a182190586a080285d5465d21038103c081f041306359184e0c2e061781da40f0a07a907d703f1c1ffc0feb43f8a3f690c18058504f385d5c2eb216dd03e521ed9120c18d707bfa11d8123c8ddf436e0383c099413ba0a2c60a6197498044c61230380c180c0f03f7033392806074c474da1b701b7c0ddf06ff03a1c1c2e04d54bbb01328bf0c62fc315e09e63145040042ea232e9152e054c07e703edd199c940302c281d311d36972e036e036f8314a3dda19748eaf03d605e6d199c940303a623a6d0db80dbe06ef83a1c1c2e5dda080085d4432e2623518ac0c57076b83c3c1fb687f6432aa16141b3c86d1434081a140d0006b4040da43200ac22b5e1974981a06672500c0e988e9a474da1b701b760dbe06ef83a1c1c3e0e8e070b85dd813dc183f0c3aa54891fd487c94365245c0bacc1001124c98670c30221fc08800765476321d710b0a1759436821a101a2e22fe124c8498077fa3be91dd685850c181759849321971308a0f9e07bba1fa90fd287c5428b0319c2eb28d9e46cfa1b410d020d06034201a481b4c0daf0358012690a4c054042988331916f419aa0b0a183a03de23de90f7097572eb305d544830287d0a1c8604193705160c1481f401fbc98300bac819610f8c8c7f04830a1f86cf21b410d0206840361036980d94588208008c67032ca36790da086d1434081a100d0a0680068b81ad0103690c8087c8ad782eaa32e918b6062e03b601e200ffc0fee43f723f990b0a17570bac83e5d120c0a1f470f21b701bbe091e423b05d6c3e0c279c2ff2862a03b601e200f5807d907e701ff80fdc917f1edf040142eaa32e9199c940303a623a6d0db80dbe06ef837f81d0e0e17073b05dd82fa08c0e026b220e80982091e45eb2241817de05d44306018281fb607ec03d003edc1eee87ea43f4a1f150bc285160633819100d849154195d040042ea25f21152e054c07dba3dd90b0a5cba124c97b6424c83add1d6c8ec643b22145818ce0585032ca36790da086810342036980d9410702189179b0bd8a1e101e1e17871dcd065c4bd505e710cc40f7e47b5a5ddc3f8417510cb88c56062b83db91fb6865542c2836790da08681034201a001a2e41ee2ef65da20800892642ea212d0096c0edf03ce01e650f4485160633819651b3c8d9f4340834180d2406a8024d211c84fd424992ef6849803ba23be90efc85160633816140cb28d9e48c986d08bb803e781eee87e9428b1747823b02479120c09ef080625b78503c45bd0f7287d043e92145818ce05850bab8659879783d9d1dcc0f6643da216142eae175907af22418123c847603d72145818ce19660a2806440cb10d9e4368a1a040d0a0680036101ad02190581e18fc440616ae579a0e7086e21c6d1178026b25cd42714255c2a54249918ce065946cf2367d0da08681068301a100d2406a5035401ac0093485260239047ac2a04191059dc2f7c5eb42b5923b4359e0baa8ade45ff85718453049a85a7016d015ac8fba435a2145818ce06850368865983f4a16a03f54249d1b6e86de436e036f81bbe0e6b06f5012492cd62e9e092491462209040145b70124909228ba6441d8243d0b422b7a1974847402492377d0de286dc06df01d300e32155822090927465d21b7925ca8dbe02e5037a81d3611044aaa09378200210d0b3e419611b3c868103528355813d6283e080289274b3a0104908ec165642492377d0de086dc06dd8379c1c2c0e1b03a2024dd13de0a0742e002e180a04898618f5060c22d90926432e228fc0cf8150211fc0644245504004217010c840dc377d0de28de6436e036f80dc4073903a6039b81d2e58fa08008926434001a482bce206e111e26ee0a62331a1c7e8721439121b701b7c06e0039c81d301cdc0e962c7d047c02980a0e82c28fb783492349d0d020684069d0361c2c68134608c284462c210dfe438021c050db80dbe037001d301cdc1104474b1669861f8c4f834521a310d02068506d301ac42b3a15020800881b426421a091a0c34de127c1502080086c24362a1a041a1c068a034301185088a206e0d008d07434081a100d9006d42b5305d54370a59a10dc40c1f060d839dc5eb41610adbc30e82f0c10c040dc1a010d021a220d24126a0ba8865c462b83168507c249d1b6e86de436e036f81bbe0dea088221249128e24de22a4283e2b042e9a1b6e86de4972a1b701b7c0748074d8560888241a941aac09eb141d093742e5155484f7a1b7070b458d8200411f811f63e3a124e910445d3a36f81cd68736470b81b701b7609ef06f3837b82ac00937423c094e8361258c90d02046e2a2704460935040042ea212d012d657ae0baa85b605d3a2e992b048c1b060f8bd68adc84aa8340054ac40dc17510c1256f2124c86c246c3a1a040d080d1e0693961f836285e183612361d0d020684036401b50877c17510cb88614189f0aa60ad916022b53049a447d091a827a0f6682228114840dc10010ad88ad74b03a2a980ac2413a21b410de062724a78853c118108c290880228811108654249921b4049a4af1108882ea215b115ae855202b005e182ea230580c101786080086c24362a1a041a1c068a03430118108c2845122fd040042ea225a812d60f2f461f8115009d484604ae78d47844781185137495d31a2d04500935077e03b2045b07b3c30fc7afc1a291a3486810687036981b2e56a60ae42bde080285d544b7025bc26941269114e1182199c8b862b950d060d45068103450461845fa1a0434542539089456fe1d368dbe1ced0b9a0ba30cba46dba1b790db80dbe074f83a6c9dec170017360b17168d0c4604a7211302c4c305c2f0c1049130c14161a0c34be114e126a111e12b715dd0f1b03ca01e580b08088f0577235ad0d6c86810683036980d92159d0c530dbe1d37074c199d0f164475012492b4290c20de1040142eaa25b80972140a0cb88cf6217706810db30b8e095508f7103704ca13b70abf10370cee17350dfe073d8309826ac13f828741971198c863028310cba46f3a1bd90db806e20717839ac1d3c054a45d32295c0b94333a19748cb7465b2335c19d6333a0a9489fe0a1d055e08ec21b290d080d67054f8ad683680658836521a101ace055e15ad049248a3103e82600bd683710e7786d3213790d021a860802892746db8379c0824844a126f05024503a130063d410051b740e1b0209220dc106c140a18ec06180cdd0b8602a5229b8667418c82f0c2e18667435d90d0835ba251618a623b61a8617bc86c646c721a041a0c0da6036491aa8200a1755188c06de037881c000e1c073e0209225fc08ec04d648bc01349123c8c264286017c028242db80b681fa61bbe86dc1c3d0401480d8124509a48ddf44bf90c1884284918200217510cb88d4703610178521740616093409d682ea219710c28189a0c64164a09a286841a77117817ad0400448d2246d24de543a0da48d0e0d2311360c530681068f091b826b245e00c222f5a20a4367a24d4206e183c2f5a174c8b96126f0927465d214d814dc0937466721bd90dc43a7a080085d44a7da1010101e05d902ee144082ea2197129c014e80a6ca18500c2c0bae02ed01899293486c8436521a040d080690048d2246d11b451d608008926422001104100c0406098d848f0a20410010ba88a970202810200bb00bb7274f092648e582469123694c3446d0236c1274093b098d8526918761222431321a040d9286ca468301a100d32117504bd94b6820021971293294b109da0499c198c946e462f84eb1082c04180a3d01b08217404de43132414035141001124c85d4453b014a024a4121d09048126925d004a8023e023e8103684da020c84b6c252405e1431324a2c361413e832cc211c40dc518c9c6c1001124c85d44a40a4948093488f70254011f011f411e00a43a1a040d001475440da175808324b5e0cb88d9e0911019610cb286692579065c49da0499c198c946e462f851d50d020d5e0911015010a644a76124c869206a381b08093490ba0299120a832ca36791b3e86d04340834180d08069206d781ac024821502080085d4432e2203c08101451430a032fc0c4c86c8436521a040d080d9b034801b401234926f0cb1040042ea21785239606c246c3224690d020d060213011f811f6084706cf01a900d9c101224dd040042ea2503d152e143509c6a25a812d607a809fa24feca0f41001124c85d4432e210280880044103b4012540bc291cb08f001b091b0e891b434081a101a360d9e036a01965198c8b1e271f040042ea24e350968096b280b14040c53065c432ca36791b3e86810683036981b5e066a198d040042ea24e9d0968096a04b583abc0f5013f449fd84ba524861b261c348e1b436e036ec1bce074c038c0422c922424990cb88a76049d814a4123693d11a3d092649f3019651b3c86d24340834380d240d4703488126912348532025404e884932197127ac091b468f21a410d02068403490351c1b4c06b0024d214c809d292480a81065c49d604ef114ec13cd43408351c1b4c11a909d30926432e234780d90091a49df033191b4e86d64683034380d4806940274212a024d430f8313419b86674197127680cc64533030f80a8084e948ed8d5e8493236990dac86810687035780d284de60a64126a0cb886300334818c42700239e0800892642ea21971271c88160220011040ed0049502f0a472c23c006c246c3a246d0d020684068d836780da806594663218c00c62239e270a040042ea219711036868048dba1a040c28470e080085d4454d03f180b024dde124c8d1b434721a041a0c069206af812690a64150224ee8926432e24cd0269213634340834780d900d9e048d241c00cb08cc6436b234380d28049a423e023e895e424990cb88692069b0351c1b4c049a4663214c8187c10704365236590d0806850348034ec0da006b1048d219610a8084a808f4a275909b41346124c865c499ca1a041b4c0cc64533041c10d948d96434201a140d2006b1048da24ec2a0434780d98091b42370236c31ac19710cd006294364a34180d6c2baa124c86ca46cba1a101a1c0690068d0246d12741186080090de1037040042ea2153015340c3f022a018a120c815fa0ba885d605d702ebc0bb005d90943846a0236e091a448da4bed124c847e047d84ba1127612ff032ca36791b3e86d04340834180d080da606d781ac08e14317c255e1267095e06588200224991036844002208125425dc8c6603190479111ce8da643408d1b832ca1b410d0806ca25d309ee143f0c3f0c4d04004203023dc94ec36dd0dbc86dc06df039ac1d3641fe0a4a27de18cc04bc25531214198d12b4462f84abc258e1962124c85d4495a2317c17b611a808ff24abc12368658446d04a750a6404a8023e023e825788c3e031321b210d9486810342034d81a8e0d3b026891e9832e23319191c8da7468306ce8230a1ad91a0c345a080086594954a1b4908304a261b3c86d0434081a101b4c06ca23cf065945ef2367d1a0c363a1a1c365e124c865c4497014c808ac11e9198d11791b2f092648eb849a85839275868306b682c104761226a15b2187e13a61a360d9e08f30659832e230f8217490ed198d0d470361042e84eb41a0436441b491a1c06911237040044932205c08cc08ce024c01e101e1e48ae2390246e0800841904178246d22ae11860ba88bda032ca4580314c15b12266359e12fe20fa1b748dbb0ddd09ff0a2108fb24db0c8e0cb1047e191d06c243408d1e846f8237831ac1090274c2998187c062646cb21a140d621502149e126a0d0234fa126e854a48838de7865d2379d0dec86dc037103a7c1d3c100d066721704337419710d2486944340834380d900d9e036b018990cb28c3e03348cc6823e049a86df06de8806854a868301a8826e424990a640a76024d21278335430ec22c205d4432c217f009d492341a8f06804340922282ea2197118ac0f0f032ca46e91b3c86810d0111cb091906584369234380d22246a198c864019cf081b447b849a82ea21b201b3c062642fc865882ea219712426062642fc818700cb08cc646cf21a046d3419710d9086ca434081a101b4c06d006632190032c412a04eb419710d008d07434081a100d900d9e036a018990cb08cdf198d065c48f821a041b4c0cc6448d21a410d228684068701b280da40626466f8658868f091a834a233191a1c1b5a1a0c369e14be04f609f91011432104c988d5865c831903198473c197118be11e0198d064119cf0a66061f0189913ac86c843408d47834201b28187e47260ba8865c43492349d0d2886810342034380d900d9e06c381b588ce446a1187647220b0418a20d20868403650626834921a040d90189a124c865c449d812780a808a6606632317c3354100110be0867103705d4432e21a011a0e8686434081a101a1c06c806cf01b500d8a467218be0626461f0cc682ea219711a3c86904348a1a040d080d0e0361036980d9406d202f0a18990cb28c3e062f8cc683420d8782a021a410d081ac20d02068406d301b28867c175517ce460e0800885b0218881b82c2810d80c52891a48ae86ca82f0a18c832cc2fa83374134913b689be135f060c22df044410370b7a0318066a84c3013082974343868d4175509ac860009a504004683834ec2186206e0d6086840da1058522d906c20bc3104b09a5109a08528429d0d148d1a4340834381b4c0d97219f05e1434086c28313244c4368432182f0c18c032cc1a10348410d80b0a11821a0c357e1e3486440f25069043420d1788a80d9f83408d9e86cf21a046ab41b251a0c1aea0c3219ba1a7613421bac91214370017041cde2e9e1b7c0dea126f0dbe0de305d545ff017f833cc32e91bce86f6436e01b881c5e0e6b074f01529174e8ba642e0910f856ba1b290d08359e0d0806ca0c5306840d950927465d237a80e320e6e074d84411126e8ba644ad82e5c0a948cdb199d07190a9511110a950927465d21ba51bac86dc03700379c0e980e6f049ba3339172e2e9a15ae84d046b52343834f414e0667419e02a5419e06674249d19748b9704ad833390a94874c436e0e2f86df0e6e85cb8cce873703a6c201a2e9e0baa8e7603a502f590cb48bfe196f0400440da109423042499127c093f0cd50a5f0513850882002249910fe0440117d10930cb9088e09350d87434206d48493a32e91bce06f803a610ce836e0e6b8200a39ad20c486dc021c021d88604333c667417510cb88680486b10a582ea219710d24909a4340818508134175517be0be6196f0a6609d30da7083810bf849ba3339120e0539095d040048028926820022178829c297c0a28283a1dae42fe098a13421b76386e0db80db7082505d4432e231390c28424a19ee331a0ba8865c430a1091832e218a80ed8078803d601f640ffc109a08528429d0d148d1a4340834381b4c0d9721270400484f1075832e21a011a0e8681034201b200da8424e124c886608438422024d419710d2486944340834380d9006d60838041c4663430ec2f0c24991f5c126a124c8fff03ea049a8493a257c096224de114c1182110e1186187e18a21bbe86f1436e036f80e980e6e08068ba682eaa18400c1c2f5a0800907542002249910fe0440117f106e10370926432e21260663433dc314c33d8187c18a208a2085e08c1049142492121411dc104a187e0454062722bf90d9086810d7105d54735a39b90db80dbe06db81ce40de2070005eb212490c1c104b09ab08660553856c8433081b834086bc8236091e868306c982f0a206d0d8a8d0e0d0d040142eaa266c0c000412441d04d6860f04d5836e036f81b6e06f1020921214248c3a6c201a40c6080286f10380040d90924883a09a50401436f01bc408248484092306ea06f5039b808c888c74493a2e99174e895a02528937836e0db783640c4e82f904d28527028982a0410050dbc06f10248a1249090804760825092746ff21c050db806e006f381bc8126e890609230a66061f09d7829404de8266041284f309b788008cba8200a1b781c2e070e0209227bc08ec140a1036849a4683a1a10693c33ec19fc333a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20077 24172 == neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20077 24172 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 77, 79, 90, 108, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b38 b39 b45 b54 b56 b60 b84 b96 b103

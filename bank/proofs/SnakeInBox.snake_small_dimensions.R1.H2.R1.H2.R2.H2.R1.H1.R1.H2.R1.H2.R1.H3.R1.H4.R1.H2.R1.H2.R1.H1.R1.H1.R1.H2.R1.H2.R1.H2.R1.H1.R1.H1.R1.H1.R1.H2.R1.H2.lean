import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 81922811273347) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (leaf 113811198697607))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414894044227608610))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (leaf 56627600613383))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 1384489)) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 106114751766697))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 33538661720085) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 65424767508503)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (.fork (leaf 56630151028807) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 127008023044231) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57730333745221) (leaf 57730333745161))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 119311039013061)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 59929625468997) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849541) (leaf 112713566560397))) (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 43435743043599)) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442033838) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 66528306044981) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (leaf 66528440164409))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 139105067245805) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4276537) (leaf 4227389))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4227417) (leaf 4260185))) (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4424089) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4424101) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4489643)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4424129) (.fork (leaf 4424133) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (leaf 4489681))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4407791) (leaf 4424181))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (leaf 1335435))) (.fork (.fork (leaf 11274616843) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1925139)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (leaf 1990819))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 116559775957036)) (.fork (leaf 11543470124) (leaf 16308863020))) (.fork (.fork (leaf 12550783022) (leaf 116559910174766)) (.fork (leaf 14698266670) (.fork (leaf 16308879406) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (leaf 1531995))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 1925187))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab06558374c106617730fcd82d6c7f921f1d059482a4c1b92202986f282d4a7f930c4906f68d7226f930c490fa68333417ea0ded0695820cc11e635c986e48972616523b909ce4c374c2fa608ab0495886427d933949054e4bb261d7a0d5c9b64c31241046224906a68296c3e3a0a3305948d32619e60dc89264c20041a260ad3071587cac2f360b8105fa828842e9a2b4984f682a4a66930801062487d4419a229b09aa4cb1241a2525499910825ea72931f4d0fe183af41dba0d5c9f24c2acc17660ed3051985e6c2e3622489924c2acc1261224986898f12610462c49872182a4a68930a490474822a41091284986248327412520d889fc4c344c5f13179b05494de2645120b3093c4c3b4c3e553b898600829243df60dfb0fad8376c2eb6173b069d8a08410813189856982f4c18660ed30be9828cc1c36085b05758c94245131fc104984f22610020ad30bcd82e0464a21fc11af84c22653e2089c9044c2a741a2608251c1883b4c1816174b070d828e418720c230411820f42f7a0ab906ae82a5411d6095310784d8262f6217849304c2a74144a0ead1904c7f8c2fba0d829e04c26d410812c098535835ac1da608330bb585e6c163630f09ff8c37b413da37f186e482a4c19e60a33052d4cfc65ac2080091f8cb00411d53df1852082e025be3094305494d7c6126225f18b8d828cc176529f186248344c16e6179b1a98837226de308010bd08398417012af18ffd8336c13f522f198108210279e30801053082e84170124f18fb4823a4105128f184a982a5261e323411928483c62fa63f71842d82a4a5ee30e5305494ddc61802175b048385c1c10820e2d0bf8826d416593571873d8336c17753971853583b4c2ed63e911b584f9c62fa609729738c200414d60d6b0769820cc15a60db319984f1c613ea231104034d1c614d60d6b1c38c3b4c1066176b0bcd82c6c64a12fb1855982ecc1da60a330bb585e6c2e3636d09ed8c30042e720b3905cc83364108129b186e483244170121b1860087f841bc208409b58c2a7412d60d6b0be9820cc1c160b1b1f984b2c6153a09b305d985f4c14660e0b0b8d8fcc618720a3906118208c2f7a083d06ae4ccc61a620b3105a88b4c615220b809a98c2fb41525253185d98f0c2726317bd041c4a4c610020c490bb5823ac15d60ed30be9828cc15661f7306198f0c61a620b3105488264449213831840082a7415a6176b0bcd8c9441a3617d30705828e418720c19050c82e041cb20d5c92e8c29ac1ad60ed3041985dac2f360b1b1b68cfa4464a126d184b28372275a30ab504e64ab4618520dc89968c20d4108122d1853c82e5410f12cd184cc85ce269a30c23041183a0c6ea128d1876982acc166120d1876985dac2f3632509ba8c2a741a260a4304a18cd461aba23518549823ac2fa6085a9aa8c312412d20d6906e44a54616e61f73067983b4c2fa60a33070d823ac14b63251854e8344c184608230741891461aba3851842182a4a50a30d5d062185fb240a30ed30605828e25f233711068d4de461da6174a93c8c98842e953b9184d68327257230c4905b98242c1b9208b904c883ae412621f0b06e983aca43230bf50fa64fa46153a0afd1f704da461ba6172a9348c29ac1cd60ed306e9838ac2e5617f504464d2463f820b809248c372416a20b809448cae842ed5309185358ce841ad53f1184b585f8c6e2317d304cd49c4610660d6a9d88c5f4c12d52b1186b58227266230df51188c7d6c3df53d118569830cc1da60a33070d82bac404131118fc48268412761f5b041d4d84616262b2104898384c15460d6305c94f046136a09a09608c2bac68230a330619490462ea60cc29c08c3b6c198e2b209808c3a7417b62be10bed85e1c19b927e18738825c454012be1858985d6c15b62ea10fad83b6c1ac60947066382e4c154609129f70c27f41ab92ee19fb087f0a6dc32361049d82cec3eb617db0fa385d1c56421f6307094938614921f890424827c414e208289fb0c3b4c1c352f618fc58212c1da60dd3070d87dac404123618ff882eb43f112d6184308358417012561933087f6418160e0b076985f4c2ed60d1b10104998610023861101085dac15d60ed305198302c186627a09c30c20041c360d1b076985f4c15a60e0b13d0c2e0412820c3895d0c3b4c14d533a18769820cc2ed60b1b10104d6862f320b991cd0c337453430ed904204c68619960c23041982c6a5d43175b056d87d6c1db60947066388a8656420e129e50cac8412252ca1854e8222c2ed60d5d065e8c286137a1f789050c318416c20b809790cac841ca93721858d82a5410660cca9590c2c4c19a608d305c94f48678020d869690c30041d3a099906cc8a48610823121866e8848617b617db0bc34b8863eb60e869b10c35744c430ed30bb54e8861b760b389510c5d6c64431f5b06dd4888613720c230f858d0861ba6091a9210c3a1c3eb6093a9410c7e2460431ef10414480866e820a9c9fe0c310c1ab92fc1876c833726f830e9d06818280c19b92bc1840082a743eea1775136082ef4170209d506ae4a706153a0d5d06de85f8c1bc61fc5065149b06153a0ad3061983b4c14661fcb070d82bac2eea0823061182ef43fba0d5c9fa0c386c10452f4185de835726e83082306118310c15060d5c99a0c7d6416712341854e823f42dfa0d5c9aa0c31241a260c6d053687c7262830c49054e8344c10460c231c2087f741aba0843062185f54121a1f1d053685fb270830c49054e8344c16ea0bbd0f9a83574129a0a830f8e831b419d92381854e87fe410460c231540826743fba083d1180828e410720ec50f9a8350c16b12a81854e835742f7a0839061c82f141531248186248344c11260c9306e44820618920e3f068f837226e030e9d07018200c19b92b018be68260c184523018fe685ff416e92d0184818300c19b9250186ed87eea72030e9d0bad82f6c3eb617db06dd85e1c2e720903066e4a80610820829056d8f0061db608ba9600c5f4c3ee5340184008312415a60b7305c087d7c1b91) (ReplayFast.packedGroup 6 0xb5b101482a4a526b0a9d1ef287f0c161a0c4306ee835724c6b0ab3049883644635132358fad8376c3e8e0b4711504d0d610020c49070d8246c1636171b07698374c10660a330b99835ac17660d3104988290414a20b291ceac7c7453ab09ed1fc44c7561c360ed312644fb5610023355054e4db56113a09ed17f24eb56153a224906118208c2f361f9b07218310c1da60dd306ae83a6c153617dd06f187f8c1b8a0a6295aac7c841071335586a1823e43e9a0c7d0f9085cd24aab0d13071587cac2f360bf505498390c1199365586d5829ac68a93a55848d82c6c64ab0dd3041982eac1ad63455867687c7248ab172104344e1563ef608fb0fad8336c15f608c717904de567d92082293cac7d6c3ef53b9586f682272572b094304f2833e2472b0c010b9d822ec3eb60edb06dd82b6c5709319584b4835a416d234010769824cc3f960ae106ba4ca566aa2089c914ac2a0c46293c9585a182a4c1836249586e987e6a712b0e1b058d83b4c10660b7306b58d54419392715870d8ec561da629f0958ac23b453e133159e3c85cea462b1efd06114f456153a09ed05a987ef419993915864a8d5445c2a0822908ac30242e893e158769829ca5c2b3f6105b94d8565742089c930acb4e4742b089d064e837b477b1221591a88344a782b0a9d064a8d5443f8608230fb983b742fa608eb06ae4bf961a262539070d49f961d3a2d21066e85ce464420e869ef2c29ac1c361f1d052687f0a73cb0d1314f2cb1243f8531e586898242c1116179b0f9c82a4c12861f789572c344c2fea0a0d0715834ac1da60833070d8316c5be21fc29072c5fd41da60e2a97b2c5ce4167208d916904ed9614aa0e1295b2c2b6c17b60edb0bed8e1925acb088d1b48839aa4acb0c010f8b87e5c1a2e09970bcb82f1c10220be11d32c210454cb175b056d82f6c3eb60edb0bed8251c70cb0cc70bc38de9260cb2341075685dac57420c9c9bd2c3a7416262ea1159082d8c12c6091316d2c33746b4b0aa305c94969610020c01062482924153a0e9d05898b4e4193a2a59045685e6c3f36085b062d8296c1da60dd30be9820cc14660ab3053982bcc17e60d8b076582cac1c361f1b04598322c10960bd3047582c2c19e61fc311a08fa441b920c83076e8260c1aba1f39045e826f4157a33391a2c85f0414021fc106e88388411322a050bf4831943e2208830ff38300414923f391adc88c14630a1781055883ac41b621fc905ab82edc3f6e17571ea287d6c12760dbb0bc482ce42e720c570bac83a6415ae08d70f918f164138a36089ea2c3a7416261707074387d1c2e5a0cdd15908258c1b320b930b9c82a8c3f7609131122c376c168d3c45860083a7416260a23071183abc1426094705a387d6c1bb6175b0fdd8ae1659a2084099c2c7d6c1db60dbb056d8361c2e723985842087e6419b93185860083a741d860a1d0f8b87e5c102e17170bcb8b4842e72390106dd85eec10f608410fad83b6c2fb60e87070382fec19ba0a2d061a837d2460b0c0106248dce413ce0bd50b86828a4191209c50f8b87e5c2e2e09970bcb8c7e2540b0c01062483a7416262c790f81830bc7e7235b91b7c8dce417aa170d051483224138a09e70f8b87e5c2fce0d170b8b8265c2f2e0bc718fcc385c102208410fb18ba826df3357904f382c4c1d861f97040b85f9c1a2e09970bcb82f1c5a42173906dd87eec3eb60ddb052387d1c168e0cc3159085d4c1c252d798743833726af30c01074e82c4c1d861f55046a833541cbe1ef50f7d87d6c2e0e0a471208834b278f31f5b04a34b1e672721fe706008fce45d720bd50b86822443e2e0c17040b8279c2fce171705e3820447c3208409adcc3314114a0ca5059287bbc181e17b106444bae63f2e081704f385f9c2e2e179705e3832945a421739112c82eec11220cdb073d88b427e730a05070287cba6e732b390f8b49ce6114a092505bb4ace618220de6999cc20043ea23fd89e9ccdf6417012d3986898d4e614d6253987698be227273080111cc8365c3ea20cd111ec827b41c9a3bd9152c85e6c10b60a5b076985f4c14660ab3059582f4c19e63fd985c08cd246fb3170d06a082cc277b30c490689823b46fe123d9862482a743e3a08ed06e482dcc2ee61f7307698374c2fa60deb070d822ac11d61fc311a083b74141a1ffd075e82d3271b30a9d1bac83af45ab20b4d14d485dca6eb30a9d06ae87ff43ed60ae306e98256c16a52d59854e83af4157a379905a9832ac10660b5a9f2cc2a743e56176b176482d3274b31f5904204a9661a26325995a487c7244b30bd50b864f166162a0e1506a24d16610020b810be885e443ef2170d070a833043e5137998624823b4141a0dc90bd482d3247330c4906898390c1a9a1f1d047682a4c14b60a3306798372419a20d96934cc2a7419fa1efd06ae85dac3ed608eb07698374c2fa60a6b070d822ac10b62719072188fa24e330d130fe182a4c13da1f1d05068227410ea0b4c928cc20043ea2334905c08258416613e198bad8236c3eb60cdb053d835ec18f20e950f7c4f06610020b310f9485c241c820ee0940cc344c569208cc900cc2a741c561f2b0bb582fd41aba0ebd0fa64cfa61da63f8891f4c2a741a261efd19a84d7a63e3a0a4d05864e7a6157a0b5294f4c344c16e61ef306e587cac2f360a931d74c200418920a9d04f6822743e3a0ccd043a823b41d7a0dc906f2821a42e4217349bb4c38ac3e56176b05fa8fb2266d30a6b06b583b4c10660e2b0f9585dac16360bf51f648f9a61c863f889734c2004153a0cfd0f7e835742ed60aeb0769828cc15660c330498834c4148220698fd082e027f5308010689824cc15660d3107708288463521f1d070682a4c2e9a1f9b14d4c374c115531a9862489aa41a253ea986248344c7fe23aa89354c37b46fe13aa98f8e834341c1a1fc3046689e241c3534a98bcd8216c1da617d3055982f4c79e20d309794c31241bda25c906248dfc41a253329854e87f0c1dba0d5d075e82af47c523cf104e98e72417a53e2986248344c6f92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x355105b985dcc3ee608f3067983b4c1ba617d30419828cc1c3608b30425822ac11d60d2b052d88d0417ea1f17040082a741a2e099706f387e5c3f5a35491e0a8de54137a0abd0be8838841a8a36e1070b4918e46823e910b974a18e14920b131d918988c12da0d6d05b685db4127e09971e118de741c5e09ff06d683004514636bd05c187f541b3217391c8082eec10f60cdb0bed87fec17f61f8d0f7a83944781128a3846c82d8c1d6a0b3906968dc8e1b761f5b0b834ec8e14920b130bd287e9418ca0d171e1185f3c424636bd046c8e0f242470b8306cc85ce46ae21fb89311c8f0c44460a969511c2d8c19b93223875a8337244470c2f1e11cfa4449ba176b047582bac1da617d3051982acc3ee60c33186e49f0e17262b2107318384a6787085b1aa448f0e41fa2a831ce18d7744b870e43110a4e70e153a234113fe87cfc72860d5d045e8daf41b32173906dd87d6c2eb6083b1b4e8200418020c49052482b4c16e62019066887d441b920b81061483104105208410fac820247821394384008300418920a49054e82b741dba36bd0fe1823641c360b1b0b8d82ce41da608330519836ec15a60b7306b582ecc3eb634351b6a85d6c19a21f5119a4822b41b920b810598830a418823cf1041482104181e0db50fb48cab255070c49052482a741d3a0d13047189ff476ba0ed305b9838ac3e56179b05fa82a4c13da3e59046682b741dba0cd11b5e87f0c1b9208d9058d830a4167208330414836ec3f760d6b060a87d6c1bb636d504bd87d1c168e08ad04fc8ac8412fa0e1297fec7d4466923c1893fec344c3f060e43062188d4418920a49054e8344c1aba0add1b5e8236416720dbb0fad82a4c12f6179b052d827e41da60a33060a88b7419e6082906688ab4241fb0a49054e82c4c143a1f17195e87e0c1c860c43110a88d041aba1f97056e8daf411b20b39155a836ec17760e930bb28334c2f061f5b066d825ec2ff60c87051d82aec1cf61ffb04e3827e43fea0995060a820a4183a0aed04a8832a42f1a1f93073c87e341d460999067a8ddc416e136bd874e833744fca347507434caf610020a9d06898d4f41c360ed306e5838ac3e56179b05fa8f4f4133a0a9304f68acf6119a0b4d119ec34842e693d3d86898ad247cb1353d854e87f0c1dba324d0769838ac17ea29d51f2c4d8f6153a1efd067e8ee741ab9323d9b4682ce456420dbb0fad87d1a487b251917344e0f6167225490b7c4c0f673ba3cdd04d78350c56ba35dd11a08f7741a2d33dd8f7e833f41ab93ddd85688b9a475b935dd854e897342ed539dd85d78350c56ba219d04cb82b445cd2208d1d6ec8b741da634351bb448b761c36248c9e6ece034147e255d146e493767d222c111b784a37641ba0dae986ecf9d41a6120dd86a18ed741da6176b1f48830ba76bb39cd054e4ad76153a0d151aa882dcc2ee6225d047949576153a0dd91866881742ed20d151aa88305c16e6177304798350c44bb0ed306e9820cc1c360c8b05858f0543e7230a0902ecaa74733a1faf1bcec8d042dfa3b9d8bb5823ac1da617d30bf58386c10b63549167a4e6761a860ad10fcb88676468216fd0bb58da761da617eb070d8b3d2553b080106008312414920a9d047189db414d60d6b0769820cc15a60b73048585dac2f360db3058d87ce457da0d43056882f441ba21fc306e482e041dba0c2906208357459420829045e87d9411ca0e170fb1830241b5a2ea11696821041b320cd90b9c823144f2a0dba95f6c200418920a49054e8344c182e1f5106688cd2416620b8106e48f3c418820c2904bb820a43f5a1f691dc48a3b4117a0d5d076e8a79251db0c011696836643faa39011e0487bd24edb0801060083124149233cd0fa88334415a20dad115683b4c15a60b730bb585e6c17020dc919a48310418523549041489eb45a5a0d990fea85ce47202087b042085f6c136a3d2c93d6c3004153a08bd06ae83b743f86171b051982d8c1766368d175082cc414aa08411e7883b641b6a09771956c7bc4622122ad8600837ac2fd60e1b15e687f0c18861ffd056e8b4b416c6368d17508ac843e8e1f5b06dd8f2327a5b0bfb0f7a4b4b618020e9d066e89f941d0e0d870fad83b6c1b760a7b0f7d8391c128e0c7b066385ce416720cb9159083a641d4209130f7a827d4131a0d8d06d185d9418f12bcd90e682a72679b0a9d060b8350c1ba23ecd12e6c3b4c739b17eb070d87f0c439b0edd06c14fb361b960e2b0f9585e6c17ea22cd14ea82272459b0d13192c82a741c3a3e5905a6826742e6930cd904688d04629a0e1b076982dcc1216088b06e5838ac3e5635510f9c82fd4686a3ed5060b4c536153a338d060b8350c3f863769076e8a9361da6324d8bf58360a449b0e9d058983274115a2b8d066e836642e720dbb0fdd87d6c1bb61f4705a38d3d2571b398d05894ce361a261769124683b4c2f362c491bb44e6361d0e0d870fad83b6c128e0cc71a7a4da3618020e13175082d1c1bb61fbb1e46c5ce41672099914d04923616660ab30555829ac7b69208d8400831241a26176b0fb5823ac1da60dd30be982ccc15660a6b064582f2c11561f730685824ac10b635510f9c82fd47daa0c170698824c414820a5105948c962701b0a9d0f7e833f41aba176b0fb5823ac15d60ed306e985f4c14660ab30bf58386c11561f7304958216c1866355105fa8cbd45cd2281906a18305a65eb2519060b8350c59eb0d830fe14d3d6564224f585c98258c1c2528f5874e85cec117623950fad83b6c1b760d870b9c82ce41b322fc09ebac5da419a22e75070d83b4c15a60b731b788f9d666920b30973ac89242f36085b076985f4c14d60bd31b648dbc4166134758fad87d647441387585b18384a50eb0d4304118386c1da6090b04458372c1c561f2b0f9c82fd47da93db58400831241a260d3104988290466520a51072182ca415261f1d1a548bca2556b0b13059c836ec3eb6097b0fa3827e4142a0b92945ac2a741a261fc311ec83b74141a0d5d1f6482af411560cab06e9820cc3f36) (ReplayFast.packedGroup 6 0x8010624837241bda3a5b0721837945cb60b531add82e02690f0a9d06ae83124153a0c4304118386c1da60b730f95827ac1cb6260712b0821f418fa3e0706e4837b4199a0ba905a98e96a7c0f08ed0f8e827b474b52607872c82cd414fa17a31d2d4881e74b60801062482a741c8609ed162d8208c3e3a0e1b048d8346c163608ed07698374c2fa6083305b987bcc3fe6090b05458372c3e560c9b072d838cc2fe61f0b05c58252c2e560eeb044d825cc14960c2b04d58332c1b920de505a98b96c17022d7b0541828341aba1fbd05a64b5ee18920a9d1add8c6ec155a247b04ce87e8c7a2a1fbd0f918341417a20ea905a6822e41c1a0c0d12ed491ee153a0d5d063185cd41baa09c50fb883334152a0bd11ead825642e320a450f82824f26b770a9d0bd1835741baa255a98ddc2004517609410ba082b043e1a09ad054e82dd4126a0c4d06ae8318c10d20c451a6d4a2ee10020a9d191d82a545c76099d0fd18f4543f7a1f23068282f44169a09ad045c8303416ea2aeb0720836141ac92e3b854e835741baa09ad1a6d8318a64770a9d058a8c0ec1aba0dd5049e8228c158a0c62981dc2004153a099d0fd187ef43e460d05071282d34135a0b8506068390416e925db840089b6c128208c1064482c542f8a0bb90f8c49b6e55d622db0f84822241d8122db854a835943f620d849a6dc3124152a3d5b0b8c824f4190a1f0515ad82f441d52095905224ad6e199a3ea9063a83b027ab708a306b282c641279255b87718338c152a093d0b8c82c641ac92e5b84008274448aa0ccc9d2dc344c58b60a9310108fd842f352c5b868985dac11d60ed30be98386c10b63c489fcdc200414721fd9061085d8417012b9b99f8828e44112091906b24b66e1a261f7d134c89a6c7d2208eb0be98216c5b252e9b86898260c53c9269b9d358350c1c860c4304e18a94c742a08ad184d87e5c149e331a984dc344c46a223409f8dc300414920ab1075885e2418ad2b1b91a0826b266370a9d06898238c76d60add06ee8fe241da60b2b05558d7a477b20e1d054987e6c1ba609f304058212c15360c2f065285d7c13ce201a980dc23641671201b9ab5825fc182e1797068b8265c140a09ad04318e7ac43d60e1712f5c5d64167139eb840083394138a3f6a90f5c3a741b762e730fad82d8c5af13aeb86be8337255d71f9106dc4cbae1d3a173b045d832ec3eb60edb0bed8251c1b0e0ac71ac94fdae3ee20d4504348248412b13b6b854e835743ffa176b0769837aa5ad7081d04144d5ae1b2e17170ff38dce45cd61f970652895925cd7306507568ee5477b13a6b854e88eac4aa60ed306f58386c3f860983076e8ac4c48260d5d075e8804c1dda09ed06f6838747256263491d5ca12c3e3a0c9d0776827b41bda08ad1d258ac4c468226ab06174daae11f608c49355ca4ac2efe0ca512558279c2e2e17e704bf89592495720ab05a787d3c1d9e2a2a9055c3a741626097f1895823741c460923047382edc788a173f17d9884ac7325392b86a88d54a52570e05040b4c4ae1cfe2a2a9095c3004154209b5065082ce46e460b2c9515c30041d3a0b1318e5837a42fd2090f04c78c7cc2e72096306dd82eec3f761f5b066d8376c3e8e0e7b05a382e4c56421765048985e4c3f7131cb868b8205c2e2e0c6713654db2e128e09129365c2cdc51ea2fd306a88b32a45970aa304b182e4a599724cb115987f0a49970c49052482a741a260edd06ae82a4c117a09bd0fcd8316c14b60dd30419828cc19160b0b067987ce41b9208f90614820a4630a0a31060b4e92e13061fc3070d83b4c73a93c4b87438ae343eb60cd304a38384a50970a9d06898b2cc5626234113458985415260e1d0bcd87e6c14b632b307698374c14660e1b0455833cc3f860edd17648de624d170801062482a7410a609ed044e88f64115a0aa906f28cacc17a20ea904e88facc1da60ad305b987bcc3fe60a8b0fc58372c3e560c9b0bcd8396c1702361305a9831043f860ba3055e8346c16360d5d04ac85f4c10660add04b98332c102e37f306174ffce158e17db065d4dfce7e7239f306d08dce418c609c5052282a541912170504824e7ce63e6171716794c7ce18020e9d06f482fa4131e0b4f0fa783b3c1b9e093906528b9ca59e70c01052483a74143a0bc7133983ac41b6217c90fe482adc176e1fb70bab832945ce60b39046c83374130e0cdb0f8382a1c183a172c9739c36ec646a1fba9339c5dfc194a2fb31e398345c7f653c73852482c4c1ada0b6d047f82ebc127e28a31b5e4fece727235b297d9c3a7416260a231e2285ebc14261f5905a389404167135b386008ba8410820c171b5e87d6464793eb3854e837ac1c361fc3076e8283471b132b3945a88ace1c360ed314f44b2ce1a2609830fe18386c6daa0ed3070e85e6c47b20a9306f282004153a09830fe18386c12360d1b07698374c2fa60ad305b987bcc12160dcb0f958396c3e160beb1d7482d4c17a209d1055e822e4170237590fc882f741b712fd3868989854115a2539054e8344c1bd60e1b0fe183b741aba0a93045e83af43f36201306e983bb41bda0e1d04558e64c60260e4d131a87e5c182e36bd06cc85ce41b761fbb0fad8376c3e8e0b47068b8265c564209130551889326aa70e4d12d24954e1a260b730f798372c3e56179b0549827b475d20cd111ec4a94e1c8609c31a29829ac1da63e689a29c344c4b863f89076982acc16560e1b149a823b477b20a930668824c469520e911fd44b64e58922b129ac9c3374564238749cc9c344c47b20eed04f68ef644a720a9d068982cac1c362935076e83574152609bd0fcd8316c1ba608330645822ac161630130f9c8393411f12b138bb587dac11d60ed306e985f4c1c3609f305e5822ac3ee6085b0fe18d84e10020a9d068982a4c13da3ae90f8e8de641d7a233c9209ced747027089d04f689852602725a51bca4804e18920d130f8e88f64113a28b5050682ea4169a38d9045589254152525e384068c0f412f2363d1431839a412d20b690bb483454112a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9314f88394c1aa617291b908208a63df089d17b78fe227ddf0801054e8355416aa0b9d04ba820ac18560dd30be987fac1a3623b69c77c2a742fd60e1b074d8c82418452f6f86898394c14a6082317c885f8a66df0a6b10b78e5c27adf0c4906898ed74168609531ce74a5be156626211658485be1da60ad31b784b9be18021f8904e082e2274df0ce1054b4a9be185a0df49937c2a74107a0a39176783b4c1815246f854e8cd441a25286f8be9823aa60df0989182b822727f5f08010598834c42e8225f69dd7c200418921f3104588322410ad2daf8fc48938417e208409cd7c7ea42fd929af840083124153a0ae91cb8835743e3a176b0fb5823ac15d608ed07698374c2fa60a3306058392c2e9609f30fb9830cc18720a9506e489f9c170209210590821a26a5f0801054e8386c1a360ed30be985dac1c160d5d0574828e2745f0c49054e82a0c18460e1b048d8346c16360ed306e985f4c10660e2b04a585cac1c160ccb0bfa828e4152a0e3d048c87c341a520d649ce7c2a54539f172906764c73e13760a7b062c839e25d9f0a9d068985dac2f360a9315d38e25c1196083d0be98382c147138cf854e8d884549d30cf876985e6a419f0d130bb5823ac1da617d30ba58216c574e0a9291a7c206414ca0e8496a7c3a741276218f14e387d6c1a7a09070b8383a1c19ba0bb51d27c38b43e592a4f860585d2c2fd60e1b051c82a5418460ab906c14a13e18020a4907438361c2f0e1f5b076d85f6c127608bb05ed8f63e10921f8906f885fc4731f208f04144a63e180227e105244863e1d3a093b059d87d6c2fb60e870fa385d1c56420e131b0885d8c19b9248f842487e242fe22d0f1047c29c410813f0f85b985dcc1da60dd30535821ac2fda089c9187c37ec13e93d0f84d1833725a1f0c010524837c42fe208291c0782102421f0b730fb983b4c2fa60ab305e98883a541f082304a685dd2441f08010598834c43ea22d309207c2c142e89380f8b9d832ec65d61f5b0bed830d476cd37f7950b833724fef080105988f05c1a620d0d05c085d4416861fc292fbc2484170139f78bf687c7253ef0d6b0f8e4c7de10020c491e0b834c42f520b510f8e82e0414d60ed305694f3de18920ccb0565820cc14660db305b5834c47eef17a90f8e4bdde15b608409bbbc96dc3ee9277786e98edde10d617ec95bbc2acc1c360d3106a68208a5aef08bb076d82b6c1b0e3f2714f38a3d242ef08010535835ac1da608330f79836cc10d2093104108f7c258ef24211b804d1de10d20ed30f794e1de152a379105694c1de612e0828903bc3b4c1b560cec97dbc7d2c199627b786e9820cc3fd60b1b11dbc360c18453db78fe5829ac12ea25b7848683272736f0b2105c04a6de15e2094498dbce15c12d20d690bb485c547a6e0c23070d83b4c16e634b70bb38fe9a696f0801185b8320415022cd6985bcdcdc14ae0c8f07278d5426e6f0801166b82f5c1c3e0b0104408d0027a6f089f040082a747bae0d810574827a4184e0a5707278233c1a02179d1aa882dcc1da60b330b8583b2c16560a6b070d826e43f86085107218ef64111a0c8d052682c7414ea0bd49eebc200445ae0aa705eb87d7c1bbe0b0104408d0041da60b2b070d8be9c3f860e431dec48b5e1afe2cd69e6bc3b4c16e52cd7844f8cd5c123a0e9717ab4a35e10921f8904b88fd5e2fe2084097abcd95c10020c49068885c4442ad335798ab83124153a0d130636829b41cda2197058e4c55e10ce365690abcb69c16560ed3154b4d95e1a6e0c4906e482dcc19e60ed305198386c14b639e4922bccf741539385786bf8ee5a50af0c9d182bcec4412e52057854483624138a16f09bcbc20a47fe60b929dcbc8e5c1c3e1f5f170b48e5e18920a9d06898845c18da0e6d07278d504432f309107358f99c1ba60ddd0b9582c32552f0d130f9585e6c15260e4304f682332492f0ed31a004e25e574e3e9118d04c25e3ec61fe50604823125e2f0c01074e828142e720b39046c87d6473093d1785ea828042de1351786008204417c20840948bc219c4c2d3117927882922422f089f170b4f85e3f5a0a3e970bc219c402e261785af834dc6d4d2a17858985d1c158e27c29e0bc3a4416612c17900b8da9a682f21b105ed8a994502f17db0bc38dc02402f23e706894ff9e3e56179b162482d324fcf0c19070c8359257cf0ac5053282a5247cf226705354f79e7e4e0bdb153285f6c2f0e29e7968083a7263cf0801070d85c6c1da60a33056982ecc17021f51069848b9e1b6627110f8e4b39e54ca3f269a73ccd045ec924e78ffb82a942ffd28e7849d82cec3eb617db0fa385d1c794127679b78834c276cf1efb04a382b1c3dea2b2104968384a6acf1fc706088249a72cf085706088255a62cf0c110ff34859e6d22091a9f33c2a7414d60d6b0769820cc2ed60b1b14334899e1da60d6b0bcd820cc163629e49c33c98844681286786ae8310c3f85206785a2838927f4f0eb712404be9e10020a9d06aa85d5416192ba786248344c134a0da5054a4b69e10020c49048885c44111929a7874e83a1c108e0cdd075a85df26d4f381313938313c5b352aa78761828743df60a070516827d2694f176318084929e120e1707071685cb2614f1f6317394829e140a25ea9f93c30042fc209e1042049c9e58b63ac711938313c498d2327868982454189e2f611e888881c40420c250762820941c360d1b076985f4c3de61f2b064d85e6c1cb60c2b04d582a4c10020c490721827b416a61f1d0476837245cb60b8104d68318c2ec20ed5049a88c02738f1f2305c24a71e12760b3b0fad85f6c3e8e174715908304a758f0d1305b9833cc1da60a33070d8296c789124c7862482a745ec23d111103880841c36091b068d82c6c1da60dd30be9820cc16e61ef30f958396c12960eeb0705826ac1996298710238357418863c471f0383722788f0a9d06f68e96c1bca2e5b05a9821f44ac120478400831247c0e0dc906f68e96c1c860de5054a8b96c57360b81068c8fe6c135929879a4382a0c7c0e) (ReplayFast.packedGroup 6 0xb3f06d382e3c106e2f9eb770c32b45afd4ee184c48a1241b520dc8b370c268c10b20b830f9e56b86622e4640b570c30b4116a09f4b970c3004b6c21fc7057b87ddc2dee3551153299d8491c21f5b0f7d837d413ea08351e04523861d3a0e870fa38ac84de820b4706ed837ec1bea09f50fea8c88acec30c2d0f7b8f08c1bcd5b61bda0825fcacc20ce70bdb827fc18be09bf0f9f87bbc6aa2766128b08c45c473e173b063f87d6c116a1efb04fa54586c1820d3b06ed837ec13ea239f045a831faecc30c2d15cf559861d3a0b13383087d5c164e0d6f0677829bc16de3551153293184b282284f31a053186622e0a170b9d8cbac78461f5b0fea85dbc3df62a6eb830c2924162663a106b685db41cce1f37075f824fc6aa2099713b38f08c1aa217bf0616822d478e20eccb1d0c29241626792122908229c179209930b8f82c7c6aa26b21074e94a843eb6175b048385c1c190e0e873820838b41a760ddb06fd9dc8419ba1fd5068b837d478460c2d0f8f54a861d3a093b0f7d8251c3f127041046d8276c17b60cdb06ed85f6c3e0e0a87058385e1c1c5a7721066e87f5413461ef504968284aee430a1d05b183ad41a5a09f5061683072d6430a55068b8f08c3e3e0c2d045a827d43df60dfb0fad8376c1d0e0b4737a0514869b820e9cbc90c275cc3820a552c60524865ad60b92b890c29241d3a0b63076c82df415b20d2d0f96831a41c115621860083a7416260ec3071c82e642f320841066e85ed416c609f506968a69c185a1f5305615508618020e9d20109130456420cd30fa38ae343eb60dbb20205008618020e9d04a39e104168d4fc1874e8295410aa31170b9d822ec3eb60edb06dd8251c1b0e1739059c8384c557e0912b6e0c5cf419b94dc1b0e082954622e173b045d832ec3eb60edb0bed8251c1b0e7440b0e0da50456425241272083a741276094723208244c11760cbb04d183a8c1db617db06c38dfdac5830adb1c0894902f9832b2127a057306127e0c110717533061aae0c11061b5530612263315188b5130612263abf37a056306622e32eb0b9d8268c3eb636cab060c7e2410920df10bf88a63ade835441074e53d0616260e1304898258c1d460b92bda0c29242f921fc92dc052d06509e2a652ca098d0612760b3b147387d6c2fb61f470ba38ac84ca830e1304b19e50616c62da4aca0c923c180169418fa38331c158e1f5b076d85f6c12760adb065d919029c831f5b0b9d83a1cbf0246418600829243f12084904b8839c445e15241874e85d6c17b61f5b0bed8251c2f0e74419dbf8244aa8830e13048982d8c7a1d78418fad8376c1d0e1fbb20205c10651ae0c00a820cdce462ce082ea020c5ce46b420b38afc0c2cec2fb6377ea7c0c5dac11d60ed30be9829ac3ee63294adc0c2adc11ae1fb71f8d824ec16761f5b0bed83a1c6efd6d81854e832f473d17581871282a52ab03096504c883ae28b030801062482a741d0209810f98822c41aba0e893f40cf8542ed55e818fe387eb419cd4e81841a87e4c10820a8d07188eb42f5030a9d06ae8360c197a1fc2b940c215c3f5a17b6b140c31241d5209a910bb834c2d903080113b38dbc466fe336eb240cc06c6d794481b0408386c163638950769820cc11da32beb040c344c184608230541880fc10860a930bcd8216c1da617d30f8d83a6c11d629c0b980c31241a260dab05358386c193a089d04118394c19da0a93072487e6c10b60dd30be9821ac11d63ad50bf6504067c2e09f6bf00c5eb41b5a0af6b700c5eb413ed4e0184008312416620d3115df9a804a0020dc8b500c200418920c91051482e041c420a88be00c31241a260e530bd485fb2e8030c4906898208c1ca60a930fcd8d2a41ba60d4d1ddf540061d520a5105a082a227fff080106248fbfc1c360d1b076985f4c10e629f104b9830ac1c9209290bba82a242e4216f09f7fc31241a260823151f8394c1526179b0fcd83b4c1ba61fcb06d5821ac541e0ced072485fb27eff1f750fee8308a6eff0e9d14738edfe1d4609a31bfb4cdfe10720ec5049082d625aff0a9d1abfcc7bc1da60e1b074d8308c10461fe30bf185f741b7a203e9d3fc2ef42ee92a7f868985e6c63ca09e505494b1fe1da60b7306e4491fe153a0d1315ef8308c10460a83068682cc46e3e0ab29ddfc5ea476ed2bbf86248364463ee0dc89edfc312416520d0d0676496fe156639bf8bd4834c2537f0b4105c04c6fe126e0c2d069d822d41bb6230e935fc3374757f0ea315c64aafe2e7a3aea995fc35ac611122bf86d0833847e362c77061b492fe10020c4914988b4fc64a2179b042d8296c1da617d3051982acc17a60cf31e184b4fe10020c49070d85c6c1da60a33056982dcc4a612e3f86898d8fe70a20822931fc5f4c6d3d3a3f84b0881a2547f0a9d06898308c10462295101f8210c177a0a9318678f6da407f0a9d06898357448de176b07298d85257bf080106248386c2e360ed3051982b4c16e60bb31caf4c77e1ca61f1c90efc2a0c48a13edf862482a741a26355f0541835741526084304118246c1a360b1b06e985f4c1066172b04d5835ac2e1a08ed19f783724113a0de505a985e8c1359355f86118859c3e19395f85988997c1a61315f84008312449ba276705988997e782e0d9112484a97e189217a904688f5bc3e392c5f841f8918c3f2e176b126e8a34260bf0b31102fc5dac7f3f0ed305594be7e153a0a5f104088fc41ab92b9f91cf831fa673f2c9f1dae48e7e3dfe083f0fcb8217c7845259f868982a4c1b06179b076985faa7d3f08b5061682bd26d3f0c49046585eac12d60a9514e787c72793f3551164fc344c1526249f86248344c12a60e53054a8d9542e521f1c9b8fc3b4c2ed6179b12284ac7e153a0c0b070d8f47e187217bd04114d47e1a262fb7170f8360c574e0843129c85faa5c3f0a9d06ae8d4bc2ed62a4d06114c87e1cd627b706b54f07e193a389507358308c1ba61feb06c14c07e6e020d87142783b6c1176311693f7ce6bc18913bef872982c7257df179b19f7c31241a26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab0bcd8332c2e3622490411908a43e3a52298b948a3c47f11422986898394c2fd95c29862482cc4e5920a290644550a615a60bd3076985f4c1566174b070d87dcc10b60b31041183644793d5fc986a98a9642fd94fc986248344c14e60973076985f4c16e61fab04d98232c16625889069482ca466926f10b6e4d872415294dc9854e8344c1cca0a951fc482b9412a60d050fe1826141dba1f22b0e4c20041a261f290f8e8324413220d9106a982e043e720bf50bf68388411e24e08b964c20041662588906488388417015cc984008312414d6096b06b583b4c2fa608330569825cc1b660b312c448324414520b81071083222de93760927a4c3124193a28490594825cc166217d304d95ad2610020c491f4885dac3ed60ed306e982acc2e960a6b043582a5c105a5889059883444d4923c230724834a416521f1d332482f14104a09f70fb798b0443616649a7888344a8c93085704128eebab493424904ab5a926f8920a6b076985dac7d224388a124ca9946a2d7c49aec490e22b893080104c4836241c4229beaa24c3b743f85644986248344c2f520bed1a5482a4a9093588904c48f9c413656049840083124152a174b066583b4c10660ad306d99622416620ea905a8964241701738984fb83044185d63899b9c829da87132a651a8b830babb130c491f4885dac11d60aeb076985f4c14660ab306d587dcc18660dc92b449ba243e3a5e89841682a5add130c492744c5ea4ed135889054b55a268d1217cd067651a26d9120a96bd44c200418920d13070a82a4c19da0bed3d8483aa4d1120c88b644c312462be58890bd48d952c91347e12a8485ff4147d58898416834c2d1136089044287ec44bee17d8b044c200418e20d6505008230413062aeb174d820c416f21fc2bd84c20041a260a95043485dc43ee20a9305c08318c4fce0b530bec8dd4416b15509b6689c0c4105a4809051f5642610020b410748832244c7e0972b084c200419120a95071082b942de14e099f6a82f92ec130a6b06b583b4c10660ad306d99a82618920d3105989a80416522856a104c312415660a6b069882cc4113a0c9d0bd482ca441017809875482d44537e0a88a404c200418921efd067e82ab4afe20c810540824442ece7150abf8c2004189266b129789f7c41d0209810f98822c415127e81122b5f7c68be262f0aef8c7d6c19b60947046388a82abe30e4304a1830c28be30801062482a741aaa0b5504ae8387c1602088106ba87f2c18560ed30be9826cc12d60d31059882274193a17a905948d002a5e30e4f3ec858bc6b0e26d710535839ac12d60d6b07698374c2fa6083305698372c2ed61fb304b9830ac1b660d31059894dc4eee20c8f122b5ddc610020c4906e499b441d52306f054485f1416820c70a9b8c200418920b492dd887c04d4016d71840083124113a0c9d34b882d24b7621f0127085a5c618920d1331388323c19921f13122b85dac3ed60ed306e982acc1b56086b0598833b42fda3dbf040682134636d62718624837242f520d31055983acc13660ed306e985f4c10e679b0ac38c2dcc2ee60ed306e982acc1b560a6b070d821ac1a620b31044e832747b7e1fc306a69f002b7630c490724966c4113a0c9d059482cc415660eb304d983b4c1ba617d3043982dccf3630dcb2a98566c618920a6b04b5835ac1da617d30419821cc12e60db30598828a440ad56b19cdf82272cd630a9d0689829741cba0893064983adc2e2667310535839ac12d60d6b07698374c2fa60833056982dcc1036173305d5825cc1b660b1b069882cc44a326a0112408b9c490624e00b398c3124113a0c9d3b1883b4c10e60b7306e5964c416520b310759826cc1ba617d32a98c7ecc13960973061596742b2630c49124085ea41a620eb304d98374c2fa61fb304b9830accda17631862482acc1b560e1b069882cc42f520b291edf892043f860d4d1f875f0c616e617730fb983b4c1ba617d30559836ac1c360c1b05e9920c64fee0cecb818c2e5c1b8e0be7051f87f343dfa0cfd05569f6441dce091705af9ef4648ae176b0fb5823ac9f020ed306e985f4c2f660a73076587f2c14d60c7305e587dcc193a59d1840083124cda20e490476824a450920a8904e285bc4140217210bea835d2cda308010624837241b520ded04c482a242f8a0c710500833043e6a0d74b668d8344105e0d2f05e7828bc124e0957050787f3c3f9a1efd270887f9ac1a37b51056787e7c1bfe1ff7059f822947e4e0dfd153285ffaf6a375511b9c837f496a30de7060085f8413c208a50bf387e5c1b2e0d171d325d54610020c4904169454419020a8104888369ce2a3305f122b54546eca2177706fb821dc11ee085722c882bdaeca308a529288395c13ae0cb7041b8fc9c1bfa2a650bdb54946f0a20ce9054785d3c171e3f2706fe8a994139d54518624828a41a520b84bc28df644eb220ea507478387c133e0d1f1f93837f448ae0adb042f85dac1db662c1175083b4c198e0c6f0ba58ac84574e0ac51a53827bafb231f5f071f8d50451222456bac8de6441b1e178f22c8c7bf49c21799184008fc9c2eb61f5b04a39444414be0d3f058f95c4454ca1f3f11a085bf411fa09e30bb587dac11d60aeb149883b4c1ba617d3051982acc2e960dab05358306c3ee6085b0619834c4166233493f888a97c16a23c1705c05fc465f3e0d9119cf5bc463e3a4f11854a8354c2fd95711b2889ec4454ca1f3ebd88c344c468216fd047e85dac52624f81110a8be7c1da60e5305358ed7411da0c9cb288c312454ca1f3f11a085dac9f020ed312df544461bfa1efd27088247c1dbe2b65041f5384610020c4917348915c2ed61f6b047582bac52620ed306e985f4c14660ab306d5829ac2fd60e1b043587dcc18660b31121e97f841c9217a905a887c7417023c17067657f8618920dc90594836443e3a7c01167a51f8612d20d6905b485da493c20be705cb8371c1dce65e1047585f4c3ee60e97048b8d542cbc359e11b9c82c5c48ad59e1841787f3c48ad49e184fe82bf42ffa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d3b82572162f362248b642c302c1c160ed30be985e6c12d60d1b2c42db9a410456885862494414108608230b8d8e25414660b2905d982cc4152d7705a38283274c60a089ca382c2a7412d60d6b0be9820cc18560b1b1fbf58c1610020a9d04f68fbfc1c360d1b076985f4c1b960e0b061587dd42eea0e3d15aa87cd2a20b0a9d101f8357410463f610bb55b8161a263971064e8227457de6e793d02c3b4c1ca63f40b502c5cec3e8e492112535481615660dab070d8addc16620c231edf87c72e80b080104b98382c1b120989051c830e4118239b6b802c30a4e0f20a96b002c244c1c2609631ad28cbaadff30c29383c53fe6509e37c0bbfcca13c53cd57f9849d8b884d7f147f994278a994b2826bf9874e824ec1a760b3b147387d6c1bb617db0fa387eec2e8e2b210b9c82ce4557e0e12acfcc200414421f34a4fcc20041a8217d4a8fccb6bc180161f99d1f8200283f30dad316095082bdf30c493e18837229df30c49217c8372416e61f73076985f4c15660a7305e982cc4b8925888a17cc312489f2089d1837835ac1d52083306d99622289f30c4906d485ea4909168f990508200291f3422904115c3e6fcf20a48a87cc7f9c194a1f96a07cc3664133239a0afbcc2b9415256f79853593de69af22538bbbccda9c3f1d577986d685dfacef309e712b251de691c2231104fa56de618920d1326bc82274193a2d7f06a985ca446822791054a535e61a260a6b04b5835ac1da617d3041985dac13360b1b11a085f8c18a60822bf3cc5cec3ef63076b73cc344c1526179b042d83b4c2fa60e1b04758fa44563e0c231937891bac4f30c01074e8235419aa09df0bf787d8c1a5a17072ef887c1af0f30b312c4482ca4669239f6b83cc344cd0320cc5048a82c54144a082504e285f1488b217130429916e4155a08e131dc833f43dfa62f0b1dcc2004153a5d99064e822747ffe1f010bce83174b76145b9a4dc828fc185e0b030bbf526e6193e0a49074e82c4cb9720a2307118348c1b2608e705db85cfc3ffe0a1f06d68284c128e1f5b0b9d87dec10521fe5108a572e6e07208ad0f8482224e1720e7f0bbf85d7c12fe0a4f379c828fae1730d91047682cc43e520eb306e985bcade732a65239c82cdc185e0c671a8b51ce63fde0e9d0fb18b9ccd2720b5d197582924185e0b37063387dbc15b208292a108302418aa40591e3c91302d2730e9d061782cdc18ce1f6f065f8313c414e5421326c836bc1c0a0a1304a1832bc128e0d4705a38b4fc3eb60cdb06ed87f0c120e170707438291c3f0e0dfb0641838b419ba56210fea87cf2e0730801054e90d641b427dd90774827a4129e174f0bce83174139e0a0f0f8782e3c1b5a1f6317398829cf7d20d0ebeecc3124153a0d133f8c8f3c4193a089d056987db416520eed072983b4c15660deb070d824c410461fc306a883b743ffa0c83045e839fc12fe177f051f836b485b25b59070750b663fde0b370baf87dbc3ec664d906339e362c9b30e9d04d189afaf1b30a4905898284c128e0d470fad8336c2e761f4704e3820a456420b930ff287e4c2f2a0c09242c56d6618020e9d06f482fa4111e30a7069c50d6610020c49054e8344cbb320c9d044e82ca4125208ed072982cc415660eb304d982ecc1da60dd30be9828cc10e6088b0bf987fac12e60beb0b8d82a2410461fc30b7883b743ffa09bd0f80828041c420d83064c82be457214459a8cc82ab411c27398b42cc30ac3ee94859852485cec1d760a690414501661492173b0fbd820a43fca08c4bbccc3a741b760bbb0fad8336c1d0e1f87337083372e7330c492ecc83274eb320b2905985766610027f190f80966c2eb330a9d0559836cc1da6083306b58fe241b3a1f9d339854666153a0d13238c87e7418ba099d2a4c8d4e41a260c9d0444894e4e5315a999f248c79c19220b30b94cc2acc1c360b3104c8836444b3e6c99854e87f0c197a0c22aa4cc31241a260b291fc482a4c1da6085b055985f4c1662409985e98f3c2fe330a6b06b583b4c10660ad306d98f3c4d411471986bf82a741a2658190bce8d4e4153a6d1917f292064a8920822b68cc3124111262193c8c82ca451a23f88bc8cc7c7494320823070d8246c1a36171b07698374c2fa60a33056982dcc3f5616f3069982ecc2fda2ffd2c4452866153a0edd17f287f0ac43333e906248344c15660b312c4482ca43e3a0a9306a689ddc3f3558198627891bad0330c4f21f45206618920c9d044e9b9a416523f890fcd83b4c1ba60ab30435824c41a9a17ecbdf4c250cb7d31f79044583b4c1bd60e1b0ffe8208a87d34de922f4835fcb3d16de9959e820029bd30a6b2e6483b4c15a63cf0a2f4c2ab411c24f48acf4c2a74ccd23cf10fb08298415a609d305e987f4c18660ed306e985f4c10660a33055982fcc2e160d8b0ba583b2c16560a6b070d87c6c10d61f730685824ac10b6098b05759d9a4a2d255690fe183b7417aa576929b48364411da170d152c85fd2aed317b1073282a541a260a930f9182b941a0a0984a9b4c326476ba099104b29560412620a9506bc822e2aad30a9d04e1832f476d60ddd164f8364411da0c8ca8b4c892410463c9f2114823b43e396e6986898bdc411397669875688d045afd6669862497324de920ead349493ea415a609d305e983b4c1ba617d30559829cc2e960c7304358216c1662588904c88364414520d290594984243e3a17ed1aa48ed729f530c49068993f24b8520ab30759826cc1b660bb307698374c2fa608330519821cc1216088b054587e2c1a960dcb071587cac3f56176b0bcd85bcc2fe60b8b04e585cac3fd6089b05f58332c2e363e912b9487c74c5520c89071497f24152962a9840083124153a0d13068493724db920905070a834a412ca0a9307298294c13da1fc30bfa83b743ffa7a8104de85c341c8a3d16ab94c200418920a9d0689824a42e5208ed1fc4832249b920a95308482b9413ca09530b7887f0c14020edd064c8ae44f501692986248344ca8524fc92e1482acc1b660bb30769820cc1466) (ReplayFast.packedGroup 6 0x2360a0dac3a74162609233e9a821fa9d6b0a5504ca8c45c2e761f3b0fad8336c128e08fb0f83972d2a56b096f0b7782bbca7a97cb5984894552b96b0c01074e9e2d411aa0cd5325ac7fc43ec61f2cbc5ac7fc43ec66185353287e14182550b5a04a9fcd2c16b3a5510688d952fe6b0c49349a8372416e61773067983b4c1ba60a33070d821ac14b608231124908a46ca9433596f88344afa6b1ff1045a87cb42e0e1f070fad8336c127608db10d898302d26b6755309a82a5ae26b0c7f0fdf94f52c26b77553bea938d4184672d504d6538d6cc6a0eb3192a836cacc6b0801054e9622416620b510468920d43e3a0a6b04b5835ac1da617d3041982b4c3fe60e0b058d82e041046174138ea520d610023dbf06d58e9541da608230569947542e820b80bbeac3aac13560dd30be982eac1366096b068d91594184553d5b8c285dbc10de1f63045a931543fe244953a2a55756141209d90462517563ef608fb0fad8336c128e7494b8eace4c4d90151d58689833b46caa0bab07698374c3fe6179b07598282c15265889041c8210c16a20b58b96ac2004153a0e1b048d8346c2e360ed306e985f4c14660dcb0b998382c18560bb32c4482cc416a20a510fa085d0416ea0839063e87cd2eeab0cd11f2496222ceab0c490bd49da24762a0ab2b5aac312472e24395274a83724daaa080d28aa98552daab7b95054e83874dcf23a5506f28208c184659951a8f820f41471515584268da9ac2ab0a9d3dca83874dcf20de51d17919541046084335ca51956153a0e1b068d8d4bc1da617d304218396c1c160b53043e830e2d8ab0e43041153156154a3416ba2ac3a74509e370115329650412760d3b059d8a39c3eb60ddb0bed87d1c1bf61747159087bd41c260b3d151151e5619a25888bdcac7c7417da6e78b5cac3574535e20510bb554e5613ee0ead0bbf50e561a267f151c18828e41da60a19070d8ac7c10462b0130ca5665618160e0b076985f4c53e2369eb0cac91bc12a638cebf4ade5041c255e95840c9fc5414714e9585b9833cc1da60a33070d8296c10467765061152a5618920e4906149b394198a0c25041282f141d8a4714ba4ac261c118e37013e6051256132a31170f9d822ec19b60edb047d82dec481d4095925f82a5afe2b0c0b070583b4c2fa6176b0bcd8346c64a14715873f82cdc3fde0a4f064f85d7c13ee0b7f250a8319c2efe6d15874e83b0c12fe1f6f04d183a8cba8a1ff10fb19af943eb60c3b049d8311c8c2a4e15052a9df929c2b1f8905c48b9bc3f0a73e4a30ac292416261fe5040a8de5a942b0c67210a87d8c2efd62158bbd82112842b097f0bbf97056fb0a29c72c0a87d6c128e0c130fca87fc4b3c958158600829242eb6173b0fbd947e410521fe504f8823145cde52e4bbf2cc45cb1821f3b0b818336c1cfa36aab5f2c2924d40a0b12b9f2c3a74c30a08fb067d8336c2fb60d0704c38221c14220e2d066e85ed43e5959e586008a71cfb0a1f8917379ab943eb6094706098365418aa2b211c2a8331c118a0edb04508bddad5cb0c010bad9c3e4a5cb08a1042058b96153a0d8306ae898842fd56ce59cb88a5bc91ca17d305e98382c14720c391fd782a5a91cb08cb06358346c10b6082306119d594eeca0ed321b25dd96153a0d1306058ac7c1472083d31b28254c1ca629af1a8f58d9615260d12a1b2c8924daca42290f8e5b5961892522906895d5961a260965147882a4a8acb0c490598962247b7e3f76a4b2c2004153a4e65057483ba4191e0e4f3642820e29ccb0d133c3293194c8ca1f13042f83094c2896a658b9d822ec3eb60edb049d82b6c43621788ae32c29ac1c365344a632cd5043dfe0c251cb859196dc0a0c250bbf5e196bf0a6065066282a94c08a57a5222258196166e5ba50bd698114af4a444504129b802af4b0d130f8985ddc104a6144add2d7294fb4a086d06a783a7c19be0aff3ee25f696113e444505e283b141cfe0c01074e83b0c854a1f8105f487fa4131e1f4f076785d743eba170f0447902943ec61ff10fa287dec11f61f5b066d8311c128e08c70b819f302854b0b7f064f90f12b94b604538529a294f14a43c50bcf98294101d78a587479829418ed68a58752982943eed70a5854f82fdcc14b082522225029614920b133692821b41ada0b6d06b382d3c153e08ff0b7f911141d8a0c1f0fb187fc42e5a170733e287c1ada4b0b7f060083a74a84a0be90ff48389c1d1e098f06a787d3c888a0bc5076285c3c111e1f630ff887d143ef608fb067d87d6c19b617db049d8251c3e760d0704638221c622e7cc10fc4823d4749d5425852482c4cfb8a0ea50fd282194194e0e9f06cf911141d8a0def0fb187fc4c30a1f7b047d99f163eb60cdb049d8251c11b6098710d88dc0476ca1f88a1e2c5d7cfb8b4a452d628259c3efe35410535825ac1ad63971076985f4c10660bc5076285dac1c160c2b058d823bc103e08232ea2838fc3eea50c50bba56b16113e444505e29f31412fe0c6738c287dbaf98b0c493ba28386c1636171b0769820cc14660b7306b582ecc1b924e89044e5431610020a9d15e082ef43e420d5d071e820e2ee8b0d13041192d1411d64f810be98394c7ee14b45851f9cd16868a5345864e8fbfc1139434585358c33cb0895d45b8a2886c48a42370107438361c3eb60edb049d822ec928b311728fc5c51617b62817316058516153a2ba70ba58232c19960ed30be9820cc2ed62ecf070582c6c7a3e0d5ca522d8114a88a177704128ae9c2e9608cb076985f4c15a67404aa22d1114104a09f6a222ce5c4908a089cac22c2a748e0a5a84a422c344cdcf27a0514f8581161bee354104128e5c2bf0b0c4905a485d24dc0a0cc5041282f14166e6e0131c2827da970b0e870fa38dc0479416385873f82dfc9b097d85852a8c45c662a0c12a6c2c2a74149e0c9f0baf825fc3ede0c6738c29fa14147d71859a0b8c07c8a4161858fb187fc42e897e85b542829ac1ad647050769820cc2ed6179b058d96a165c7e0d5cb542c2a74193a089d1f7f8bf94d10a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f115328e63a833b2a652ca05fa76866a0822af4ec29ac1ad60ed3041985e6c16362248a34ec7df4c9117a9d8bb482a5ab53b286f1f485aa763eb60ddb05a392e12a53b0a590bbe58a7617a608eb244e5f2761a26572d05495b276163627111b6a5d276468208fd0b7e93e0413da246eac4ec2b4c2ed6489d9f4899872e13b0ead11a0823f42dfa089d0475891bc2fa61f732f9655c76189208251f48827f415fa176b0fb5823ac15d60ed306e985f4c146617b305398302c2e160e4b0ba5836ac1c3608b304f98202c1536095b0fb98216c18660a9506e48cfc4f511561d85569fcb2cc3b33f1387a518761a260ad305e983b4c2fa60e1b042d9d6b2c43b4c1d06768227417560dd307355307640ee29f0ba0ec7f043fa1541d862482a741a260e4923f683b4c14d60e1b044e8d3442f520bed0549891bc3f3609bd06e98322c15f147ed854e8344c2ed6179b072d8a7c41aba0a93044e9b60468e15ded854e8344c1d5a0e1d3626989b4ddda0e8304c18d954c16a0ed30bb585e6c1cb60d5d36c082a4adddb080106248344cdada0ed3056982dcc3de6088b07158326c2f360e5b06e482a4c12861fc305a98246c1a360b1b1d2a8374c2fa60833040687c2c2e56097306b5945542fea536d075483b4417021f913e8687c3415820cc10bdc82c541911536d854e821a415f21f71043e8318adadb0801054e8344c16560a6b070d8d9543f860c2304069455455ca09431ba88ef6415260ddd0fcd8216c3e1a0dd30be987e4413e60bd305c085dc41da20868b136c3b9413ca3bd91fc49b1b61da63654a636d8124b1120b091a3b82aca88db3cf104448e1dab0db08010ba882e0415220caea836c35fcab5a0a972bd68fce4115e72ad3bd6d1eb41a2557ad85af8a544e55947ad85b9833cc1da60a33070d8296ceb5953ad8689829ac1ad60ed3041985e6c163675ada49682a4aab5b0b5f054e8344c955a0b730fb983b4c2fa60ab3053582f4c193a089d054b8f3c4a05a0d3132069a824197a0e5306a697be2955b0a973956c31241a2674ad044e97cb4152634a90bd4964b2e95b0a6b04b5835ac1da617d3041982b4c12e60db31e7895a32c15b0cbf3570836fafe5b4f2d318657cb618920bed254653cb648ae2c11347c55cb618922341047e85bf4841a4ff527c052cb618920d1337868f3c415a60bd3076985f4c14d61f73042d8227415260bed2c96dbfe41b91692d84f287de2925b0bf904a18208aa25b0c49054e8344c15a609d305e983b4c1ba617d30fe5829ac2fd60e1b05e587dcc10b60c9d044e82f0c15260bed04f68372411da0d8304ce87f74f05b59f904ba560b610020a9d06aa82d5412e9502db646833143e2a09150412828942f8a09c539c683274113a0eed2d6687df410460e1b068d85c6c6daa0ed30be9828cc15a60b7306e5825cc18560bb33766830bcfd9a41cd041f95a343f2d41cd8581828fafd9b09cf058182e3add9b0801054e85dd4d61a604d0f80831743e695acd84bf94b34185d4acd845a830b48ef152cdb666833a41b1e6c4d392685f9ad99b0c67064f830041492434d0bc082ac41d6209b106d887f243fae0bb70fdb82b5c11ae704d061b836b43ec645d50b9687d142e8a1707056c83a543eb664d9310a50d36989a1fb5054b82d7c18926c4d22a68273cf899454d86249a534199e7c4cb4a6d453415be0dad313c5453618927e4d04a79f132fc9b4e4d2926836b487114e4d840082a74140a724d0774827a42f3a0c5d2df48343ae49b7c4d062454936189241f905879f136c892770d06e45b136d09a0c48a626dae34e09a1f170624921341da629f13426c3924e009484dbb8690822e09b404d05f398136c61a3ffea026c2004153a7b8d2c388fffc3e02179d062e96ec4c4e17b8d867e87bf4b6196b8d858b917c414bd738d854e829ac12d60d6b076985f4c10660ad305b9825cc18560beb06d982c6c10461fc3076e9fa3410ba6b0d0ffe5fa36153a768d062e9ec343ff9768d854b95a3610020c493504962241662780906e452a36e00a0dc8b946c3124f91a4f492c3883722f91b0a6b2cd88925ad91b0b5f06279bc34152d548d86ae85e8c1525448dab8693e043ff2570d1cb885dac11d60ed30be9829cc3ee668f4b786c2014b0194f0d91a085f8aee1b08052c3855c361bb21ff91f489c3d2f61b0be72d86c2014c5e16b0d840082a741aaa0b5506ba58c363dfa0cfd3de85f43610020a4106a087c329a1b08bb147a83b6c1b0e37c0a286c36ec15b60d871be08bc5a921b0c4913b38dbc42f520b31059483722bc1b1fcd0bfe923d29c1b4fc123fc5d8363eb60e8714f359836189261f93c3c5e83614820a50ad06c2a743ebe3541144883572a41b177905f2588361a0a0d84a106c2a741a260d5d047585f4c10b65b7905495903618920ab3053595ac2b01b6f49277c5a03610020c49048885d9c1662205f11a05ffd6189208ed123793fd617da0dc8bbfaccfc4e80957f58bb48ae9ce1ea216f0ba556fd66f8221211a8b52fd618020e9d0fa38ce14198d43f5874e85ce416723db10bcc82b64624155f58fd691482cbeb0a250ff1517d612120a7f24fa9a7d6175a0a3ea4fac2a741a265c65370083b4c2ed6179b39a28246c1a360b1b06e985f4c1066089b06158266c1ad61f75044e85dfcddc21fc505498294c1bc60c3d0651593d61a262d7f160493de471dd68f5a7708312291eb0dd9387ad2594115a089f0627829fcbeeb4a95073f8293cd6aa0cc5061282094178a0ec5285a82034f96a09f7064f85dfc3fde0c67263a82cdc2ebe1f6f353a82954132a31170b9d87cec3eb60cdb06238251c11f60e9d076187fc43ec608c53ec28384c1cfa09a30b815a9d616fe1ff10fb1836fc12fe2d4f05c4839c4da2a5c14a63ac2cdc18020e9d295a93ad49b6a08d5066a8277c3fbe0a490ff887d8cc96a17070f838221c3eb60cdb0bed824ec128e1f3b0463833ec17122b2107388304c10521f850ff2986129b6b1f6320da9c4d4fa6a0e2d048382c1c3eb60ddb049d8276c4362) (ReplayFast.packedGroup 6 0x9650732834a43e720ca3048282cc41262655d04ce87f04536e6822ae51c344c12a60c531b4f8dc4417c564a386c198b944b3e1feb04219e50a91477d0d1e0b5c28e19e20b5104345828efe4640a385fe830bafe476623271182c54144a0c250fe28249c12ae0a773ae19a7f458120c9d044e9cc0486470ed30bb585e6c64a2091b068d8374c2fa61f0b044d8266cd2470c49054e8344c1526621d052982ca41bc6774306515388e153a357f37bc8344acc470a9d1aa0828bc14d60e6b04b5835ac184a0ed306e985f4c1066176b044d8266c16361fe306118208c2fba29c0b411c20043ef20cf9049083562c04708010624824441a220930b7e1c5d2c15960ed3051982dac63dd47c3864e9ffd411395bc39aa882dcc3ee60cf3076985f4c14660e1b04758296c93854dc3865a827d2eb8717cd22405570e6de248f4b2e1c7f34105a1f16bce1ca7c410d159c3868997de457cd49c38be68e454cf3a0c22b0e1cfa44104a448d05758d04467e14ec3bbce82272ed873fe7068955b0e3ec242f8b361c3a741626419d3a2a824ec167628e7075a87d6c2fb60cdd0fa385d1c154624f4ba61d430c14aa31170b9d832ec3eb617db04a382b1c828550c3874e92d04162540c385898b9ccfc8621eab7a1c5da463294f43840c82a12ee870e83051e85ee2ce8708e515f351d0e1a260de5054956d0ee83a0800b5a1c30041d0e17870fad85f6c3df60bdb196882bd2da871f5b0b7d5350e18460e8304118390c1886246ebca1cd08410455943854e9b27418460823162d83a0c7f814143b00282c4afc8722cb04895790e9c86505cb721c22949ff14e4386d0923d4a081564386118d57c41ca0e1abd21c2424f20608ad05569060c152e770337419fa0ca0860b7f04bf8327c1cfe0c6729ca83294149e175f059b9de0c197d5043af4e91a0c79e27f83856982f4c1da617d3239e5de0e195e0a3f06df8381416062a651a8b9ab843df60bfb0fad85f6cfb070e87043d9b60e18020e9d059c903e42e716583856982f4c1da617d30ba58386c3ee6085b1e4f8208a8307570306175fa0e87fa0c48af41c294416616e83840692e74f96a7282ab41c2ccc1566465ca341c3124eeaa2c7f29025aa0e1d52590905285ca0eb1063cf13141c2b4c17a60c33076985f4c14660e1b042d82bac89070c2333ce8208ab1070d13123f8af7c3e3a0823072982a4c3f3634a906e9821acf801770398c49b80aae07589d041298a74cc3a0ed30be9830cc2e960a6b070d87dcc10b60a3306118208c15d6679d1e4f5940e2e96387106655e40e82064b9d064e8227411da445d3a0082a5a8207460318c482a5cdc073cf1125f5380eb7fa7603b4fe829dcf5fa4964a301df7f4189e09f72dfe82a5a94070c0105898325c112e1f97287c8305c185a36bd324082364196a0dbb05dd821ec3eb60cdb0bed85d6c100e08470fa38271c17f6177d159082e4c2dea08130bb293a02b7fb53fd064e829ac79ae74aca9fec3124c43a43fd87249bfe2fbfb090906279a7f2dbfb2d773cfe537f61a260e53190f82272cbfb2d77188b9e7f62f5a659cacfec7eb4ba8969fdb37e917d4c3fa0a96a8fedb8042efd61fd862493774c43a0e4905949cf74b67a6cfd34fa59bf6166e0c672d7e5ebf695fa0c48ad7ec327c1cfe78fca57ed3774c43a0e4905949cf74b67a66bd04985b3f6c3f20bd3230e944b42fa633c332ae5e3f62ebe0a4f207e82a5a91fb0a6b387ec216cdcd150fd988b8b5dc102d40fd840083124153a4ddd310e8392412520b290b949cf74b67a0b310498836843f8266bd375e941f4e0fa4a7d070d8246c16366c9d17f283b4c1ba6083332ae82b4c3fe60a8b153f82e2c11360ccb04f282e04152a09410562835641a0a099d1ce3529f6153a0d1306118208cabe23f8905498967c1da6085b041e85f741b1617d305c285e141d16725cb83ec7f14c9e9507dad5e9fef41b8a64f4bfdedaef41c360ed30569987e4147e0b7f04bf87dbce30a177eb5dec344c104655f11fc482a4c1da61f9b042d8296c14d60dd30be9828cc10d60bd3067999834147e0b7f04bf830bc3ede177f058191482dd7b0cc5055282294c9ea172eb35ecdbc48c3a3d7532ae56af61a266f3d3c5e8208cabe23f89054983b4c3f360c4b0ba58374c1c4a0b4b290682a52f17b0d1b058d9b2745fca17d304199957414960ccb04f29d602de7b0c49072482ca4e7ba5b3d369e51cf61c36085b112456cf615660db305d983b4c10660a330bcd835ac2e365884b69ec20041a260931059887f04d87a613d041182c6c5fca083305298ac42c27b55f11fc483b4ce6015e3d86dd87eec3eb60ddb0bad85cec1a764944bd1ec30041d3a175b07438211c10820cdd1be0836d41db2177cb61ec2a74e07a0c230411957c47f12259f076985f741d360de2b81ec2a741c36091b068d9b2741da60dd30be9995743fe6089b04cd8a9fc1bc60d5904ce8328ae7bb1f33045983b4c1ba60a6b070d87e6cb1094ddd854e8344c193a38950535839ac12d60d6b05b597a741846082307698374c2fa60833051982b4c3e660b730ff982a2c3f16179b0b9987ecc1716094b07058292c13360db3056590cd4a4ba48dd1e0f82a4c2fba0c5306f15237610020c49054e8344c783e0a9304ce820f42fba0e5306298254cd902695d0724995741a520c91054a82e0494ba0e252d2e82414168a09210610834c2cabb0801049882cc43f820c30b4aec31241b92465d314082d4412b2765d054a83514c41a0d64bb2ec2c54f4ba725d05c25197690ba0800bd2ec241440cd5a5d840082084e5914a5daa289c976158a0d04a92ec200418924c5d05c0821c414523788a62ec200414020b41202e824c288bb0e1b058d83b4c106632bea42ec24c4f41a0d30a82ec368491ea6388a02ec200417020831072082d041661779d8411889248451679d854e8877c1a257b9d849d9d834aff16b9d85688a1d2973b0a9d0689829ac1ad60ed3041985dac2f360b1b06118877c1045659dbbfc95fe43f1208490600829241be2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d80a225c20041a821f4105985a12e1d3a0b130f7d837ec99e61f5b06ed831541d0e1f4705a3995041225678b86d687e5a8f17538b39c49ce2caef243890bbf5ce2e1d5a5d8aa9c5de62c115a09f72bbc9762e144a6d8b91a085bf411fa306527c0908349839798bba458386c1a360b1b0b8d83b4c2fa60833051982b4c16e6176b04d5835ac17662341294582a5c13ee3cf1169f93c2aa51736d5054b826b418927e831e7891e541b91748baf0582c541c2a09f7054b98c2c965a7e8323f993c2c14ca5395065f836fc959a1f6ea785d6c2c2efd770b8f7d82fec3eb617db0bad9f60ab6170cbf0657836fc1c0a4cf3357058c2e18920d1311a085bf42ed608eb076985f4c2e960a6b0bf587dcc10b60a93124f8da7c3f860bed13688360abc174a0b11a085dac1da60a6b384e827da8c170d131cf28270c56926de8a505c5dfc152e75f305028381413ee7e832836836bce8170c493ff98372416e61f73076985f4c15660bd31e7896224b0da0b30bff9c344c11a20ee51a54911b415260bed263651fce189252f336f987c746caa73b307698390c16e63769066883722dbe70c491ff88344aebe709f706249fa0c197e4cf33570836fcd5e60dc905b987dcc1da617d3055982f4c79e20d3110878354415a266e312f1832bad5e70cd106f69b1b44aa952f38624829ac1da60b7306e48334466d14cf3874e87bec1bf60bfb0fad8376c2fb60e3b048385c1c1d0e1f4705a3821ec1c5a2b21048985ce41672712136e051dce8ff2177ebdb9c7df416065bf52e39989ccfae60b690bb48379afae77573042b828941d5a4e22bab9de90c13ed5573a341948141da65a992e42565ce16e61f73067983b4c2fa60a33070d823ac14b64482b739c2004101a7cb515808260c17225643070d835041da6176b1e44549cee5c63490b139c303c2f6e0b693d21571ced3ea42e2b639c5eb459cd4c738656837f4cf655473bd4e83274113a7fb304338312419da0949059482a5cc3f20b30bfd9c312411da246f05f68219c1a6e0dc8b3d9dce4c3e2a0895048a82c5410ce7db2b9d9c344c19da0a931867836aafb670d37054e97d4cdd6635412d06829ac12d60d6b076985f4c10660ad3061582c6c10460bbd2b4985dd2dd676933044f82a741a264d3318c48d1c4c3f20c9d044e9650cb1660823151f8394c407e0bbd2f8982a4c12ea179b076983b2c93f158b3862482a741c36091b068d83b4c1ba617d30f998242c1116176b158a87c2c13960c2b06ae927e4d1260975063e9cb8c177a08b9057c85ea4b6854d33a3018a8fc973a0e1b1c4a822741da67b92b499dd0ccfc66460325ce83274e2a6089cbf19c3124153a0d1305a4833243e264c3306118208ca7a655d3211983b4c3f960a6b1bbb508ce153a1fab0bb59cc4c1ab94c33b81982a72e8670c49054e8344ca3a60b49066487c4cb7a67033870d8346c16360ed30be9820cc3f56176b0615835ac1aba1775258982272b7a70a9d04118ac04aba653d3844e829ac12d60ed30be985dac18563a7f06ae5574ed3a60ed306d5829ac19da0c9cb4e9c2a743f56176b14285474e631224bf1a3883274113a59431f7f82004153a0e1b048d8346c1da60dd30be987ccc1216088b0bb58ac543e1609cb061583574d12617750fba82ef418fa0d35056087d041d7208b92a0e87f4415f15f53862482a741a26099d30a991c146a820c9d044e9254c1d064693061182e941c36091b068d8b4fc1da60dd30be98ac542e661f0b06159a14c3ee94953844f9c54ef7260ed32e325854ec0a60e8306118386c12360d1b058d83b4c1ba617d3041982b4c1b9617330f85830ac1ad661f91aa083274113a089f062482a74b2862b152cfc825d4d0a70e3d04ea85ee416520c50b029d6e4c1c360b1b0769820cc1ad63541064e82274113e7b93958a9180ab7272295053f8227c8c05739386248344ccd260c6d05368299c2e6e0b1d0535825ac1ad60ed30be9820cc15a6176b061582c6cfd260805074b5fa4e153a08232b4985dd48e0a2f40ab49d87e41d2d6693844f98a4a8d270a9d07418308c44420d1b071e85f4cd0b16293a8f194c4a852709e705e385c5c132e1f9706cb85e5c102e17ad287e8f79cdbf96893840082e042faa0d3504ba5824e153a49e306895fc4e68e2321eaf89c2a741a261fcb061583b4c2fa6176b0bcd8346c6c7e0d5ca589c24d42fd973138621908a2a6275913070d82c6c1da6083305b9835ac10ce0d371aa88e25457de089cac89c308c104608673609835a4fc260d372de15f84e153a0d13069b8d54416e617731d638a544ef5a0ed306e99928c1b560a6b060d8267419da3bef05a15b04e547e48130bb5823ac1da617d30ba5829ac10b62c9ea409c2a741a2673e305498892464a2095307298210c9bfa369f044e87f742fa643450be5830acf05973e3862485e6c3f360ed306e9836ac14d6086b044e8327419da0e4904a49180cb2864228a4f1c314c1b7a246ea8f1c2014152d61e3854e8344c2e46548caf71c200418921f31045883a2410ad66e38b9d822ec9a1a1f5b076d914343e5d72e384008250414820eb8a171db90c6f823d21188b5b38e48ae23410f9f5d38e3ff20c2eaa71c2c0c3de964e3925f8c624c3f178e3857a8abc4171968e3854e8344c152620cf0bcd87e6c1da60dd3070d8212c10d60c23041182a0c1aba17bd06de835144fde0ce51dec87c7286c71fed04b1834b2bac70b31123f8aefa9ac71f57053293d0aaac70a7304b983b4c2fa6176b0bcd8346c89057163a08085dfaa2c70c2f061282a5ce4c65c63062482324c0460ab305d983b4c14661fab0b8d8f92491f1726386249718c1a92602312f89b18ab8c70d3734315b18e153a0d1306118208c6caa60b507699418cc9456863b87a8cdbccb0636f0a831c5e6c2fba5ca305495fe8e10020c49054e8344c1c36091b068d82c6c2e360ed306e985f4c10660a330f99821cc3fe6090b044582a2c3f16179b044d8266c19960d6b05d982a4c3e3a0d5304f682fb41ca60a5314f882a5417c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801054e9d6ec1aaa0b55058082204b05a6f430fe5830ac1da617d304b58c7bc193a089d058a87f14562a587aab3dc7cfc3f9a4bbaa33dc2ab4114a0c0ead3dc393c3ebe0e3f3add87bfaa4f708010740951ea84f7080106409b1eab8f753bb06895b1ee15020da73add8339aa8f7080104c0820dceb7617b6ac3dc297c7dde582d0fe5820ac18560a2b07698374c2fa608330bcd87c2c1136096b06cd83274d246089ca5ddc20fcb9761f3ea9ddd76ec1ca60c531f8882272bb773c9506895b6ee155a0c0ea6ddcaf7c8bb575bb8fe6931caab776ebb051f87f34f976177f3f5d8a79c2f0e17db05ed8fc9c13ed7ebbb639827dabd7708d90bbe5baee152e17690416828fcf9765cbb0bbf834dcd57742bb3271827dc195e0e0532fe50aee1cea4590be5dc2ab4b97767b3067e87bf448ae176b047582bac1da617d3051982acc1b560a6b0fb9830cca8e57f3b8fda97a24afb56f3b854e8344c9e1a23410ff182a4c2f460c5306ae85f742f85733b874e832d4156a0cdd389d8cc441d0d6d3b8539835cc1da60a330bb585e6c1736234132fa9878c2fc5713b860083a74106a1fd514905f8ee1d3a0b1306dd82eec3eb60cdb074387d1c3fb60a3b073d82e4cd87608350fea833742e860e633d1e5b0ee2dea483b065a826641ca27799073c82f0416ca0d70a41dc30041b76087b0fad85f6c2eb60bfb042082ad42de977dbb3c589592afb7080106249edccf53a4a6b04069bdac115a769b39ad836846a2e4ddb0f98949aa9bb77b5b06f38af7cb9b645db8400831241a2642db0fe18308c468216fd0bb5823ac15d67f5b076985f4c14660e530559829ac3ee60c330f8e96224782e08ed124850b6e150674db366d5736e54ca0c0eb66ddfd6c468270daba6dc5dac11d60ed30be982acc3ee60b3106868aefae1b70d1325ce891fc63be0822bfadc344c1526246f0bcd823f41da6597305599758af6b70ead3d219b134d492177eb9add816ca72a0d3704fb9b134d0962a652d2d950843ede715b045a9538cdb360caf05329456ae2b72e1706df5456e18027c5b06df822d4a9c60a972ccd9d02c2e720b3906d78370474b15a5b850283814152e0daf06579f16c17225c5abe2dc2134582d5c5b86899616cbbda0a9313488250c3e3a27150fe15616e18920a5b1a54828cc11a234c8b02dc260c1506619b29ca8238c76d608bd06579a12c54ca0e0536cd87bd4136a2d2125fa85ce456421fbb11229030adb37599b0b9c9b60c13320d9907439b50c1469599b874e836ec3f764e9b10f55466e83360e9cb0cdc34dceae5419b9a738daf41b761fbb274dc2cf4d539769b848483044e4d6080106249306cd4365d1b04c182a0c13860d372f7582a5c2efe2341047e85dac3ed608eb0575891bc1da60dd30be9828cc13ca0ab30595837ac19161f730685824ac186637590f9c85fd41c3a0bed3496833e41b92092106c88f4e2ba37791b2f7585dfc468216fd0bb58dd445dc1791b854b820041722177f11a085dac11d60ed30be9824cc15660b2b0495824c4166217f50fe09f4341dc16a1b8426834dc6d4e0a6b04b583b4c2fa6176b04d58ac6a9837628325ce965cc152e581b04268a45ab0370801054e8344c83d67eeb069b96bac1506375104118386c12360d1b0b8d8af7c1da60dd30be9828cc1c56176b0bcd8396c54fe172b069982ecc2fea0d5d0549830841dc2087d04f283a4488960b53070e85c3283d75eeb3f75c34dcbed55eeb9f9c99b8c622e0daf06578a13c69ce2a212c5556bae18460e1b048d85c6c1da60dd3051987bcc1c56179b0b9582ecc2fea48a304008312457be0b81041087f0412620d9106e491d0cf3855f6bb739892faded7716b069b915acf6d5576b854e83b741bba0b0cbdb5d8dac14d60ed30bb588d04e2c67d6ab1b5db5aca3fa7d6b84fb83044db956d6b91a085bf411fa08eb160091f0a8ad70a97395687dccb0e217d3204c5c5ae973a5973064e8227411da0a97069b831241b92445d14f885ea418460ed306868c92294d70d3722355c9ae9f827a2aa935c368472ce6c6b0bdb836b4b4916c6b851283ab41b124e231c33829ca88d753cb3d219c4ac109a5e9d3fc1924ac115a6fab06d0955ccbc856fabaf95902acb35616f7073b94e5454ca5dab06dd87eec3eb60ddb0fa382d1c564240c2aed5c3a742e720b391a739b60c1b322d2d06be8f12ab35771ab188b93434195d71ab85248a13c195e28f53b85962ac2eb60adb0fad83b6c12760dbb053d831ec3f1217391a73837c42fe22d21065c820a41d6a0b651a24827d43dea2aa704c6831e2b1570c0105249b60c3f760ddb069d8f63a8157292b35ce8fce2be57080106248a544152e4d43125f8386c1236171b07698374c1466090b0bb587c2c1766592b05488250412620ad10668822e4ab020dc8ac95cf224669231d4a495d650c8c05712bb0959f0ac152d612ba301822b413ee0c110657832fc1b7e0e0506169dc2c94557a2ba7068a13c18aa66c2a515c37d413ea1fd5065a82ad44fc97c2b925f9940c1b42542b34fa827daa85709f73be5982b43df60dfb0fad8376c2eb6173b069d8c45ca3f246410ff799d0c3edd77cbb056836bccf971efb05fd87d6c2fb6175b0743821ec5e2d53cba3c583044aa9679cb35259b72eeb964e0d0bbf5d72e10aa0c55142799b0c2efd79cb91a0823f45812176b0fb5823ac15d60ed306e985f4c14660ab30b8585d2c1b560e1b045982f2c11561f7304958216c18660bf534fa9182c152e293133a59a32c3f8a0dc50fb795d2c3fdd68cb86249752c10020c490724825941322655d054a824c41af25272aba5d78f487e9674b840082154fa960c2904c8824c43f820b8106208ee24c1597d4b86249752e1b920ced06898d4c43e39554bab2588d042dfa08fd0bb5823ac1da617d30ba5829ac10b66e4abf25c7c74bc974229167a5b92e76ba339f04f1880faac976a4b0bbf832bc9f820e0523b95a92e3f5a177ea525c39ac12d60b6b06e985f4c1466173305c58252c14960acb34ae5912e1bca) (ReplayFast.packedGroup 6 0x74c2b6abdb25c952e6c572cab8215ce5027d9739cb5655ef4ae7e0130ab87f1cfb2e0b26b0abcd544ccae1f7d1f4882bac14660c33292b9845accaf31892f6390e52f4af0a65040c9895cfc02745704fb5495e6de22930b12bc200418920911058883ae2d8af170b294b87c2ae8af599735cb87df47d22176b0475833ac1da617d3041985d2c10b6098b2ce1834149e86234f05d882c8c51ce0849052a95302d72f31892f6397a52e72f0801062487cc419624d62becbd1484e28a370107438361c3eb60edb049d822ecb5c159978400831241cd217151aa887cc419624f430fab98704e28a370107438361c3eb60edb049d822ecba2d4a9786c582e2ca52f0ed306e985dac2f36091b1b685b25e3ee65a9d14a85d25e112a0825076282f14c62e4f17204b91c5c13de17772cfe831ba812f5e810fe385c9cba8a0b26a78bc215c3eae0cd73940975128e2f73170fbe8fa4417b22931308b5cc5e63125ec7247a58c5e11ee0e6f2cfe82fbaba2f08570fab9ca04978d75178ba58232c1da617d30bb58fa44b38d691786fa827d43faa733aa88bc98847d21611786f3957d4142d7e17a11385c7451223e90a70bc3764194a0b03073f9ab9c101a0a7f0400831241a267fe7300b837e4140a6817068882c441392176706e38349c2ed2476730115a05e113e0d7f062782d7cfe75601784339d99cd1cd7fe7858983734179a082d05cb8371cb5ce0df905fc85fe4192e0c17040b9149ccf9634e70fd6836ec17761f5b066d8211c3e8e1fdb051d839ecbdce0e930bc19b0ec3faa36bd0fa19280abdcf0b1305c99f8ec11860b831b5e8398c196a5ebaad73c227c924d6ae7bcb3837e41c0a0a0539b39b39c2f9a082d044b5b39eb1ce176905cb82f9c162e0dc7048b95f6ab1cf70e73473c227c1afe4166b873c200418920d13048883444162209c90bb38371c1a4e093123b3c2acc1da6088b0bcd8ae541525736786248344c18da0e6d055f83a5c155e17cd0bb48260c17222d651aa05e59ed8ce0dcd3b33835fc14fe0867044f9059e16be0c4f2bed5799e3f8e0df70bbb9789aeccf0bf90bfc82014182e08171a73836ec3f761f5b06ed87d1c168e2b2133c59030ad8cf089f31939ca9cf54e0d7f33539478ce74e76a72f539de9c10020c49068885c441b8e60231fcf8aa5aef4f0801054e95f6c16aa175533e383b4c14d62916b9d3c2004153a0d1306c08309c14ae179d062e8213ceef20a6b04b5835ac1da617d3041985e6c17d60b1b054987ff4d8a95ea784af85e9c146e446abb53c357c3f4e57dab353c2f342f9a08bebd53c5da4192a0dc705cb9249ae54f0c490689831b414da0e6d0727833fc177e0abf05e6836b4b14e1769074b5629e3e3a0a6b0735835ac1da60dd3041987cac2e560b1b219382abcee160df504fa82b541c6a0b0d05a682a0c18865a0cb193da49cea4d43278bfc8260c56026c992bb596832ea4f0dad045a933cc13e94527860b9449ccf964dc2b493c7eb4e4d54927858b82f9cfe755127840b8305cee16519b06fa5789e11ee08773f9d5389e1cfe5226bb13dd6ec127d562786008261c2f0e0cdb0bed87c1c17b63f5705965489e8d8e0a7f2a135089e16d259c71d8885c72d84f176904168cdbc3e395427844f9109ac84f082d2bfa5109eef8e177ebc13c5dac11d60aeb076985f4c14660ab30fb9830cc62bd5fc7b87a98a0c6de14fc7b0e19e40aef8f0d7f05af96f1acf8f0d130bcd8ad24ed855bc786278219ce78d4bc78b9291902e78f0d3731e354f1e16d20e88b1e3dea74d38d43c78539825cc1ae60ed30be9828cc2ed6179b068d82e6cde7559c785e99dfd2d38f76c70be6830bc3ff20bfd247a98a0cbd8f36f1054b5bb1e3ff208050ff35db1ee9c65e893363d028ca2c546c786ec82cdce98d5ac78402820b496594ac7a8f19180ae58f17cd30039478c890142c7a2409abecdad55cc7844a83254fdf63550ba63d478cc18d54c7a2639b6ec3e7d44c7865683ab415ed58c78ba79d6ec1a7d48c7ab0e99ecae18f0be73add87c5ac18f70fb0fda835fc2efe0a7f2ca390d1ca68e086704008227c928e098104db9751cfe75534786138295c928d4347875385f5c928d5d47866282294164a08570fab82da41d5a6d3b2f715651e16ce0cb724a3c227cd48e1769044a8d544ec8e0d1d05af82f9cfdf57647858b82f9cfdf6175f2c0394e52b48f234122415a91ebd127847062785d7cd88e0b5f38039d27492556c478756827dc114a097f05af82dfcafb57847862796a1c16be47873d2185d7cb00e09f6a023d180ce0fa4e2316049cc04162a0c9d2191822728f0f08fd0b7e88d04e716176b0fb5823ac15d60ed306e985f4c14660ab30b8585d2c1b560a6b045987dcc10b60c333f439f274198a175f34035fa1e13c6175f2343825fc2f2e09f7045295f6a8d0f6e4b34658a4c2b50f080d3ffd82d7ce00e08ad0baf9521c3efa09f7045282dfc12fe769aaa43c3124153a0d1325ce98a0cb2e60a9726dd96bac150658070bfb8203cafb60cc5139c9f01c1046375130499f81c10860ae50729835743e3a176b0fb5823b41a1a0ed306e9837241566174b04f98202c109670a3049882a5412b20ea91e2c5f81e10020c49068982a4cd1c6179b0fcd820841da60dd305c082acc18e60a41057883aa412617c07870d9fe8c1da60a0d0486834342ed6179b072d8fb7ab00f08a53403c2dfc12fe57dab803d120416be600791a08a244dad57ffb875682894aff60b5f357d9c272aff70c49054e9d70cdf860b9d042e927ec193a089d18f78bdbc1da63bd9053987c6c1d361fa906d487f8c152a0e8906428328a93f70d6b29d6820ccb8f60b1b04115fbee16e61f73067983b4c2fa60a33070d83a6c11d60a5b379d5abee14d6096b06b583b4c2fa608330bb585e6c13360b1b379d5d3ee18920d1305b985e6c1cb629f106e49912c152570fb86bf909eca4f65a7b044f9adec139e083f0f9f830fc17fe1fff375d919ecacf56b7ba9bd98dec1bfa0a3ea9bdc32b4147d637b851f87f34189e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f5333b85dac3ed608eb149882ff458be09fd07698374c2fa60a6b0bf58386c10d61f733e77c372416527e4ab677c31241c920b5f063382dfc149e175f064f903bc115a45cf2e5d836b4899d40efb3b783314f6de79cf0bbf9c9bc114a5394b3b7da5bcb6de7b6f84719debab6df79cf27139f9bcdade556f04ff9d89c1d5a0c1105fb5b5bee4de172f22d79b6baaadf0dd93137915be3f6e0ead06569d1bad2df546f3ce79389cf8de566f35379f9be17fe0ead2c639c9bc182217f6ab37c27fc1d5a0cad06129730417ed6a6fa93785dfce4df4dbb3363549be1bb2626fbf9d94decab757c6f8fdb83ab4195a0c253a37d330418ad546f847182cdc1cfe097f2837956ec147e5e0d0617541be3f6a6faf06ec923d49f5e62f6b7d7dfcec185d4faf8fbe9a922ef5f0b5f04bf8293c166e175f063382dfc1cfe0c9f36d7916bc185e0ca52ed7dfcecab756daf9e7b930bcc35e4c2f309794cba8b5f570d3be7923d42ed663cf0769838746ca961af8400831241a26612f069882cc463ee17a906688234416a23a551b2a8da7c3e3a6c27076985f4c1cd62e71056987ccc16e61ff3054587e2c2ed6179b0bc58292c1ba6405d05c082a4c2e66094b0ba095cbce9f66d2eab97c2a741a267f1304118308c133a0c530bee9a572a65f0c4906988c7dc2f52442f27175b4be10020a9d06898aefc1702570d06ae85d041dba09dd0fe18314c9495612f8559836cc1da6083314f88a7da9c5f0c49075485ea43e3a0e6b04b5835ac1ba617d3041987ecc12e60db3064482cc4b2120c70a617c312417521fa9117396222885f0c491e7b87c74152a0e6b06b5829941ba608330b99836cc8cba6a8305985df3e1bb27676abe7c209c18ae080f0bfb829dc15ee63892f33832949c4d63cf9f48893742ed608eb149883b4c2fa648fd1dae5973e185a6916a2e7c327cf39f5ecf2e5d9473c174e7acf3a675473e9c4e7acf20e7c30dc1cbe40ceaf67d828c15ce1fff0fdb82ffc13fe0c3f29a75eb3e18226ccf2e679923c3ffe1fb705ff827fc187e478eae67c33dcbe9d6ccf85739923c104d74cf86339389aa99f08050bf39e33a899f0c3720675e33e1a2e171705e38279c132e0d970bcb92d3a819f0d3f0b9f96d3abe9f080f062b85fdc17ee478eaba7c2cbc125e0d57071794d3ab69f093f25a75ad3e2ffa67b2a5a7d1e3c16be534fbea799ecc2ffa0c2ebea7dd38cc146544f26a7da53c147e72f7066287c94154a0d2537075a53e1b420c2f387a8fa449f8e0afd04fe87df42ed608eb076985f4c2e960a6b0fb98216cfc0247c3234e9ad243e4a0aa50692835dc16ee203f2ce18ed72a89f52270b9783684e1ea3e910bb5823ac15d64f81076985f4c14661f970559829ac3ee60c332486832728f1f0dd92f879623ca44e0da105af972ecab1e567b2bed83044198a50f92d638303aab1f648f1b9c9b23c11fa16fd300388d04991e176b0fb5823ac15d629312bed83b4c1ba617d305198de74198a0ab30b8585d2c1b560a6b045987dcc10b60c3323435b23e89024046a647dec44d9c6262132065923e144a7a4321639b62ab11f08e306529fc3c1606430f1a8b836b454c97f0f85af956eabe1f0df90bfc820143e2a590f047183294fa1e430f058b87c5ce726561d21498379a861f1fb5270b5f43e1b420b1722879ce4cc61a1f7d28fe92d428a1f0a3f2dfa9df6ab21f522706d082c5c3f2e410f396392b1a821f0dfd06e1940b46e716e0fa407837dc14ee0d77127382ddc2eee0857047b87f1c3ff2680f06f38cdbcecee580f1f4885dac11d666f7076985f4ce1fa3b5cac07d995cec05680f84168379a901f0c49068991fdcc7ee0c6d05368299c2e6e1f5f067f828bc3ff27e16a3fbc7c9c1dae0e1f05cf82f3c3ff2751715d358fde1afe0867376382004152e082d24fb82f5c160208810fe795b0c3ec2728ca4fbc200418924b2d04808252412ae5ee328eb913dc14e651172ab159bde2ed608eb076985f4c2e96085b2ce15cbde14fe0c2f317bc7fe41afe5e8936eb8313cf53a58b73e5b834dcfeed44f7842b87d848c920e7304b98374c2fa6173304d997a0afeef086705af831241a2649772c4e98a74f4860ed30be982bf42e960dab053587dcc1436085b362683724f2ee47432b8e87c74be5a0a92bcbbd99dcecee2a5f2b41525de152e7e01333b9d9dcbaae0e770f7b85bdcd0ee7a76bb3bd7f1cf04e3e90b33bcf08cff0655c2bd3bc3a7416260c2d045a9a45c3df60dfb0fad8376c120e1707074387d1c168e0e2d159092e1486c67e94b43bc2c4c3efa0e0304018dc0491ea5fc707438261c1b0e0b871b7885bdc3eb60cdb076d8376c15a60bd33fc187bec1d8e0c070f838331c160e0ed30be987bdc1c5a3e9f15908386c10b60c2d045a820d4e276082306119fa7486c61f830641825dc17260c05071885d9475a20a8d074687e4c1d4631cebe5bc7c9c1dae0e1f15d385d2c1da6176b1f489909c122d58b7841283b14178a6317204b93c5cde6e17772eeb831bade6f4e370fbe8dc0491ea0987066d823ecfc6e56372fe38dbc4115a0ad305e99fe0c1da617d329ea8386c10b60b770b7b87bdcfd3a0c2d04bb85f943ec608b52aea9ad0afc6f0a1706f3967f41c2d4e37b81b82a5cac6f46372fe39380a8c6f09fd1f4882f647846176b0fb5823ac15d64f8107698374c2fa60a33055985fac1c36640d043587dcc1866315f2f255c0de115a74c306bb82a5c9fae3e9111f896f5a9faf48f52fe38dbc42dee7f83256687bdab7af3e910bb582bac1da60a330559830cc62be72e0aeebc7eb4fb2d6dd786279d25ca6ae0b6938eb87c9c1dae0e1f15d38de44b13971d7869b9db5aa3af0a7304b983b4c2fa6176b0bcd8346c6da176d784338312416be25d1364b9b15cb13a629d3d2183b4c2fa60afd04fe8fa442f660a7306058392c2e960dab070d832cc1be6085b06ad87dac15d66c4d06e9828cc1b92080b054d830cca4ae33f135ab91d0c15296b57bd44891bc17da1f1ca9abc227cdaae08f70fd69755e603e) (ReplayFast.packedGroup 5 0x707f84bf95efc12aa09a705eb87f5c11be0bdf23c787f3aaf7f4b3f0baf906fc18ce08010624825fcc37e59bf0b9887cc411621f3704db8215cafb60cc5065294f1c878e17b6acdfd473c1cfe097f059b82dfcb11d61bf84ab95d3a837f0ba7041b9133abd7f1fb5265f982fcb97e52bf205f829dc3f9e0a0f04ab8249c179e48c6a95fc33a4144e0e8f06c7912fab97f0b5f06279ad3a997f0e4f0faf9f644d73e0df6a25fd9eccb9760cfd0f7e87c54a99e4581042b582fe155a09f6a05fc227c9e7e0aad041394cfa9e7f0b5f040096cfc19020dc70402972eab67f0c4f2e5d92cfe100a0ee72a6754cfe12fe0cad05569531c3f8e080f067b821dc11ee1777062b82fdc1bce0ca50402956eae27f175f2d1f85cc43e6e4e3f392f82384cebd4e3f86ec87d8419c20857041b82a94e5ed5a3fbbaf837643ec20ce11b7882b4c17a60c33076985f4c14660c0b0ba585fac1c36085b057599f7c1bae0db7061b8315cfc0277cf333b82a94457e3f1b18df838dacfbf0d7f052482c4c7d220823061187e0c190656df04b6835b416da176d054f824fc17ee7e013be7999dc1d7e17bf0616822d4159a78e30403820d43eb656270f7d8dc04cb9d56dfad6f8347c574e0cc5397b56b7e1d3a7e013be7999dc64a20a3f397b833143e4a0aa5073b87bdc1aee16f7343b822d4d5c21efb0fad83a1c108e0d83056e8246419ba1fd905b194a72eebf725f047094d7acebf0c4929af85cc41d921f37075b9e47c10ad535f8524987e415a60bd3061983b4c2fa60a33070d8216c15d6565f0fe48375c1b6e0d57122b99ecc194a7e9d1928822b47e727b9d1f8d5597e1afe245733d9839fc185e089f06529aaeae4bf5c5f06db85f7c167e430f06975717e2ebe0b37044f830bc194a4e17049f976baf0bf0c490b9b822dc19be1f7f057f85d2415923541053583b4c15a60b7330fc8dbc441024e17051756e7e14fe4b9eb5cfc2ab4cf654b9f840083124ea3e0c81054083844139217c705138229c1d4e0e6705b385d9c3ece0e010b808352411926023055983acc13660db305d983b4c1ba617d30419828cc3fe60dcb0fd585dac2f3617f304e582eac3fd60e0b06158266c1ad6171b358f8369c9e3e0ce727139a034b48e0c231928898246ace0c2514b753c7e11c64b1f06d68249c194a4e172dfa90922d63f245718a052c7e5f623e9111c08a5bc1b4e0cc5041282f141d8a4096ba8fc35fc189e651f844f834dca23d791f84ab82294fe765daf0471949eaa23f6cef05af9707c149e561f065282294a72a45ceab0fde87c93de726f0b975e87e154a4a1f33f7829da943f0c493f41837243ee60c2f0be998a72b83f0c6705bf8327c149e175f073f99fbcdfde45cf271394e548ade09093ff782ffcd3dd7fef86569ce24147d6fef847182cdc12fe5daf061759fbe1892570d3be7923d4ccee09fd0bb587dac11d6293107698374c2fa60ab3053585fac1c36086b0fb99f3bc166169efaed785cba93df0c4906ec95c34ef9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9e01074b85da4105a5b9f06d0907fb3c035e895b008371c2ed25b9f06d0937fb6c03c601048ba9805d8021fe6d300c37650c01c6018bb4b70030c037a9d790097ffcdffe0da1045696e7c8d3a0ee72fba7c80612fe1fad262ab00032403086d07338237c132e51e30bb4820b5b803651f06d0977fbd803097f044f976bb980308e30612828949c4e75bb282095f3bc8031fcd2f5f690061a3a5cc6e200c2a5c105a77cf328f89374d0c5980184bf820b42ebe651f377f83684101e5a3ee800c7e5c9c4e082d06d09947b8003097f0fda90c3ce5ed5fff8ffc99ffadfff5cbf05d38369c106e41ceb3ffc219c1a6e0c9f32e19f7fc174e173f0f8b9389c11c65dfebeffce9bcbc195dff84bf9c4fcca3d4dff864f9389c11c6097f054b82014105a5b9f20ff8313c10ce0b5f389f507fe14ce0e4f0faf9e17addff09092c7f837643ff20825062482d7cc53a7a431f4885f4c15d61f7304b58216cd89a0a3306e4830cc67e2651f23a195c74f72958ffbebf82d7c193e457f0456830bc194a5b7f04029947c1b420a4f0baf82dfc12fe0c672d1f56dfe149e097f21bf85c5ccef20b030f8b50dfe166e5d7ebebfc327cbd7d5d7f84bf85c5c3e2e179705e385f9c861d457f85279e5fe10ce0c49383f837643ff2175f323f989fc3e920857041297b8c14e60973076985f4c3f56176b0bcd825ac1a363e912761589fe12fe5ecf27e38238c104e080f062b82fdc9a9d647f84bf8269c17ae1fd7046f82f7c969d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe4010627bd204b73e0da12713a120411c60aa705eb8387c3ebe6eff047b7d2061d2e0de7048b8371cf2fe0ead7780b400309034e270471b3c059102c081074b907fcb73dc88184bf87d9c1b8e1fc706d396e7c861e1f610493702077e02179f2eff8245b7e03ef014c00826dd8c01ef0186f383b9cddfdcf018b9885f1c1bae08b7377f8315b2e030909059bb24049c4e0da128f18313de6020aa70faf97a24f53a651f058b7cc07c6021eff06739ea75a001e301e180ba4041d2dc301da8087f34105a373928208245c1dce0dc704cbb30054802c400da80e6404122e0ee706e38265d980270c73d4e8304588023166cc80c5da4b73de9018bb4820b4b73dc901847182a9416fe51e30627a480416be) (ReplayFast.packedGroup 0 0x193e0a4f063385d7c1afe970128f197a24f53a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 124, 128, 144, 193, 212, 215] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h124, h128, h144, h193, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107

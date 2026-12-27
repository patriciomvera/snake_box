import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 9329238147))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432583))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 48929945346069) (leaf 18143619768329))) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 130304007577741) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299797)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47833655336967)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120437257)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 44535388872717))) (.fork (leaf 59929625468997) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4325721)))) (.fork (.fork (leaf 4342105) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4456921) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb71e84be072d03a2c0eec0782478381e1ad93412611ffe5b854465012781ca60e8a075923ad81d776c9a1ee65b3242d203be81cde0401449923ffcb6d2881e0251039480ea00eb3475b81d78b6d68ad305b5816d80ec08e874657828dc09ec0bdeb231075245efd36787ff96cf0b6c88c1a2d930ff387ff96d340ff00e7603e7013d8b6485a9547d9a2f782fbe8ff64355216c816d40b6f065d83f7d1fae876c466f8146824574aaeb64e5b442d92813d8b61287dc476f22dacb5243ffa16dc05b62d9f01f680fb811b6b0eb53ca07ff5b2687ff817d00fa007fc07f9213d8b52adb2407db22dae954c3f3c1df45b2d43a801d7ad91c3ffcb6520ff303e75b23873783f4ad9343e9809ed6c261f9c04f6b5cd04f6077d03aa81f9e5b0f07e701005b52adb17420701d0017bf6c2a1ffe5b1303fd03e7ad8943f4ad84c2f7c1ffe57941f670fff039d01d600fe88feeb61357941cd75afe473983abc0f000f9a07cd83fa80fec5a9545ef96a507d941df00fd004006d78a10240e640734073b96a5517be0e6a6d3002f783a0c3f38b5d08e9a07b581ed8b52a8bdf07b7a2f7ac6bd6b950f920bdfb52b0400424c36aa1102c08cb0233023381d3e07516d4ab6adc1d0c85b604bd15da167268bde0befa362d0d908ebf46a92354d0d8c06c90659828fcaa78d538065b019701c8c0e262aa9a9ac91d2c8686068b0312caa020a2e132ca14390e9289af053ba235828d02f782fbe8ebf46a922dac196c5768466b010b8123eb3c544b581620b1b960ca0f945a966d4c01f18ad8485a42d4ca46d92fbe85b005b3814680d5487d869550faf8be511b583e49609eb4541f241cdf6a46b14e8cafb4890cafb211045a2d24232ac195e054002a105e891af486be465b032ec19e606860350832e80d540eaa2d3b21df088b485a40a9023f4d1cdc075403dd03f2eb39c3ffcb4d40ff203fd039d81d64078207cf01fd01f66d79442d258a984bd8dc98b4bc8732039a039cc0e780e7e03a0a39a916d65542aed10b966d2c22ebc1d6c0fb66bcf0ffbad2996955b0f1627aaf3087d4b13f0e9a074f83abc1d760ebf43a8a2dac0b1059172c6e15b7a2bbc1d501d540fcf07e5da4187d936429b211629eb3bc599d451581df02a40897b073716784b13cd3ca2c60216900f94093246393687d14940a4b029303e2d1966051a0517028c80ecc87aa43d0a80d46b3a4ef807bba2d281ef48c5b4e0f0fd3465983f48172cd4fe428d028b81464054602a4027c8b40288be2d01311612f46116f036301d911d9487040384838fcac7c54ed458b90db8689e85d22fb73c47b3ff59f72cfe966f1160e3b4a693c4c602cb683d1d1eb4d352557f4458489985e8c0d8c06d606eb0377c0e080709071f958f8b3d2ba61222baad685cb21d911d94d4ed6a772d13d18b60bce96a50ad3051b0146ac6942c181cdc59a3451581df02a40897b02c402c3cb34cd3ca2c60216900f9459cd43e2165b47b943f4d19660b964639366f908c0552c430882e981756552646c3814681b0c359d1dbd59ba028d03b78b2da3b4a122e59b707e3557b85cb231c93f4e57776c20a151809f00611061302e981756552645170361c1ecc86e20377530f83eb34f243f4f60d21ffe598c69e51647d0f0485881de7599b03be598f820023ffc101e0732039a039d90e78598869e516420a840d9170e5507542c8f83f3cb2980754077d01ee82a40897b03e503f481cdc07c92caa01df0b0ead86d2ca823f4d196659652cb6165b498a8cc86021701e3913e45523451f828ec1da48f5a45a7d1818fd3d8658899965a1122e359d980d59666ca754c5a602d527a9fca912d88b091330bd181b186b3a0e3f290423b4d169e0fca6ca71549d0a8c054804f9563e8569965411e1e8b6bada5589f42d258c682a502a2eb35410011ffe0b0607371650908140e8a074d03ac90b11649e1df407ba0a90225ec0b100b0f03be164e0b18cd3d00f8d05a403e483f4d196607ca2c9683f482a42cc064230091c6a9dc3f482a4288720fda955e5988d55ba08008816074f83aec1d7ed86c465981692b0341f24a79407ca2c8c21d601fd65908b2150eaab22b05b6043dd76887d736445a65a0fcfb21b152047e796420a50563762a40d27d2bf9589f87f7163687d943ffc146e58fb473981e001f3607f447f503fb81f64d6c345b315b047eb43ffcb1c68b9e073b81f000fa20ff705cb81fe10fb48bde0b9f2cb2c95420d66435a232d81976065a03360dcf10b5005882c6e07f083be0548117bc0e6e2c4ba16901fa5627e16be4f33aed10e73075783deec6ac3dacb04e3e2e1ffe07582bfc87f485cb23f4d19660b6b2c63a1760854a8ede6bb421c792048ce4e0f95609eb17c8ad3075503ffcb180d3671d65152047e95875873701d501df4589e475501f281f9e0fd3463923ffcb152864203fd232cc16d657686c4b83b79147e33936aa342a5ac539625ec5243ffc0fe8d8271fdf0fd347ff95e51af2c0b6b0ed907caad870fff07d9a3e381f6c0fb203a901f72c37561a87f5a588c0a9023f48b0ea8ad32c46b61dc0f955b0a1f1762021ffe06302c41a1ed80f7c87c42c3ab116816d75db21ffe587f43fd225eec3e561f4b0f4548212f654821fa68fd2244c22daec3ac2dac7e9d5b04a65a9062a6ce0f8e07db03ec80ef40e6a027b15b090b4961ae88b41d46b0cc3eba12e4086f028d11a4ea9f4116a22d41ee81fa6d68106598d970b0ac91f705a7825ecb0b25529428d55418515828eca6763d6e12f6584110089613914560a3e22a4b30803b2554a5b0789be44e6da28c8335007646904230fcabb2102c43630ed64874428fc9df6552942a3160e4402254ae1535565c8517028c81eb6aac569a907a483e501d52c18d3ca652755f4c780e0eaa2c03a32cc1f9e0e6f2c1323fb81f648b6bad870b96463936020aed856c06bb8218400c22061203ee210b8afe6922b1ba8a36190a340d87070581c78496a8c6b451d828f80ae40f6643d435a6d11ac08de05950fdb82d25793abff839ac1f6c07dc07d903ee9ad86d7d4a6f10fd36bf495fc0afee8feb07f703b5d0b6d5b0eafea85a4af0d576c07e795b01aed0887b1dbd093244a3839ec0e800e5642db021eebb3c100512648a372bea15f59110c088704a30251c1cf6074002c415d9d12f6042e1fdb952b854d41d10a6e30fd207e7d6c382d257878655832bc0a840a870bd1235e90d7c8d7e465b032ec197c0cf3069901aa80d3057bc03b001d081f74d79842d20de69ad1290861264d7a3425101d701d7c075245b595da1085c097b043d83a1dada254ae235d826d909b4ad7f03a423a5d34ce374603a5229b894c63a3aaf3c0e6b2bcc216907f5a5f2a12648b6b2bcc2251c1cf60740af29576c2bb7568b856982dbcaa8b5da2af0cd330091591168af0e0fd345b582d9c0b600faf43ec2146abbec28debbdd5e04af000edf5bcd216dab434dc70be554f2898b08a367493442318729118a6320319d42f0268948390fcb2bb834f280f740fd347e9032cea9dd5b0daed01f721fd60feead870fff03df21f040f895b2e1fa456c407b9818e11ffe573945cf817400c1c0c1e060f81cf81cfe0eba03af03e1c1fe6897b29f681ff91966553c03b7214689e604f2903f92c3641fb4c89845eb8ce7514760a3e081621ec91e9e86c6047f823781bf444380575a1245158c0cd648208b3687e703ffcadac8cab032b032b8195e0a7b02a001508150c0a870bd1235e91af686be465b0197019760cd60679833f80d0c06a1035b03458197406aa2b8c21cc81cce074e2b6587be820025481ade00eaa2b84225fc09820e5a0787b54f00ec2897b1b2033cc0147653c01dfd097b03e4839b81fa68400424c35bc51196046604670394caa76b7f5051d828f81d0c8e9643a4ab7c1123e8a1a59e58ccc830d439beb39415300a94077c2b72a23281ca407502b6425f7c899604f80e9107c9073794f7013e456dc2b612ce7475fd3ca4949c3a1a08008498443f811040e6c9ff31cb704f60737839b82a408eaaad9f561718745622ab6581df00f920754ad7d0e9a077703daeb61c3ffc1d66d1004ffc876082c4152087e581eeab6042f7a94a55a2c2a42569147d7214689e66097b279b93c8d1fa697df465994bf00d548d57465d8198019be0cbf09158c3a0ad4acf2927980ce7514760a3ead434f29279801f79aa443efaad3ad52207af358547a5c1eb9ac2a3d2a080084986a14914117926067a467ba1970197c0d0ea5b7097b07d72c7909e6e0fd3679a0ed38657d68185ef0fd38bd1353fda6341afaad0811b6884b0b0a08db010e2780c32ac0a8005420bd1235e90d7c8cb6065d833cc0d0c06a1065d01aa81fa68fcf07e905f7cacb4b0e822658d34c5afe565e136d09325f5a217291c348d87036c10de88108408602522ffad170e44ba6ac41a670e88025eea965594112f6201116c88d348136c9a291ab1154b134ce74421ffe097b244c216b9ac888a3f051f115250ec8c6bb5b9c8b5f84d95117508028b9642a902a98a79e3b3e172c8c7242e5238691c368d8706c501b600dfc0721072701b700e020e2e072582bbc84e05332057f21601190e8abe045f043a11764d2b05a9c01710c46428ec147c0e9743a5358542fbe4a5f635d833d92f440cbb6caf0cbf4ce99fa786a92354d0d548d57465b0197019760660066b019c819e606a1068b0337c197f5586093086386af121488148c0a470398839980e980e9b03bb01ed01efc07c2063b83db912f655e94515828fc14760a3e0765a3d4d0f40d25504391116916a750fea854d25529e6911691eec8b4f2a1c0ecb83be039b8ab908a2b03e4957441cde051a04bd94f04abac075288c10bdf2212a3aa8558ad4381da70e7f03af03edd12f653c103f934f340a3455b51fb506386acf22e7c1836060e060f839fc1d74075e07dba25ecab6853c103f9345a0a79a445a47ed22d3ca8701dba09308a3f051d828f80edc87b247a7b45a010e450a2222d342150cb48cba465b032ec19ac0686066f848ac9500d53fa10907c9031c355fd17d405f605f7039e80eb40eb705cb81f6912f60bdf272ea35991ace86b4465b019701976065a067f834cc19ec201104db2136994d4552c4e222118258343eb917be07542aba90e1aa1c14f0555fc2d3ca97c8a3b28c08f5a82bc0dc713f4e20112a57039bc1d54097b2ab3140701da6d4be451d828f895483d6e147e54382a7d34f0409f0ab060800849847ff8deb9a630091f447d011f811fe093f440ba2d5d16ee0a5289ef0401449922b9818de871e43902361c0d920d8606d78ce4d08d008d286fd33d91b0d0e6f0a9021ee80b113ccea95c2a6a3a21046c4c11363d1be45521851fb74eaa12218c00fd154b218e4b39359dc236191b16a6b246c381b1818ae071e07230a290643c1df00f9204f607b981f281df5548e181c0714038f2817aa7f44e4a95597df824c34f6c10de363d022e222dd6fd2550e4befa35490d548cb6065d8331819ac0cdf278ca416c129cddfa080084985cdb07ed491388cf3433d233dd196c065c065f0331c19b54d5a172cc58e18e505427af90ad32a31153b01cdc54ef6a79b4f04226654f15ace82f5e77f42f7c558b22622058b64287e75208a8b10b0f9e371aee97ef0b1a2a1c15318a9ae8e7703ad03b6917be489845a781fc110e453c10899840b10d8c0dd606ef81c100e120e3fa1c90e6e0769a21c80ea80bdf244c3531d169e53c1081621b181c7e352a6a3a8fad00a354062a9892262085d530e1da68b4f1f950e6e2a5e22f7c91308ed345a7949c47e5440b10d8c0d8b0369037581bbe0704070701c240e240e3f2a2c3519ca94e3b4e988c97a246bd21af9196c0cbb0679c4ec85a782f7ca920b52a6a3a95274a8f40f5a4753028be8c0c100586f405ca604213cf81c36881f46c5021380e020e4b2a1ba31aa63dc24c9172c8c7242c6151ed86f405ca665ca38691874061e06c382ec90db00721072701291a7848c8742e2014e8898c3ef93f4e53c907e521d50245751c6172c8c5b1a27b50fa63541468a0385018426d226d90a144afb4bd1235e92e71477a0eb40eda45a782f7ca1c81fc2160c0b07081621b181b1606d20389038fc1cdc545705efc898856d1514d122e359d981952086a280fad07ddc3b4d169e0fca4200a912d86f44f3e02e5302101c36881f46c5021380e020e4b2a1bad4e263dd401820042f3818740c3f10b025be90a70d40e122f4f0e08028c724874331a96b3690ad055f031580b048c87441994f150a5ca8dea4e21ef21a368d1e465b032ec0cb5159aa8288efa07e9b506ea0ec1001081253ca1cd507c929e50fae8569913ad6a2c102c4363037e81c551b1a1df4077c29fa94fe0a80087b407cf81f481f5487c64657817b809ec54051b2b0ece85ab14d5da6b08b0722190f8f87e9a32bca7940e6a027b028d8236d4f2e98ab2262153c0f8e69e50fab856994faca7c853ec29f734fb55f9a1caa5f9a3b7e195f3cde5f9a3b3a122e53e707d581622528c32bc1cdc53e24200b4f845cb41f269ef41548154c35162f0724eb05ef4f3582bc530ba99725f7d1aa486aa46aba32d81976066003330337c197ef2126eaa3e3e1f1cb5168ae90bdf05a5457aa62ac57a8569d3bf8338ad3390cc00d7f2f4509324255047a82da4efb82d24f1682cb5271a0628eea8318032bc0bdc077c031c23ffca72a8c1a060d818380c7c0c7e039f039fc1d74075e078703e1c1f4e07f603fe017300c74063c07f9b4e640edc897a29cd911690b484cbb55d0b4d989bce04f69bf309ee05855364851b82d58813e097b91310fff29bea17d01cee0e7a03ad03adc0f0807c003e883fa81fee07f869c314de476d425e808b4445a42d20ad919974d36626f3813da6fdd4de41ffe07e647e5d378822d4f2287d72e0d80f7404f60769a39bc1d554dc222e4231a1fa40e6e03e514da01df40fcf244c34d9a65ac169008b50ff2200ccdee989b535c0318a35cd1aeca0b5465b032ec10d539860b480b5615d0b3bec3b7549f078d42d59babd3c651266094e278d471c85cb2316c121c53481ace824b99dfc8daa5372a2f399dd42e591b0c86c4536f2361c1b1405d206d501c781bbc51e0424b2282951ad3fb1a66e1fea42ab4aa19a830183117ee10a865509ba1861d0a8de8f04161012e53c2a0b091c7aa64405a8232e1192481b806344633adcf10c4c0cf3465b22438915a16a00cdc8cb606b9818d118ce862642e50cbb065d30e882002126111b6046c040ba24fd09a41fec44fd84d88200a289d144c885713575300298294c0d196652c0454b4f32839903dae97c54b041f540741a5f10eee03c014bf0a5823c3e196652c0678722a5a52654b740f7452ef4515828d8a5e28cb3a5c124eb44bd3a70a95c14ba5152c52c0296083fbe97254b80a5820fef076fa25e86f268bd7244c313265364e11c6f3086c69e1d051a03dd52d1866d0247d08fc08fa040ba24fd131e0a5202a22285828054ae0a5868a961e07a1b181b160dfa0389038fc629c376945eb83f4d195f4aa2a5800fd34657d2b182e5238690e1c8d870363036180e200dfa7f450cab054d832cca5620fef1bc9a2f5e791c2f7a954424c9871284a45d22822e825641699872c9035872c2f787fdc3f2c0f92077c0200a2e59a5328552055301ed8174e05d604bd830382058cc639a0d0a3603dd03be8a5060eaaa51905aa2324903700800b0e822798fe38a514205e1cdc097b9e6b464244b7812d82456bdc30337232d88e9c3aaa799d49fd0b6c05b10fb1076845af8ed682db0ed383be01f241cdc445a458513c208db607540ba6042809e413c5e0c60075428c021b181b660dba06e50373c1bd6070e0717839180e4c072828f621c791c7c872046c3836280d920d860370037680e0c0daf292a22f7c7d742f7c7b7439b80f7404f6075503eb91ee607c9244c23f380c70d212460d81838183e42a603b7221c816a6051a07ed34878a37e093245cb231c9190ea0ba45c38de25094885fa064b948c1178e060025074ded86070301913e4045002a7212b108f008f204cf03d3d139c89bb453701ec9a12650a203062dc7e842c31c9a40a366405c7b37b5170c3789610d0321d192e0bff02674a0ea907210b810e426f01da70c726901b0a98a40e0c87461d0d410769c31c90c82be5618e48c3a41e90b0f17cab0a9848621fb50499347b40948a0f611fe217e8a03809b668f78d3480ba29a2904c7074406a1c153a1aa4a5d80d550b8741750e6e075503dcc1f5c87ba05ef813d81f9c07e803e492261161f474618dea9d6a30b0d7a46bda1af9196c065c065d833cc19e406aa04db2136934524f21134d0b964639243853f4e201128c4031b90c6c8bbf28c2a2f38179451be0769a2d4c0fc88c3a0643a2e1905d431c9122e519d07ada2438a3680c87461d946c914641e92170c053822630932463921928192c0c3b05c7a1e91170e352402523467813760f335dc6330102f44af754bd0022fc13a43c7a09f1194218e48a2e235d85e889e1acc462643130146b3a8877045f83ccd1e3c8d865b8da297c1b0e064a061d836fc133d3d1e18b60f5b4517518185cb230381764a3df17cd46bb9ff10d8b036b037581bb60ddf0382038380e120712071f813d8172cd13045eb8d4a818dc8c6f43160316c184e0bb2461f0d428a2ce8bdf1f6f1d6f0200a24c9a2a484680469039481d36075243ab23a5d0e94c37e0c4f214581d0e8d5745a9823780cc0350c7f130bdf07b7839a81edc0faf43d623d190a2c51350befa35490d548cb6065d833580d0c0cdf289f01da16b3b3bfa093088de09158247d11f4047e049faa52414a4281e085c4efe03b425f7d206ec3a21cdc50fc42171446c1ede07c607db81f681edc0752244c23ffc161e446003eb331513f4e17a25874035e939022d6e0f924ed103f4012610c70a011443902198196e865c0335034580d7051002880a1484148c0a47049d831ec1d96cf3f024103d4d145c0c520a1d1fa721c304014499211a0125e3a1e0802893245cb3439508d008d2023503a6c0ea00eb703af01d4986fc0e87428d1439c0eacb52a66b602ec90c593bfe16a63d7c6cbf4fa6a1c707c09f8f0b0f03dd13f1c0f924898521881005172c86384639341a11836060e060f831f81f6e876e45a983f696a54d07904fb81ec988720f3b4e22942c09bda8c3f27a1043a10c6c85e1062b0d3590a108c874545023cc0e4287224723a207d1b0e0d8a06c781bd01ba40e3206e59315d079d29f01e9ed0932851026d909b4d085432d232d819ac068606b3018310bf52a6a08008cf3433d233dd196c065c065f019680cdc068a06870336824564a806539b50b853d82a1ca10850854679a19e919ee8cb6032e032f80cdc068a06870336a83d5109020041969196e8cba465b0197019760cd603430345819be1c6e9501040146392d57918b64443424482a280a700636440fa30e8187e16fa4643b37b508a00478880504004200a2e59a030850a062d8d13d888684890637218d9179c081f420803dcc3f6a0817680e026d909b4909a042594128a09cd03c6825cc8683eb23c6d54d4898e85970c72426f027c8a078079865c78ffd114dc0b1704fb2141086dc0c3b22048c87a810a32d819dc068603480349c0d5c0d662790a7fa90d548d5645dd832ec197c04cc435f0342c09f817a211ea08581182e860c5b148d43c5ef02ffa1aa40d7a2790a5e886cb83eee19e68cb606bd05e8a7fa410010930863867efa3d6d8d764ff8429102918148e0c7707b723b2d16a60f765a95329f00f40bc932282233cd0cf48cb6032e01a281a1c0d6e27342236c1234081742690a1a8fda85e889fe84fec1f5d0cf3467b232d819760d52035a01831205a3eee080089b6426d2d34909a40d5246a9a205d196c065c04170349c0d24427a1ee61fb527e901eb11e2ccc074bd1235e90d7c8cb6065d833cc0d5469a28d7617a227e70d65078f433cd19ec8cb6065d835480d6837f81e3d05ce03ed23b699cbac898428d02d4c1acc86b443f6232d81976352a432d033d8136c84da67d901ec19f5635940f2504016221a1224971e081f43ce210408cec10010f60ca7c026908fc87a741001122e4f8842e701f000fb4ce5d677d93cfc1acc86b443d8232d819760a2e032d033d8136c84da5aca0134009a41d1003c92d6740f38881757ba9302c131e3d3a0f9204015ace824b9125eb077047b82438090c08d6058b8207d86dc04100475820cc53080b0f03dd1226198a8a6d567a221958195c0a7b02a001b610db48d8706c7836780dcc06f406e593d189ebc89f2052f880e50a9ca89c08c30498431c33d5d148e0f53478ba7469002c18e10c808d7a46bf332098d760cb6065f013a81e7e8f1647ad233f80cfc098b02ff243684f909d3831c2306d71ec31c95924321e172c8c3b02974a7984874443849921c850e488d870364838681b6c5bfa17bc0a362525c8988659b7f584bdb1e49bcc21b19e07c44cc98ceb7510363037e80e2431467723102c43630362c1bf407121ba8b3b0a536489882f74c7ca565840086a92355d196c0660065fc703a3314f0e821133eb820033c4824c51631bfc431b918deb5411a9c1aee849fa226d12b6082767d73c0f205907ba07e58418a62a47e9c236919f60cdc8cdf465b032ec1acc06aa120d37f8a36a31a1a383417985a34b248560034e16a830b1a073701eea77b423b8187e9ee61f9e4df124521399917be4ed82774228ac9dd8077c9bf30b9e03ad03fe99bf522626caccedd03f4137e50800897e04bf813000eec0f0f451b40c085cf01d681ff4c8984657cdfb8318028fc693cb6c2276822e780eb425399cbb04006749225f812fe04c003bb03c2c100e0438058783bd96e4a856c275213af514640a2e0773b3814775503006e4caf751b5e033cd0cf48cf6670f032d80cb80cbb0497a34b81af40cc706998352c0d6808d6047705e881dceaf85430622949332c3ffc0b2c2c92263322d691b548dab4350a35191b0e0d8a065b032ec0db00e4b06bd01ad02f453982913087e803aa01261172c863847ff830384022886e032d232e9196c0cbb066901a180d4206b6035f02d690b2c4e09262aa32b80a8017a24523824dc08e24e6803d0223b84cbe8c3f0497acf811b5cce5b42f00363c17960e2b17cd33cb030d2eb083be138050c600a3f272e349e832d4c518306217e86f12cfaa733a18e217bf39521b548daf46c381b240e2007210390353fa44c23f380fd00f73272701d5271b43ffc0b2c2c92263322d691b5686d64350a35191b1406c6065b032ec1c960d5206bd01ad02f4437f808548183121c28f1e4e88367a87ff938290a8417a24fda835e91af686be635d832d80cb80cbb06798349c0d420cf20355026d909b49a2905ad226990ba28ac79593093246d5236ad0dac8d8706c501b180db00e0706cd012910b18309c13be3382d08ec4c5c20430846e5cccbdddbae5315114640a2e07ada1e9111dc265f4497a315e6cdd37e50eb40ffa4657817b891308a3698a90caf98a9063845ef932d591308c7e075d01ff9146d32da9bb0cde748032d908723418e118360638460f83d3d6b303c9e9bb40c725acea36191b16913346c381b18117e0db706d9839189962321e170c29d46b3b4dca478303c2c1dfccdd14659828fe6df43c3d195e05ee05a70fb7c1deccd3f9a814dc5454b828fc9b404dc29ae34dc026cf336fc0ffcccbb9b214da04659935006b3a887706c321b111b168d8e46c3836280d8c0d8f06d5037bc1c160e1a038a01c781b8c0dd206ef038c81c740db306e50391820588dd70705011800b1935c21ff4ccba9b214d9c4659cd2aa6a04d8f8639236a91b568d8706c50381c0e42070602c60321d187416520bdd22626b3a887706c321b111b168d8e46c3836280d8c0d8f06d5037bc1c160e1a038a01c781b8c0dd206ef038c81c740db306e50391820588dd70705011800b184d7005efccb5a6b4a12509ad80560164f0b96430f0b544595424c9172c8c0e21bf223a809488b8f5bae2de35096824de02e2030e81376060614eb02c990bc009324607021dc10e60be602b0031b918de8c5f461f827d89a82437e447501291171e85ca453791af512ce046004f309ab824a0b2782bc4d1a8200334c09a54897e04bf81dd81ddc0f06078583bf91e1ec8a442f702d38085cdc8a0fa40f9747d5217b8169c0a3660e34d2803dd48a48217134710a420e9a03e003e1c1ef48f8b42f702d3887f89198742511b6265e4898a67d22f5c9a2c8bdf99bf0401449933441110c044405efccf787e781005172ccd0442a902a980f6c0f9b268302f7c7c7416182fc02b9e17be4cfd267f23ec9708e0bde1fdf4cf31f5d077a633f821edbcbc39b81f960e6f99e90e6b455b01618883c1eea674c16180b948e1a43872361c0d8c0d860388037e86726ddb208028b9666689335c99be4cd842a902a981f1c887b8e3b0b964639218400c2407dc5bc0a161a630c3bea666c2e5918e48bef05f903ed90b0cfe8615a60fcf03be01f2666342c3c88b0ccb803630fad10dac054a674b0fd203e503be89130ccbf265d932ea65ac28fc161e4cb8693d30801fa7307b0ffd30791ff5378221d10b0f101ab59d8657cc52822d11169990e842e99590932505d22e1c09488530866124f807b983f3c0ea844c907e9a2d381df40ed35acea362d0d8c4c9a428f11160489607a46622c547863923f2920588b0602300117821c2cc860fda931181e3c8f335343a190414be216448088d439988a1e921df532168db7319649f00fcf2264cc5586bd21af98d760cb6065d90aa0795c2d5a212c2e5918e48c0e038201c241c540e3f063722efc17cc8baa02f302d19168e8b1745c3030e8b90c18d91c7e86c603873d6d934ab0779008cc0782d546528363038a82f94fe3c3834dfd408b40fae660bc45a8200a24c91b0c06d867651750483f0b964607477983aa12e601ee607e8989f0cdf0ba646a387d723f3a625432cc914a48a45a3d4baa260ea18c0986c3b4e89d4ee328d763c931a9201831182ec5044679a33dd95428cb6065f035480d600d770854b648a61522c3c2266102c436301b587d68854802a50e984125eb3a45a3d244b26028d9591474051e07dda7e9c402207a447adad4900c188bf797214c064583130390a90054a0769a80d4693c244b481621b180fc886d605a50e9847e543b4d8a9443f36cad0a5a1a712d28c18acd32a6a9cd88698009a57485b0804413e43a7f1e3d4bf6485b080441da6c4ea1dc603f4d1f768a3f60094bf41dad0fd365f98ed385a5076a851f8d9595eea43f34870a7e9c1e66a011153503c799792c4e325f021b598e1606c603d2310b96a4892da0802892e4497a23b808ec07a45a920305d180e442e43630362c6d46a4b0040fa1b611b648d8706c5038681ba40e1717bea0d98200a31c9974087e4436302d281b1606d2036b01c100e120e3f07e5224b9125e8b17164909d084daac36e047b21e910db08c87441b820cc6a480d87052f818310dccd4ca152e0cb325d18d3691dbe859624522d1a85a901f9191483b4e12648db306e50374c0e1c0e3317bd04a48453046183f40ffd497260fae45ab0fd38318032cc1ee72e3a9543141214dd10d2962e8b0607e703eb916a60b4f25c28912d22670b06367844d225bf229fc12de122b5a8f1a4aa5a3a2ecc6aa08cbb067d834780d7c4b64026d233cd196c4b2207ada2e591476244b4bd186890172c97a3081632d85176486c605e7038fc6374267c09a0244b45cb25e8c2266102c45d921b181bac0ddf038201c241c7e0f5b451d831681f9484016221a12200912081f444f88f910a8c054810b0213f0ffe41001964884d0026891060954205d144db305ad5292082b1ab28247d11ee244b481632ca50d8c0dd606ef81c100e120e3f07e53110c0c580f3f478b21eb994f831ba205886c6259292c8c78b4d13c7e552a8426d427ca219418e109a00a6602a232c640c80a1434302048c8304c408014ac7f7e1f5c8b5305a792c1d65963b140915a19b919be9fe9465b032ec19e606aa026d32b682e8c3f3a57f41001883c119d43c9220b8082809f222192616a564026d909b4bb14256ab2b680ba28d5246a9a32d80cb80cd606770346c0d200d2706b301a480d62060c657412b7056f410010c70882e040ba156982d6042402ff03029123e84cc464fb76282002212c56541001176e0bbb026486bc5baa410016a260c1752a10359989a40cb6033c03548134c85d1442582eec56f433cd19ec8cf7433e232d819760cbe0330019b819ce069106a901ac01af40d1e035a033680d2c060c460ba42a408008498431c32a8518148bb6064f8327815bc854445652211c1094091f44af939384db2136909a4a5c619e68cf6465b032ec1aa406b40b9f05d182002126194e086c606eb0376c1c7e352a6538929f00f6489f707a7a134894ee0817465ba32e90cb80cbb068b0337c24564a80448d011b15644247d0a0488fa0529105f85cb230fc14b410e842f0b4d684c50263c1e9e8c3f4e0904d2023f26598537355e86d9839180e4c378941750ad32525ca658200228f814760f4e5b9707b0888881622530c29682218e1ca1fa6b7f594b934d318740b5fc79fc9aa90d8c0d8b06fd01c48628c33b00769a1f91772205a61f95102c43630de607e9c3ab90b4c3aae0d8cde620c6004f607e701fa00ea84a10454b82a68200c8721472321c911b0e06c60364836781b540d8b06db12865160c0f730200a24c986b2477d02322231d77c28fbb4769b1348929805a824ad12571196c0d7324b1a355d0cc00cbf1874026d909b4c16b4264910600820246c1e3d4a1602c410d647ddc16201ee6477d1df0a3b4d89a4ee329392058894130932431102e3d0a128b87295949fc42d4016a81ee607e447e5240b17f061133036303eed0dac0dfa932349e3458d040b17f0606c606c581b581bf40fbb47b9922981da6c99464ceb26441f94c4a263668313c09a0054a054781e91919c49a48ab148c81e8e83eed93bcb36d1bf50638463923dcc0fc88ed35e038f0d577aa48ca4799a15280a3c45475b1b890bc0f4885c959f422e18189c2fe6190f0b062468215e092288b1a081621b181b1606d606fd03dcc9322499224ceb26510a1404d007e523b4d230446cd225121e910a940a8f2467126908ab0865a465ba1979196c065c065f035cc1a2c0d0b93390cf3467b232d819760d52035a040b50094c3c0799d265109a00a660627886410c648a1b427f09f38769b151e251416a07e5410010930863842cb0c3c01e66c92362691253092b4495c465b033580d180d1b0699035cc92c68d5343552355d0cb80cbb0330019a819be0d2f065f848ac15dc30e820b5a26d92134098f041581318105c0414048fa2419126610c542962323c0c9015f289968cb7465d21970197606b8035f4952832d0354a265c33cd19ee8cb6065f035481ade0d7a06bb840b40c129088430204a8818a618ca0c7084d005330d3bc245649334679a19e919ec8cb6032e032ec0cb40d5206bd01b041a3c30e80816815110c12860403202f49014ae77e2432084da5874212380cb48cb7432f232d80cb80cbe068d834581a1605445877227e84f9c3ffc1da685ac646531b340d428d4742a502a3c8a8e87a4465b032f80cb40cf78ab10f730bf0044cc9134489943f223b4d9194854a0547814788a8e87a45211030bc91c648e4465b019680d140d7a247ba19e919ee865c065f01b041a8e0d7791b7063846393156069a48f33520281725170c0c87432201901189c0534031931a1c0d74865c14a483569e7bc1ab1e7c435490d548cb6065d81a841ae606c0035f018e11ffe489942cb016b11da6c8ca428f1151d0f48c54c5f3148cb5fc18fbb8264030b822f6864291903eee0802bbac1265040145cb240b16f2691330bd181b181bf4070403848fad1162e054a224f8c35d915c0bb2501e22f2c0bcc055c05a32207d121e042921c485ca8200a2e59177c05e002ba21598103e889f6f010f733f4f0a9769af0a97080321c851c8c872446c381b180d92dc7a4d2cc697136d05aa0fc92d040fc9457a465582a38152e0a9a0803232cc0cb007214391239190e488d8706c501b180d920d9e06d5037dc0e280dde06c581c481b6c47e045831208d13dc0b0a242e9161c0ea80fd347e703be8146c07e82438a3dce344c3dcc8c9240dc2433121a94e1a376a9061076844b9100e07a5f1a46904a8917164909c346d46376a235ab1050762c1e92085c46c6077d010010930c84f446581198093c075a075d03afd8d9247bf1d0d484603ff03fe81f14475a448b825c849d644238c71483e051b120c51f6eabb659c981db912e519722e7c87da46b321ad167260cb6065d83b69146c065a0336033d812e4dcf2905c3eba0f58c6be1e8d0498431c2ce4c146c48254291029181d9689728cd30ed344b94693a410b116a36341d5009ec0932640723bbc1e1c0788622d01de97f2a0ee663c581191118e8a3623c4a5dc1125c84aa48df47f7421712014900e445a1ba89200c7dd511686ea23ede88b437510fb5445a1ba88d6741edc0768451b0fe5981b846492279914c48fe41eb20fd011115e0c03b4d146f1f8a8fd8922b433727fa5196c0d738d8f0b96632e024996e788c67447b8312c145489a71801440a87b991255df0c18e18f808c1b0307018f818fc0eba078703e9c0b98063a03ff218c51ae68cb6032d019b88f86445a222a03edd6ea2477d02c4090580edc8f3b4915827ae32e427b82e981fff8d6707548f7d09728cc9063863d2a2fa817d60c7f03c201f441ff4860846b321ad1196c0cbb032d019b80cd80cf6022d111680fb4b75123be83b69146e04f6788504f623bc03dcc8f3ec45a1a8b46c6a3c421e2188b4077a42c40fe541dcc90b60859882148f160a361b901192478843a491e9681d890efca44d0ee9087b051b112543b151e056ea2442507dd2d6740ed0a4eb8d1b477c448b911688e748588792d0ed347e9a28de346c2f28605d1d911dde0f6a07c531dbc1d968972051b91a3e33651da0125eac921bb50da8c8dbe08d65f15042e19c983db9146cd97e8e84471723ac21f288e8c4753239111d698e3e0a368dc30edf59c98fba83e511d188ea88ad38e79473a5b2811a188dda174c2381b1b8d196c0d2a46a9032ec0d68060c63820fd384b90146874a044238c73042e236a91cb010de472f239d2e4c08d10e8ce0ef4076847dd2b2484e1a376a1b5181eb11e8c8faf428b3c8b8850297554c603f4e08028b9642a902a980f908fab638e83e392140a6304bab077a5c7181e217260e84a8dab1c5e0b0c5e0e0800865a0665019b88c98205e3f4e470d454385e891af48d7f465b019800ccc06716e99467d5a67174c8499236a91b0e06d8221784a482a0828ba380c96382e8c19981a4f1b8e0800b89a1b382d9408dc68d27469521a59196c0cbb0330019e01aa406b4033e018310ba28bb704d9a21184d3419b919be8671465b032ec0cc00d2706b301aa81afe63c60ae2c6a60ae1365f1e1b0fba828c028cc1ea6901e0f41065a465fa32d80cc00d6606abb7f88fd39fff88cc010e0736c174c1b2fad8f46fe85e8a0a3c44a20497af33449743a7c67261d465e8a18d208028b96460701548154c0ba702eb0fe5c7c751051d8b4121014de144a1af486be465b032ec19e60cba8ca707ae5e8f0f5e86b9a1ae91aec8cb6032e032ec0cb4066e06af033380d68374c1bd2c6948200211718ca822de199c0cdf06af81ac80d68045c445ba42186e9837cc05ff030283054100108b8b9f2116f0bfe0c1944231fd6c638986931774493c346d748f19de81b8210a23248dd85e2150370fffca24c7d74c07820041969197e8cb603300349c1acc0d5731df077a42c30ef78fd3919e1196c06661a67374c8337458f868da34791a3e8cb6065d832f80cb4066c0667824998cd0249e09308638452320049d830544820021171116e88272ce90a37232484918363038fc18de8c6e461f030ecc14435cd1aee86bc465b032f80cc0065a067bba518415368c835534d286578f01dd24c29b81454854e488186ee824c224fd11167eda19ac8cdb465b019800d78063451e8a243824c2249d124c88da023e024fd0cdc8cb60a2505d1a2d2c614824c216108b4a4614601d06cf08800892663100467582d60cbb0d2501990199c462261372f73011b4093f444d8256c45b410018b7315ee0800849844158209c11ae09b64ff4824fd19ec895b065d8333845b410018be08cd6466ba19b119b48cb6032e032ec197c065a0665019e01aa406b00663833bc199c0cf71a69826d909b4c5d218d5810010c709a6e040ba1331108c0bb7045b2182511368c0a464f9fc682002249d124cc5dd432d232dd19748cb6032e032ec19e60cf2066f826d909b4c5cc441581090393c269a0800b73c4679a33d9196c0cbb0337033388b98c5b90237457b82002126108480817420a0dc8c45b41001093089274493316d1196c065a1e21219e919ec865c065d8334c199c45b9049fa239912b60827116d0400424c2253811ae1674116d0400424c2199819a40cf31e21226d909b48cb74415810900cb808e64665824ccff0c10010930b7ae22c111654124e892642360236c7b8608174851a196912b604ae065b1fc5866b23369196c0cbe032d033dd6c047e75ba6430f81876d4d21acc8d6b465b019800cd0de9608028b9642a902a980ae83e3a131609b64ff4833cd196c1a6e032d369d9ee18817822d111681df4075403f401f2a2b9c21ecbc1d13d91456054a054783eb90b10453007e703dcc8a8c04f622b2221ec769c354819ecd34a4d5486c606c59151d48e4c0dc220a03b4d0a3c07a462ac0c3bc799c1001080284ea026808641131e098b040ba3c79083c2029503f881f85fd0294d3ac428fc7e9c3b2914763b7e72de3b4e122e04f618f209aa90d8c0d8b06fd01c488a700fd351e33037089e62d7e8a650a3b18a30cec077220fca59c407e49ab031051a69c32bc150c0a8707e7114711f148a3f051d83b2d63c826aa43630362c1bf4071218a30cec077220f76596287bc8bd1235e90d7c8cb6065d8335819e60cba03550feb48a1a842e043d813696e6c26da4d5486c606c5891c489aa8a3a028f03d9d8a023d4a09b489b6426929498200210055afc09b24268013481e7c881742080fe9040fc11284a9d118009ec44e489b10d524355232d819760cd606798337de2141aa8d14c16218f2435990d688cb6065d8354819ec68a66e5a3eba1264a695183ba36a91b0e06d8036f0129114e408b205c3c40b87d72162063c9134e195e3fad1dbf0f7389950d66435a232d81976065a06a9033d861d068a689908caf1fa70fd347e710370893404004200a2e59894a44961d7f83b1d1e64b0e80bd1844cc6f26bfa0081621e690d8c3f8e0365037e8102e841e040fa1570113e203c05d922ecc0bc221b5041da2359fc64245c6c86c49f1f77102c43630362d9f0cfe80205886c6036901b59e4ad1219892e3aff1e6744940769a5dfa01c4245c6c8689f2078f217f88916169e430b030ba244c30a8185607e443d231184816418d11ae686ba46bb235dd0d78bc07465b0197019760cbe0330019b81aa40d7a067f835680d680cf7066d8f10888c484f804f903ccd1e3c863842ff018250c08108843202ce2d131c0a56057989ca97e68ed3847736ad828d028d81fa695210769add347d742b4c0fd11096161e40b222de902c444faa528803232cc0e428e46439221ff91b0e06c60364828dc14660daa06c5836d80edc8f4f61dcb76a85cb2316c689e8636463721798546a8b4644fb230fc58bc299a218429e82456850e4f7f0cde862d90dc1a27c2c3c08a48f9209a078c214b49df2126486d006d9837ac69d084a44459029c860bc11861f9d1066881826da1acc86b4465b032ec0cb4fec28836119d429e1c28826304459ec3d0ff0a90413440ba2c0c40b0b0d528679a33dd196c0cbe06bb818d118ce8c4e4487372e09b5090a12d5118e19e7072143922361c0d9206f406db10ffc2a7412b135821c867f12fe2e12648977025d04a484bd90fd9160c0b0f07370dc707ddd0fa01cdc3ff61f770932448b82db85eea25194bb8240b161a086c602588362d84fc10051264857821c0a28ac87ac84680469012840944075c075f028d80a3407604743a2db82ede125a0f740fcf21e6b0f39196643cf028d0ede85b73823851b0ffea1daa2a6819660658065910f19146c3eae08028932463930ed8190e8e4643630362c877688860443bfb7a1dba93ad6b3a8a360f110efa86b30a361fdf0932463930e8916e4073a03c083e6c0b908e1a46c3836188750051a1daf359d0519028d8145c0fef45b717599218a28c8146c0a2e073781f28871e439743ba21e212ef63bae48be102c580221b180a90116f444f840a87adc21cc10ee0efa0200a207d48be44ce12648e1a470f2361c1b1e06d803688fcc4252439b81cde0eaa86fb0a3f092d04f607e583dce1b44100508a205ca470f301e51b1e083203688207d084c231a0c6c89a76aa50b9645c3031580b408c6e42f3267aa18f232ac0a920a97054d032cc0cb00cb221a8210b80f740efa21ad21f2a1acc3f3e1a8c24c90e4287244b99a361c0d920d9e06db3eab87e9100683aa01f28868c07ba07e9031c91f9e0fd3477d10ca8643c444518e487ba219903f3c1da68fd22107a321d806ebd411f8521c8511ac0fca444f8361c16bc0db7025610f3a19783be9acec23a8256431c91b1686c6072303f4926bc1c850e48a4160b99aef851b0e06c91009836781b540db61b560ed3a169210b885a642f7474d01de00f6c07c103e2021c840228766432d232e9197e8cb6065d819800d580d66035f0355c2f4440dc07c5a28fc83ee84f804f903cb90f1890b6456b817451766338b60708309c21c03dde0f940fcf03aa03be81fa41133081621b180dac08720437021984022865a465d232fd196c0cbb033001ab01acc06be06ab85e8881b80fd36160a3b4d2ba08a3f056b8ce940fc8b00444f910a5078f5031e0845090c0ea842a443dd0917c0f940efa859520a22f450fcf07e9044cc2058b59d036310b050da406d6857f0f33427c3be0a15605e881fa68a3f19d2824bd0fc8b00442a4027c822de8f1e444f811448540102a047b23d6d09f876b21af486be465b032ec19e606aa348b359d4de124b51ffd07ba03e510a4d818e3b4e0ab004c604db233cd0cf48cf6465b0197019760d5206ad01ad081c2174685108a870bd1235e90d7c8cb6065d8335819e60cba1b9e0ed3a12fa152809f00efa0769b00f41fa68fcf07e903ccd3678416b201d069287f16922b046b0f7fc124c87e461370d66d187e36960f4910ad08ba90e8824c21969196e8cb6032e0334819e6066a026d226d9213404d004832a5241266239a08028efa07e783b4d1fa4113321240207d083c3ff3432d232d819e609b65f5a21729084c0e1e46c781b44118c845220620f1e8200a227c47c88832203c85ca8318032bc81b841f903dd108f00f9508ee818f05b61df44218427c027c80ea8420f42e5238691c368d8706c5036180e0207060717107f01da684004200a2e59807a4038201ba205d1e7408d6020f0207d113e0abf0a97a16090bc445d611e60abf1657421102e5238691c3c8d8706c781b46045508340ea80ed35eb307e482e5238691c368d8706c5036180e0c07540200b07f01f9e0ed35ea08ffcd1f94841e2042081f876f2935911ad00de122e07ba83df36a160f9a1bd12048d6766d4286f446f5adad037b43f3c83a085b402e5238691c36870e46c3836280d8c0d86036c01c040e0c0e2e036b107681df4359d1b51a152a0e441005172c8552055381550174e0afe457fa2c9908a445d6838e416f0812a1b181b1607ca077d0d6741fa4fad20a90054a027c027c8834085b10812a1b181b1606d603708376c0ea8418910da818d1184e07ca20d8230bc0efc0fdb1aceba618200a2e59835484c20262028383ba42e5918e4b59d1d30a24bd184c0ba603d4223ac099c283a0800849860c52232c08cc08cf024e03ab91d56b6676073a35cd0d748cb6032e034fc1a9c0d52034f0ce890ba2856a2e77418760ab105203cd486d418ce863460bd01fa90f348f1f4313017454486c16b465b013189de4100181ce0f3642e8a466582d68cb60201015601a4e10a815bf416d07373ee082bc1058e0b2410011aa48d57465b0198019e60cbf2335245f1da70400424c30370826c413d4769a16d082ae88cb046783aad155ece420fc884004557818580c688d7346bba32d8197c0d52067b834ac7d2a04da4d788adf9aa8232ec0d6806be0951018d11ae68d77465b032f81aa468fe82740ed342da07e490da9039c1da685b11f950400424c23ffc101e0806049b024e80e5485b402d881ce11ce4afa72073a35cd0d748d7646bba32d80cb80cbb065f035480d600cd3034f0352c0cec0d1e067b825cc136c84da42e8a18e11ffe0aaf030b02edc0990060942380164916fe8c730324362387371041516dc3b4e81a04100465783afc4c165e8a81c48400424c2232c08cc08cf024e03afd1d0c85b402d883aad1d5cc0e746b9a1ae9196c065c069f835381aa4069e19d12174515ac5cee0c7086344633ac4711854c07e81b63f4e0c7085fc19c5a18250c30479281b29b5e4bfca011432d232fd196c066006b98355c0c68a17b02ed13448765adb191f1485b4065b032bc1eec8d5211f1b11c848b83dce060c23fc50d41001098c098e2073077c817d04f81094077287e7039b80c70c08c45cf8306c0c1c0c1e075d03edd813e07fe45b3816c01fb487f24439010017b0440a4040ba23f8158e0b36469faffbc350411b80ab005915a84a4fcc69dc100109308caf15db24db41ae686bc4a00a32d80cc0065a03370336c245609265b4781fc916bc3d541fb54033202e0fae8463a1191113e04510200a9148499410051264889f04190106080c4407902e422e1c170c407709490e1a49ed0e1b8639301ad1b0e06fe039082bbc190e8aff429801c0909588d8f1b770c7246db81c007c7284ac46ffa14c01b1e0e47190f06d8436d2361c1b1e070006ff9185a024a10c8086c075403e481001102e865a465d232fd196c0cbb0330035cc0d7c0d570bd103f4d23e900d27dbe075403e4900f480840fd35eb3403986578f5f07fa407ee45af0fe78200210080820fdf67f68ffaa195ef54209d45c9e7f1214011fc58fb9431a410010930863845b3816c080288816046581198119e049a024e01d451d568eae4ce40cf1567928cd6466ba2c1c196c065c069f835380d3c33a242b502c7d27308c8b0b2304005ffba2a7c0aa0055107cb21f191f2ec000425b048ad0cdc8cde465b019701a4e06a006a782b7d1236ce8a10e40498456fa349d1a568cb6065f019b819b4dd427feaffc2160edc7210e43eba14dc289a0800881742083eef9fddbfc6865b0197019ac0cde78733d690803049848cea6cf019760cdf068f01ad0245609264493a23ec6d1e893f432d232fd129e0cb603300151119e60d57026d226d913ae8f72150e17a246bd21af91afe8cb6065d8198019ac0cba08c5219c5ea94ff117af81f921f5c87e45effa12d812de10a35ee18725c7c703f2a0800840202080fdf47d742a68200cb6a2118d3edc453f825bc6a3c69360cdc066c067b3c42854385e891af486be465b032ec19ac0cf3065d373c822c045c8463cc519bb4cfe411ffc17291c34870e46c381b181b0c071006fd0dd45bb6417c8573c5c9c3cc41005172c8c0e0391290a1b1bc1c052132172a08dc14011fc4b11c8d9e069289f8c35490d548cb6065d8335819be4fc616cc102c489981b186ea20dfa761b0ad31fbc25e891af4bee90d7d04005f8fa2a680a90054a027c027c87eda3edf03c72fcb0799424c918e485781f982fcd07e6e8b6702e52386d0e1c8e1e46c501b181b1e0dda0366038fc0da224b51fa60fd190a4c0f2e43c626cf0098c1fe909158249d11ac08db03d0a30fc507c10051264888604438206c087c118a1f9e0eaa077d03f2c1e3c8f33426306cf03fd2122b0493a235811b6359b461f87a4820023c7d7e581e6a7c8c3e451ec21d10822884629f90010010f288f3e4263026d93fd20cf3433e248ac196c06601f6e08f110d220696246917271e673eef46598196019643ee042bc01ee808028932463921f287e18888604438251c1cf6074004632da88643c3f3c1f9604014499231c91d540fd2077d03f4d190ebd661ea081c850e4887e45ea883f291b0e06c9040fa2d781b3c0db6085e22e1c0948845104632109823243f3c1cde3ee44915a19b919be8cb6065d833cc0d54fa5626b617461d540fcb03dd0fb781f768b076e4b057803e53ed4820021261367809264493a23ec105608d76f7304004200a126112648fd2077d0faa01e66beb55f2301f9116ce113302e52fad1103e8e1a470f210981b0e0d8f036c01b44367808c64493a1144105608d7025227fa50a545bb07e9c24c90b9493e9470d238791b0e0d8f036c01b44118e84644457929082750fa5047f6a42f03630362c4786be9e03f222d9df3d411b87c9289275eb6833691f948cbe0d7a833dc2e7417467d243e280fc90401449922c687cf48b6708998dfe80b94881f470d23879109e042606c38363c0db006e403688231908a4045104dd0129114e413c27cb28401449923f4d1e6687e45ea88207d08b0084e02140f9707a6e0c6747e52312c16bc102c42e521b181c348e1e43848361c1b1e0b47436c01b44170e1290118d04004a00a20ad16843f4d1e6687e45ea888f0d16bc0fca5e9ba35cd0d789401465b019800cb4066e066dbd528c89a2c1c7acc3f4e7b78896f0915a19b919be8cb6065d833581a4e0d3b06a5032e80d38f84e15de5e12080088175effa23f8096c122b43372337919be8cb6032e032ec1a4e06a006a78f5b08c5410017c18896f0915a19b919be8cb6065d8335819e60d27069d835281974069c03550f84c102e84da44258f7ac2e8c18e11ffe046e02ac0124934420b16343104005effa100808dc0927466b23369196c0cbe032d0354863b08cf769a704005ee60f7a919ac8cd7466d232d80cb80cbe032d0354819de0cf706958205d136c84da56c88212c09988aaf15bf0400424c2249d124c88de046d07278342a3dc318ec2205d21468cb6032f212b819a40cee067981a301a360d3b065f01511136c8d3a029621331162c0618055795d48200269b8124e8926446d072787b8631d84dfe08178200212610848047c026d224fd311c33ce08008498431c2100808dc05580493a335919ae866c466d232d80cb80cbb065f033280cdc0cfa0348835480cc40cc7067f834680d3c0d1e069582b7d7b1a09b702e8af64c127e889a0535020bd0a888bba04cb814b10c90164a09308933022b08fc10b7806180b250aca4d11a17450a54044904cb10128200213910828271a08dc04c64789065a465d232d819760cd6066fbc39820021261150e17a246bd21af91afe8cb6065d8198019ac0cba03388249d7aa8249a0b60172a158e33a2458d8adf821f2207d2048365e080084985eaa818d11ae686bc4a00a32d80cc0046e046d019680cdc0cdb040ba24fd24565f760c2c4b1208dc08da26c9368f124d11335ea70f4ddea1c35cd0d789401465b019800cb4066e066d848ac124cb68f03f222d787e54f4dd1ae686bc4a00a32d80cc0065a03370336c6d1e4d960c688c674313085c82588922b09ada13a8b64cf4b06f5c85aa512418d21ae686bc509c232d80cc004b6032d0336d205c126118560a5305fd0192516f49c0a7a38b36d1b173ceb1e7a0f4050af007a446178c0911ae686ba46bb235dd196c065c065d832f80cb40d520687034d819ee3d03420021261119608ce799d0fff16c00b0b83d22c0911ae686ba465b019701aa40d5a07ddab5f80ba28bf70559a5dc828f0d90d200c872143922361c0d920daa06db376a854d015180a90054a03aa05dbc125e892e446b023dc798e3ccd03d2230bc60488d73435d232d80cb80d070345035481a1c3cce427d2313c791a1d104533375896bf0a068475811d05f1c8d8706f7837dd7d3410050af0102c4bd18dfe80d8c06d2036a037d81bf43cb103d2240786ed4a0c40fab21b690858042906c78bec9762e15d20800840147ff813f0185e302446b9a1ae9196c065c032d034380d3c0d4b17d1023d9103e894a020f010b0102e857444c782aa8140e859245298b7f9e0c2fcd854d01521d3b41969197e8cb60330033cc1aaeb5fe0a50098b140f0fff07370f1fd7904ad1e45a5816207efc5d303ffedd327492bc070870952087ff81f99080084985e1aa10b812f63c6442330233c10162d0917e423ab91ae68d7757d389a24196c0cbe0348834fc1aa40d7a069582cd931e2159278703a4950850dd841ae68d7646bba1af1196c0cbb065f019800cb40d52035a034ac19b6060c52748f11910f60752073583e380ef40f6f07d903ed80fb811336b3b3c415e21039581d0ef0fe2456dcf20fb0bc390ed10ecf03b101d981db60ede076bb1e48915b184968f221ed86a4e941d09439bc1d543c135042842d874943a4957e40b479169630d4477f81f300fe20fde07f303de812f43c1f454d0ef0876403efa4d5486c606c581b581bf43c181db83bd5854b840192ee0892e522f072183e503be877b2097b781309324639236cc0e1c106245b905c683dd03f49e02c35cd6cb435da78060fcf77ed0932463922dc81fbc8f3745c72e9741c348e1e43c8a361c1b1e0d8642e7102c43630362c77b82d1e1d24a35cd1aec8d77465b032ec197c065a06a901ad01a56060c5df08401877c036a477bf24161e6723c31e6707d6475308044c4fcef59200cb6371e6704f80e882e97479b4906c799c8214216c3a4945a58eec01f7cad091de10dd651474051e07a5acfa147fc2f9345bb02fe814a630890c19200e42ff066a07498860c46b3a1ad10cb80cbb06ad033d83d0c840042688205d0ba28826030b338b8200a24c9773a854a1dcf212181214081f5074812910db08db246c3836281b540da7037d0be88497c5dbc4974dd6520588a8f028f01b181be40704038481c48162e3b915dc68fbb8200a2e590aecb39b15d73b8903062412c17f4bde208028b9646b32359d196c065c06a90356876b20bb2501e21798179605d14555015890b40861605fb81030170e338b02ef280a409901e2a172cbb3450428e92516963b4a08162de4d2f463b0917e6a1b181474051e038201c24162e3b5803c523d2d33503b1e05d922ecc2e8c30bc1eb684d01da801e4113163a364889a19085cb2ec7817648bb302e8a66a078f4100512648b96463922dcc1fbc85ca470d238791b0e0d8f070781c400da2376956abaec78113e0bb2440fa2adc0acc15d27664a3c31e6f3b0917e6a28e80a3c23c30795a3ca90f128c2f04c58e8d90a500d6646b3addcd196c065c05fdb4b182a401529d7f41005172ca03c42f302f2c0ab82688168d0dcb235b04da42692a4e832d232fd196c06600679835981aae635a0b948e1a46c381c41bb64114813e411725aaf0d1b468f232d81976065a0336033d9b9e413e121641f240c708fcf1d6da306c0c1c073e075d01fd82058b7934bd181b18628c06d2036b037e80ffcb76c0657828d80c648fda46b9a35dd0d788cb6065f019800cb4066e067b8336c757a3a760edd0e6e03aa018e175768bea05f583fa80c14902c5bc9a5e8c1acc86b443630c518196c0cbb036901b581bf40ffa432d019b80cd80cf61bb6028d80fd8babd1d3b0eda8915816a9b9e424c918e4ba9442dd017291c348e1b43872361c1b1406c606c301c040dac0dfa1bcc03fbd195e0a361d53013e079bc1005410a09f203c8a66a0749899d9076ba24b9125ea66a07eb2e92516960fde42430207d113ee5e62266102c5bc9a5e8c0d8c3146036901b581bf4376c1d37242d8410a3a7d4657828d874fcba4a1874027c81e3e99a874993a761da73a7004f901e5133503a4c4cec83b7d125e916f42288227c11ec91235f1d051a1ccd0edf9d36013e079f432bc09f01d1043cd228d874803a5d079b2e9841d8e922b74b304014497245bd090c5cae5f4e0b4b0306217f13454e9290b540d73435e2dc80196c0660032d0336db9e44654216638f31be0a0978bd005e89bebc16a80c6886164d150cb6032d11b48499236c80e0204a44255058083372337919be8cb6032e032ec1acc0d73035881aa9cb1c183117f605fc577b3a1c4fffae3a80cb48cb7465d232fd196c065c065d819801acc0d73035881af81aae17a20bef8305d0c188fd3451b0d92136bce845742a8bde1d0921e100f800ff773e1078807c583ff9cf8432bdd06c3b681dbe8caf05ef028d86c7a39b60ba601171116eba0046b321ad1196c0cbb032d033d9cfac305d0c189fb51cfaa33cd19ee8cb6065f035480d600d7772c30400481129bed08280846102f39d61cd683efc1f8e87e0065782f78146c39b61b1e85d306fd2396e1a5a03d6914743759480321c851c8c872446c381b180d920daa06db270d85cb231c90be805f805f9832181ff68f3a465782f78146c363d1cdb05d30116eb7e904538e5b81e4c87b144f7828e814dc09e64374237491ba68d8706c501b181b540db24e1b066e466fa19c5196c0cbb0330035980d540d7f7339399643372337d0ce28cb6065d819801acc06aa06bf8e668733e8bde07fd17df831c2e67117d47e1e2f4439970c190a3607f7844c9cc9c6350ff4c5d30728039911fa70a2b137e2f948499231c9195e0bde051b0df706c7a045c445ba2228114e396e1cbc22dc80b740f5f45c7228e81c36870e46c501b180e02102a42ae0aff8816244cc6f2686c6036b01b841bf407121cb0228e87adcdf3569ee0cf3467b233dd196c0cbb065f01ac00d680d77060ba18316c901746125c8f1e5cae227bc799cdd65151c0549080321c850e448e4743922361c1b140d8f036481b981ba40dcb06db0dda8728a855c08d682adc1376099e139d0b96501e08148176485e113a70ffa465782f78146c195946b321ad11ad68cb6065d819800cb40678067b019a06964d29e722485f4073d03adc0f0807c003e883fa81fee0eda47fd21f81195e05860caca44cc1acc8d6b59c9832d80cc038ea1bc9a19b80cd00bd70ba6022dd11540a363f3338ff076fa3eac1fde074203b001e201ff60f8b07ff03f1d0b0c113319c98de4d71e60bd7085985d31c4d4e3b071e0174c1c7981261116e905d0455024fd6f70105b120d15d08fffa32fd33a642da0ccc9195465b0354920d4337d71c842ce1ff48caf0caca3599196c065a3fff11c9483509324639232cc708e38a242908292814960732073381d380ef00f6b03db01f000f820f8703e203dc90ecc858604bd028fc6f8e054e5c5e27ffd0cb48cba465fa32d81976066006b301af81aae17a20bef842a5c584e1510a8205421c56a19990cd08cb60330035481ad617df08ca8dfe01e5c89ef0f19045c445bae1e41e5c89ef03c62de956fac0cb60bef83599bfc4e2751f8c8ede42c3025e9c124a24c1f9e07ca713111951c3c88b79c3da2a5812f40ecb074383b380ec40eda03b701ca81cac1062436c236cd1b6c8d87036301b240e3c07121bcc29aa50e4831460217031bd70a8b0df05170eca9c1983be9c39c126120ba08aa1bdc05f7c2166deee1cdee1ae172c8712071f89aa5628c0c5a0d720c6f9bfb22e59205897a303630c5181c7e37935bd0810b86ebc0ecb076d01db80e5438544515828b8146426a94637a3b296eb41d92706e8a870ba6219b919be9fe9465b032ec1acc06aa0bef81831176e472e12648c7245b901ce80eb0078107cd83fac1fdc0fbf476ba1618147e05c6470d2df143874e0d512f43b4e70660e6e705504014499211a011a40ea74743a1618147e1ff9092d0e6f03e50e0811f8c8ede42c3028fc496a8e3f436310259c0921de00f820f7243b321618147e37c71b50ae0546fd21e3213de0f2e5b1eb7c88769a28fc5126040145cb2dfe50984098604c383c286fd2363d1be401dc508b888b7477322228114e09ef1bfd013c115140a736fef11230dd10fcf6e9b19ff0c1937d042930ed2451fb74d86bd235ed0d7c8cb6032e032ec19e60cf2065d01aa82fbedcb26fb897a246bd21af91afe8cb6065d819800ccc0cba0338811716f9822de6c7a045c445badf582fbe354e0ba306aa46aba32ec0cc00cdf065fb7cc9a8a81729221a273a3f6abf1608008498444781118ffa4df0445bc1bd11bd68d870363036186726de620930905d04550dee02fbe1a4a0ae82416c49fc7fa449fc1001093086aa46aba32ec0cc00cdf065f824fd20b6205e1aa486aa46aba32d819760660066b0337c197eda7608b888b7444781118ffc43bc81ed607d007d303e3d1d9cb75e6f270edf42db0fba86fd338d855b017290aec97810e1d05860bd1840b1226606c606fd37698639231bd18dc8c3a2ee50932463922e18170e0c874252230e91fe42af859342ad859341729217e160a080097df5b1e835491aae88b7465b0198019ac0cbf0b3a091f831c235990d688cb6065d835e81aecbe5e156c20524ce5051e696b040145cb215d915d68ab702ae0ce9c5d9427f82a2419b942ae8cb6429d339342c311338499236cdb2ac3168d724d90db2a4134050fc28dc0bdcc1c617bedc9610e40bdf0a631fea98f104018493a5e4c493425e82266ce8e08008498445ba1171111c04483fe904005b9f826d908400817441301045b62426b834ce1a293a2130e8026d2dcac4db41001084030286665040059e30dcac1dbe8a3e051d81d911d94898f65a105886c812fc5694f040044932249d0848082b102f3498080107c903be371c84ad88ae827b026cd146c842a26ce359a1b540db66d4704f66dff093245cb231c91b0c86c446c5a1b211b0e0d8a036301b240de80dd2070b838c81c9e0db306e5039181c4c0c8745d9229cc6ca6062a06552da4849bc12920ea836fc47b9b65d9b6e8db1c6dec1fa71b2e0da2db31410010930863845230149018f625f802b8a15c1155c1199465b035980c188c175274a354d1aae865c033001a080d620cbf060524eec40bc1958195c05421b6b83dcc414618e217ee055602b8a349d1a548696465b032ec0cc0065a06a901ac00d68067c0305268a460541558a79433ac1a368f6e15dc36490ba30d9e43682361c0d8c06d8036b36448705a1c191b0e0d8a06c301b601b560e1b6d370d8703630363c1b0c06d60368891c0497c44d0497c1005126484644463a22bc085204a44255092a85fba68a82da36448b790d9e8499231c914940a4b0a9d09265b4b09278200a24c9125c892f5360b53d82002126108d808db26c9093242500297982fc1001093088fe26bd0847102f040042b8a15c10aac0aae05190205d109605d146a9232d819dc0cf306b3026cd0c1885fe099906384639217e817f40640464d08591190e8a8a061d064c9b32a5d310cdc8cdf465b032ec1a4e0d66035518ef86578d8c53454d94045bc24c96a6231ca6cbca01102ab358e9b18b58e82b8a7e9d008c349d1a548cb6065d835480d6844625eeac292503e12925eeac26e170c0a73062b0caa83332333931388cb6065d835481a5493a617ee2bde0c7085da06052326c3194d2b8497cbdd57e741b181b16d67663c81fef19c71025833323339196c0cbb06a9033d8ff9410051c8ca4164363010f008744f4e6c58060c4a63a1ad1177654fa176c0bb709c18571831c2323c19140bfa0281216382ad4151113ae302a1f96361c439901cf01cfcd7aa0ea836161b098bea00c1885fe6c250c1a07c381ff1af4cbea1af4410010ba28d5246abad531196c0660067981a401a4e0cbf026d226d96b28099f02630205d09a2084b056f2156916a40b5305a501ee86bee0fcf6bd30b964639230981fcc8f6643cf23ff9496a8ede4487029b80e3c97470a250e6e1ae6b5d18306217450bfc040046a92355d6a988cb60330033cc0d200d27065f81369136cb59404c5813186aca881745a90212c0ab42b7a2a408e6f03e503be9ad041005126486384465011a011a408d3074d81d785f50060c460ba2fec280c1fb502e8a1d211aa486aa465b032ec19e60d1b066f81af809b489b65aca01901133e098b027083a5d193e074a428e029b80a88851244b5848ac0ddc8e8746c3836a824b425ec0ea807e86b2104014439b599887022af8a97c21dc40fc262c0a5009b657bf0501820021369136c84d232dd2fa81ac68d5302e8c1831182e8bfb02ff010010802863842e8a35491aa68d57465b019700cc00cf303480349c0d620cbf026d226d9131604c6040ba7468083c084b02120d54515bc8c7b064d0156916a40b531ab283d6d1da6b4ab487091579ab103d9d0a383d4a14760a3e1e7f0f5b428e07a485cb22d5816a60b4f03ff23f690fe4b44f5a952316c53ac8bce061fa16082688c0a867b05ce88cec17f0131c445608008d5246aba32d80cc00cf30693832fc09b48570537a1af186372d4f0637c31b96a7031be11d4ceca172c8c72462b018b186dc2e5918e4861e061d02ec90c54321e0bf4274e171e8b8705c301291190ea0f6061d117385cb21c481c7e0c6e4637a18b0829435990d688cb6065d8354819ecb64609308d524355232d819760d1b066f848acaeb416207c7431c90a605c8609ec0872060ba973da83418101eb68a6e1e670cbf23ef08db102f0bdf0f8d05914493a84a434f41ad169e0bea216a61f9218e485ca470d2386d1b0e0d8a03908392c190e8530061d0a8dc874435491aae8cb603300199819e60cbf6965173969a3066e466fa32d819760cf3065d01aa9a69c24c91b660dd30252229c81164279a4e849cda0e3c872046c381b241b0c06d806d7a6f087f3a3fbc1dbeac92200d0dd606ed827dc5074c3a00ba28400426d25ce9968419b923968cb605fba10b85cb231c956002c9213a10321d125c8c3b06d5236ad1b5e8d8706c501b240dd40dda0390027dc18dea9d610508a0e9a57892f83c7227bc79945d317e2c33e819fe90da4e1624ca1264a4b0047504a482850d1581da68e6e69370400534b27ffc4130269a14dc2f8d02a7224b9226837ae205886c6036b33a583e481df068aed25a12fc097f136511cb1a462256812648f33427c0bdd4094886d853960db2824c224fd12940498431c217451aa48d534355235591aae8cb6032e032ec197c066006798346c1a640d66067901a801a5e0d3a065f8305d19360c9f064f03f291e668aee0537013e06148b0d057e68d16c21c28fae42a228044129604a6026d22bd9134c8aab0563b08a8527829480a9ca0c50f4914065f5305961a2903b4d121c82f60b800b871a270ed3862da67a8200a24c918e4890e15800b248125c8c8746d5236ad0dac8dae46c3836280d8c0d8f06c301b600ddc0e07070781b801bb406f803830392c0e1c0dfb02522252841ec2f7542a30d028182eb40906b321ad1196c0cbb0337035d8682e27125a08211d0162eae0b59f3818881656864c4284a20e809cc133a09308c4b062d8b29118ce053603a0893f8200a2e594e248a2a45a3211d19f8c1810d2bc2e59182e86b4465d8351867f28c4b03170316c0b3c2ca445d92aecc14d633e7027c2ca38200a2e594e248a2a423a0cfb0162e0b4642f5021681764881f431097de99f3b3d884b9091f934a882f183bc30bc319424c9171e8b870252223a85eccafc20dacce9a1b548dab46c3836281c0e070602c60b2a86c3871e8200a3ffc163408ee0816218880b588b2b43262142515a6083a057d0560828022ee828143a19678ab3c342a13397824821504249433590cd88cda465b032ec197c0d52035a034acc77c361c0ddc28aa172cb393436429ac90d920c5a3f0d04a44483881f85cb2c51867582bde0aed0401501e2c51815760aeb4567081f99c9824bd11d492e66726ce760c708fff059b22ccd0c9c170a3fde1132671b0acb02b302ec90abc207e150e17a246bd24f1920cc100510ec087a103f061619c48634836301c481c7ec53a131c05fc0bbd11782e770400424c2cb15150e0a7a04b7812d86596333344650232c08cc08ce04678394c1d140e9f075b03aec1d2cb3404217021c80ea2858819ad0cdb10d8c9aaa1bf40712071f817451aa48d53465b019700d0c0d73068b0820c4cac8ebf44d70c53945640a3e0e930bb319a8a13e0400c8e8f44c70134061dc918043210b964812a1b181bf4071205d9280f115543342050d21a29196c0cf3069d8ccd10c84134061de3a3e09248cd6466ba3369196c065c065f035480d3c0cf702e8ac3a84db42ee82c8c39b9997c26b80ba28c33140f0498431c2cc1d148e0e66074d83da81efe0f86063d83d4d11fe33184217021c861d08f6e465ba19701a2c30ee03cb213e18be4100165b620054268013480ba2b2cf040ba1969196e8cb6032e033cc1acc06b104db22edd185410010930b2cd197201ec41ecc0eeb074b81cc01eae093f4cf0069340cdc8cde466fa7fa51e568cb6032e032ec09f00cf306938359819e40cba026d2c6b0102e884b02e8a2eec15be31b963070400424c223fc127e9c970337232d819ac0cf365a7040046a92355d196c0660066b033cc197e0492426d211b809a4205e08dc26602e750431043590a3831c231fc1cee075a0b9f2614c915c18e16216327442fa02fac18fe0e77073d03adc0f0807d107fb82e5c18ec0c7a03d8223fc6540842e04390c3a10fb4865a465ba1979196c065c065f033581a2c0d0b0248a237813e630ee0e220c5f03ce41001124c9c97066b2335d0cd88cda465b0197019760cbe068381a281a6e0d7a034f035b80d680cf7069585cf9211a84da44db232bc14f60b060268013483888079c58c10205d13e60c360237020b80a1c859152ed82b7c0b9487da58f2242f99360c9b862a431aa074b81cc1907421f81ca4c83a08008498590b210c410d60872191aa23fc64a284400220824f8400e84f803972134014cc04ec4341234190cb80cbb03420345c4266b0ee44c589f3824c218e161d0865a465ba32e90cbc8cb6032e032ec197c0cd6068d835981a2c06b1035f0342c092288da046f0c8e1148e30ee027c079684f985e886226428e1cbe0f53027c027c861ca30e84795a3c590cb48cba465b032ec19fc0d1b034d0359819be06be0bd10c87d14d419ff38f306384851a14a80a888a6b032027c9d17f609d60c13319f0e450c6a809f01af50795a69102f1a69366338842e18cf8c7850e580734039e039f81cbe88ff0493233590cd88cda466da32d819760cbe0330035480d600d7a035a033dc0d7817a2026d226d9623804d003a0a1745176604c805db839790c188609451f02c1818148c9a2fb704014899810e98d6cc6a80f620f66077583d5c35ea31cd4de98c6180800865a033c0205d08dc0927466d26cf0197c0cf718d604da820022499392e0cd643362336936780cb6065d832f80cf00d7a035a033dc1a5617a2026d226d963580817420021005083c084b02e8a2edc1776060c456f82c180f589133021e081f8200210084d34100111fe0926466b23369196c0cbe032d0354819ee318809b50400424c2c65c31c410010930863858a90c61d148c0a47039883d4d11fe0926466b23369196c0cbe032d01a281aa40cf7132b21348d13cc5ec7adc32d819ac178d342b317c0f590400446f0249d47888cd644c7919f82c4242c8200223fc124c8cd643362336919b68cb6065d832f80cc0065a06a9035e80d680cf7035e01369136c84d20268017452e7404c805db82638102e8e5b439601cd01cbc872e452d05e884106060c43a0a2c18147c212e100e241b8218821ac10e40e6e628b0b9658a309aa518de8aeb42bb22f480bc82eca35cc2e5a08008498431c2205d0cb48cb7465d21979196c065c065d832f819ac0d1b06b3034580d620cdf035f0342c623c8a46052383bbc1ed40f7f07c303db91ea6a0045355223fc0d8c0491428722378189607a0451f26a9988da23fc7adc5d8831a41261092288da046f027cc2f44093f47ada18e161dc0a670287215110c5006404647a30a820021261119408cb023302338119e0e53074503a7c0eb42419474b2335919ae8cb6032e01a281aa4069e1876210b810e4075142c40c3b81d1e84f8121785ca85330134132b48f110ba28bba05dd85918200210c410d6205e08008d574d7aa19800862086b388d0b9646392316818ae0bb2430e0c8787ed216983f94c3500ed485a80fd50b4b02d50ed684b9046d0493424c94966102c43630362c0da406d6071d824bd125ca4b91850a100512648c7253ce2c2c1121420c40242012c811ec85c944198386d1b1406f21858a1904192c29d618bf249f0a6309324639212910db08db246c3836281c340e1702e4a2cfc0ca42e2e5f9c309d4583300382a7281850ac4129148bc1b6261363f4e418024ca195e304643be0c1d91264b08d025221b611b668d870363036a81b16307760fb24b0436301c3983fc16282ce418e11acc8d67465b019701af406c1032022fe967a42d387e542e3d170e0fca45a70fae87dba2d383f941f69169c1fc22090100660ba0a36027b0c1c41ee6a15208008638454f815400f680f9f03e322b6d4a848d274695234ad196c0cbb065f035e80d680d7741ff2f7c0a9d09cb0a9d063845cf8306c0c1c073e075d03edd0c628d7346bba32d8197c065a067b834ac146c0400427b09bd0402204da440ba212c2b8410010c7087541813a2e7c0ba00c1b0307030780e7c0fb747ed2ae840c628d73435d235dd196c065c065f019680d3c0d2b180201f8915560591456da15c508420412102f0a3603be013d980e418e10c688c67520ea30ac0c4c500e107e0420143f0400431c23dcc60022d1e1429a2a7c0aa00f9f03e323e591f2e8adb505c8349d1a56860c465b032f81af40d77031a2319d191484aa161e2fcb20590bb3176504004200a24c95fca8d8706d5024bd125c88d604850121809488db343630362c103e88eb17f4a2a7c0aa207c647cb21e8916a4a20a50a68fae45a907e4832224ec849921b600dbc04a44200a2e5912140b87049729cd91b548d8706f98381c1c1e071c058b8168517a42fd0442b056884b5242957bdc2b4d7e0c16204d5486c606c581b5922e43ab95a12268918cf0400534b27ffc09a47e2a080289324a90840b10d8c0d8b036a01b581bec0dfa0497a24b95f44081f44839d92865781f9123040f5b4799a3f2916960a660268200d860ba50088ccc2d2d05cc1005172c881f42162d138200a10300838203c02ba22b491214090e136aa86c9019c30bc0c808c4e0c6520f418e50a2e1ecf0638530c21901169624e41f7d2745126509324242029b89ce43e290f788f76465782d2d41e4100112fc097f026083b9d43208500506d067a85c7a9b1c639429bc62f429c849bc2e3e49d818e218e48c960b2909324250025285af686560657032bc14f6054002a102a18150e2d820a902bd8c7e9c24c912ac09575c172d9256f60b8101f9c2f4f17ad83eb91cdcbce20800840a040b03ae820a0874946bd21af9196c0cbb034301aa97a3c11d0125e8daa436b2bd111b0e06c60390aeb3911aa8fa9177417461b548dab436b236bd1b0e0d8a036301b240e420e4b038701c817544b99c5d3e092f46d5236ad0dac8daf46c3836280d8c06c906cd81ba01c0e0721037c01c181c9606d0038701c800b182ea846138bacc0fd0093245cb231c95e1a8b27461d01878171ea6fa4643a2ec91514095714138b708194e2d2918dd2ed6424c218e15dba2eba577505e89148e052403da024ec1eecaabd046f8bbe1196c065a06a9080445b229109313f0686069381405315c898a04c5826b808700866078ba72b014bc0450141a07968200235e90d7c8cb6065d833cc1a4e0cba03550b645153e055015288adb8200218e112fc04c103bb03b9d5be21406080086385767a25f80eec0ee756f88a07975d210010c70aec7454f815400f682a514a2f0498431c2bb0d148ebac20c70864046bd21af9196c0cbb0679832e80d54b6460c7087a003d103d2d1e94aad4122c864086392296c1876b8520a0486864687232d80cb8065a06a9019e96c8c2e5918e4a9d6031b22ec95b8410ad157a88ff0643c24c9172c88d60473811d011d40956148e02ec91ee6063846392b9e40c808d7a435f232d819760cf30343032e81a1406aa03d22ba01184e10e854eb21b184df486414ecd04004503a140912fc23d442850b7e16c8c18e11ffe0c1b060f0307c1e9e8fda5561814091a1e8689465d819800d4c0d3e02c82164515562dfe12648b96431c231c959242cf917122235811ce04740475025580954291c158902ec90c5829d6463729e3d184e064a02f3019045616aada46c3823dc121c0d9e06df81b981c340b0f0230a2678171e88a704e9817005c722e2d43070307c1e9eaa150f650498431c2291c0a4807a0478ba1ee10a0485fe04c58343d2eb4271a093086384320235ed1afe865c0330019d00ce293da125e8daa46d5a1b591b5e8d8706c501b180d920d86036e0392c0e1c0720107b0b84c2a74a8e4643c100518e48b8f537d21950546e182913442ada8497a36ad0dac8d8a036301b700e1c9fc612648c72438821c4556000d8706c5036a80de80e1a070b89b28497c1001153e055003da0a9441f2ea9541ead213b0c81075a03a4a8fa9427641420b0c2dda438821c450e248e2646c3836280d8c06c906d501bd01c340e1706d981b20125ea6d2125d2db846d5236ad0dac8dae46d7a9b191b0e0d8a03630363c0d920e16039081b700df00deb0387037ec0e402dc202a72b64111ceb6fe18e485300bb90b8f8499231c912ac0b8f537d2194856089bfa12648b964497a24b911ce08ea04ab0a470176485f016d3a361c1bde0df7038f01588514431ba08028c7246c301b601c2c26d5040fa215c08582d9905c7a2e2d194e065251890e1b4387236280d8c06f806fd0158857549e45523c8fd02e8c1005172c8c72454503298190ea8a405d92a75917a405f0061d02ba9514a12b2160c2d7d2a411fff04db213202e8c9e44548e3f4e12648c72569122a2812ac0a5b052f014c012ae28270497a36a91b5686d646d7a361c1b1406c603648366c0dd00e07039081b700df00706071b01b400e1c07200643a32685aac8ad30a90254853c8c2c3823243ffc5aa6a0f60fcd058c16a8152082f00c6f863929e45171e8b0603290329c5a602d31168f013d80800849843e48b4f5101e0408049f01cf84c7039aa1ee60b0f169b81df00ea826171f5d05d003ff23f691e4e8f4f4519a44a923f0b9685cb22c9d0b28ac9342f2031b94dca8bce027881005161e046142b021030459ca92956362d03168b1520968d03f9d0fb08b520fd52d1707dd22d283f742d3901c4b440125e88ea5a0d0aeb42ba217802b1436a90dac8d870363038580e1c26fe4df50ebf4755a2d2c75741f911fa68b4b1f95059615800b24859e6acf902a72548155da2b4f16442c5d86f5aad350d8c08e7036b092f861586498497236a91b5686d646c3836280d8c0d8606cb037980e3806dc037c01c181c6c0e4b06f581c380a9c85320a9025dbd160c2cd9151c8b33d62ec31c918960ca60643a1910171e85c0059d81678599c88e730530401440fab32915a6b23659262b9e15b20ae84594084741658818900c9885fa102a013d84bb4060c46b321ad1196c0cbb06a9033d80f92077c07d723f4d57001746172c863842e90317914dc2ca344f58b2910c0810e1432021f240ef89392505418e20f34879845a90f3e85cb212b1593285d2062f214441176216e172c8bb2431702f4c14ec845810b708ea498b072153532361c090c0daa125d2c721644024b91b56a406590b0401424302cfd4eac1005172c8daa46d5a36b92ede8d8706c50363c0b0c0d86037c037ec103e856615d982ec90ac40bcb15d50fff058d023a80b58892f4352236ad0dac866006c501b180d780706038702e3d16760fd342ca2309c0c4420540c65040146392af60125c8daa46d5a1b591b5c8d8706c501b181b1e0d8606cb01b900dd006ea0377037981c1e0e16071381c600e4206dc06ed01be00e0c0e36072581b400e1c0e2b040fa321d586c07c907e9a1fa1613418e11ffe0bea05f581fe12edeac15458302b4c0acc06085585a1ad116340cbb06a305ac87ff8b0850f04976f42c42c1585cb23ffc57dc2c1507d9a2d481fae88ea15f802ec9159e0b8a168f04014bb7a2e3d581a04ac44750ac2d10ac11860802893245cb230380954045004dd0afe056168acf042b0216817648c0b0279029d94e0089f6431081931178e1426498a8b3a15f8093490c440b2b4326215f82b0446e00c402cae1ffe0ad302b30ac2d168e8b1a0475016b1095886a146a3232d8197606b4027b0af745c542ae85d9491dd0b0c0b0608ccaab183064100512648c72424302438103ea6a606c321b111b16a6950643a361c1b1406c60322036a80e2c071a07250379c125e8a76446b011d009542bb92a412bbb10da8632831c23139051c40b1160c0588575d0638460d8183831942e5923700aea45df82ef91fe4ad90573c2ba115d3a3ea91f2c8b520f8d2ba50787aba495d1813d95cdc3bed16a43bce0ffc8fda45a90fb787c523dd916a43dba56ca062411fe217e80c18a5da06b32359d0d688cb6032e032ec23328d0e06ad033d856f09173102a0adf157000faf47a323c6d0c2c04ca02940a0785a903aac0e7023f41e950ebf03a083ee947e83d4a181c0c0655b68a0d11f748f5247e3a1fb913140c3302ab05de8607030195068898a03f222d484bb88ab30fad0bb356c30ffa43ed22d483f6418e123328cb606b3035cc0c188c1742fd08ff1184e205402e8a1aa9197606be03202326c0c643f4e18e48ca656950401437a240cc6f5c100518e4ab310497236a90dac8d870363036181c1e06d006f5838180e1c081f42a721950168e885602b302e3c181c04614463a11442c4c10051ffe0486040fa36194d2a0d87159323868167c0b8f0fcd040146392ac2d1b0e0daa037a024b90a9c8486032a0ac6440fc18c055e054820d888d8e534a836281b1e0708070517ef8200a1c790e408d870364836181b5e40be08028d8607038383c103e8b1702430b4685cb218b051a02af7176507104389238991b0e06c60364836a81b6606c84de1061c148a8636863921b594dca86c60653110b9523a2c1855d088e70497a36ad1b1406dc30530c72548e0ab710c822906431509ca04f1e854e423a01950417824be54ae84f655a50b9644972a5184ce836aa0f5c8b4a1ebd0f4b45a50f4a9496231c9528c877c13b3023dc53ac8c270325030ed55dc24fd14ce143a17ee3eee0fc88b4a1f950fda45a507f2879b22d283cd41f7916943efa1eec8b4a0f7907c903aa039b808028932431c21620161e2a994487012185308081f46c32361c1b540dbf037301bd0125e899e02a7212a80a6409d3154821838183e07e24793a1ec90a1c85fe0bad868a8200a24c95524081f5523212a8529c24be1b0ca72c0d890401449921658121c048614c20207d1b0c8d8706d5036fc0dcc092f44cf02358095409d3153baa9f01f9ca9ba0930863842910149054261e821ffe0f4645ada3c6d0d44898b0294019701a1c281e54c48866078f243850bfc060c46b321ad1196c0cbb06a9033d8d3443c7954be85fe21c304004306297680d68a011040ba32ec098c54f618e48c8754e8a3919530486c6205507c647cb22d287cbc10013ffe081744c789b69450a548109eca90e41caa406080284860214a9708200aa8c5081808e70497a36a91b568d8706c501b70ec5431c90c829bea0c3810ad0c990b96462d031b9179c145218e4a90145830a470544a86411483218a84f1e84740497a9d9c36b4a4b1528c88f703be039b80fd02a1b4815224380d8c606e530429d1432203f380ea80f7353eb0502548e850e8200a24c918e4862c02430207d1b0c8d8b535909a541b0e06c606d5036fc0dcc0def038001c781bfc092f44cf0158453ac84aa03250625813a607b8478ba262d0a0410010802a9d2454f815400aa20f5654ed218b0090c081f46c329ac84d2a0d8703e323e591b54071e056da24bd53ac8694446b0309c0cb8069e0b23294e0497a235811d4a59a21c82e5a103e8b8f485c0d8694c229cb86392a2fd190e88ea0390a995c497c100512648c7254d7a1078103ea96946c329a540c580d87145fa9ac81b540dbf037301c78125e899e031b212a80c9409d307d7221980fc890e14c498f1e8200a24c918e4a98a4316012184f1e881f46c32362d4d2a0d870363036a81b7e06e6038f03728125e899e031b2235809540c2703250274c1374298743d22a5240fc890e1540d23c79155605fe0294282e8200aa5a50852a5d60c580c6e42f80fae8517028c879fc31c908e8092f46d5236ad1b0e0d8a037501c841bb409f70643a30ec507c24c9529c092f4255297094a487a48230a36790da28d8706c7838581c3c60660802881f49ee0916820022a7c0aa0055107cb23e5d52a807c642f809d9818dc8c6f46258309c166c8591469fa32d869dc18e115b6a46b4693a9509193c551e1b5486d646c381b181c2c606a080084c804c790398200a31c9125c8daa436b236bd1b0e06c60364836181c0e0e0f070b01c840e1c0720040fa321d171e8b8b43160a4b90c6c8c3a162f062c05678b4685cb22ec90e2087114389238991b0e0d8a036301b241b540e1a070b836cc0d909d6e22ee1a1a172c85d214830a2d50c38291513b306369468042b40c9897f907252392d0e4c8d8706c501b180db0071c06d589c3451a424be18e4864113b4232980ca49dc208028b964639291dc223c203502a72207d2ede092f4497211d011d40429048581218205885ca4363038691c3686e10389038dc1c760d8706c501b900dd00de606e70a3790ba4267a46530c5f85cb231c9176490e844cf082010c9409d30320826e84f7a8bcf4f6f092e536a8c5f8200a1c790e408d870364836180e380daf040fa24b9090c090b18bf05f0063722f590e3c8d871c4f0b9646392321d516a87214723217481b0e06c6038d20808200a31c9190e87214391239191b0e0d8a0363036a81c740d8b0815099e9125ca68818bf08360ac5061c02f88c6f85e90aea9448824bd0ef80fff144d87e684ef09bb8bb7a2c1809ec07c903f403dcc0ea826532a4305861f770c2e4d1508d6023a023a82a40840047e9aa16c50bc8a3314340a1fc50ae8a9f02a883e59185e063448bc0591831c23ffc18360c1e060f818e81fb48634435d235d90cb80cbb068701a781a9606b40281216450b208a7e05bfa2bc80af418320c708bea05f581fb1185e063446bb232ec0d6828350c110f4f07a701e8942bc100112fc04c110768efb941a8a06c5078a14a0ea826531f5d2850027b2820827b018e11ffe13f0130c231cc0f488c2e031a21ae91aec865c065d81f910d3c0d4b035a016490c188bf716ff0498431c21488148e0f7643d0230bd1f342c1923741b401b9e0deb0230a273913bc153a0bbc8a0746ada32f83444305d4e9c15471acd093244ab02978125e89ba46d52361c372498dc7e9c31c90e1c0e4608800b8f851987a48499212801df4a05a17cc31ba4fe08daa46d5a1b594d8c0d8706c501b181b0c0721036e01c380ba28d5246aba32d80cc00d27065f810011f5ca01102b8a15c14ff4841e040ba2ab8870c10010802881f42080239c102e8ac707e525db841ec12b212648c724497a24b911ac08e702550255808e807a453e7a1b181b9e070c038709be9171e864105c5a9d98121c063647ada309c0c94051604e9017451e3c8d5242940262c196c92de0800840146c589aa42054081f47d723d6d083c051602e8a35491aae8cb60330033cc1a4e0cbf4e07040144858215c09e429da125e97cb141f040145cb231c9125e892e4473811d011d4081f42e5240b112160e1a43630361c0da80e37071f899e90db006e806f3031b94ed88bca13ab8190453b410054f22102c436301b480dac27894497a9d2c081824b911ed093244ab177093b381b581c6e0e3f0497a9c4c31b41005172c8c7246c581b581c6e0e3f133d2207d125e863642e903259377424c94eea86c6036b024b9096204b24ee1093246f581c380a9c84b4171f054e46f721b241c3e2e3e172ca768431b21748625499e90d8c9bea0e3c8e3f43902361c0d8c06c906c301b601c2c070e06d7824bd125ca6d530330c3247e304014497a24b94daa26ec53a8010a42794100510ae245a182e86504bcc8d668499224bd14160636438f2361c1b0c06d8106204a48200a24c912140486025221b611b668d870363036a81b161ade103f09324497236a91b0e06d807038383c09488b1705c385a286c3836281c340e1730330401449921bd11bd48deb46c3836280d8c0d86036c038d80dac0e3f0497a24b90c6ca6ee040fa241c0948847404750c4a8497236a91b0e06ea037715828497a9c244974831008e812921264a6d62055090e049725d20513c296850749bd040bc24fd14ce4082125c97480a290c7243209819880f2054851b26968639237ac0e1c0e4602a7244105c7c100110dc0571441709b68497a9b54497411d811d6312a0802893242522245911ce0da75216881f85cb236a91b5e8d87036481c400e4099de172c8d8643642361c0d92071e071326778ce90cbf824226978200a24c9090c9a6608028932463929b04103e890702430129112ac0b8f42a7219505c5c36bd4d7686c902f801c80637424c9125e892e44738129109642e3e172c8daa46d7a361c0d920710039002ec90be231ba172c8d8643642361c0d92071e071306b9863741620816438fc4cf485f018dd0401449921c851c8c872446c381b180d920daa06c5836d8125e892e440fa242811ce12923ffe136a12648d8646c5a361c0d8c0daa06d9824bd125c88ea048504a4932a8638831326188243081f8499231c91b660dbe06f581c381c8c0c87453982e18214a054e507b04a485cb21c481c7e0bb2463722efc31b42ec91b0e1c42156c05ca470d2386d1b0e0d8a037f01c049ca41005156c047602ba210b040fc3ffc17f405fe05bf0225c84ec6bbc249430fc11dc06364497a1c810d9236be0a20853c143d0d871b550a2f143526184639a5328499231c94c708a4a0525829380e6407c007c5a1539195e0dea46c503738146c0638530c231cc4a64a63e129c262082fd02fdc0bf80f7243c6211484e9439b930bc17451aa48cb606b30305d146c214e47f10400432d232dd19748cbf504b232d80cb80cbb0330010841ae60692035f0355c49fc17463138060c4a63a3599196c066e06a9098552ef4948529543f39308c2bdc3f0410012e9820ae4415045c92e683f4d195e25e952fd2981d0d7c8cbb065d20118533893f93028973d008c18e14bfc8bf602ed019011936252c0c6305d146aba1980197e80464b1c25f70fc9118e1a4f05d146a9232d81a4e0d6606b9862b0182ea5ea431c231cc429c85184a2b0a3647f125da0306235990d688cb6065d835481a54201102b8a97742306972249ca82ba0c2c177a165c2c5a0cb48cba465b032ec1acc97422140886a065d282b819761fc70c19065a52a30cba858d011684a76259207e9a10010930863847ff832bc0c1897374a63a35991ace86b4465b019701976065a03370339c19f40d37069f835381aa40d6f06698352c0d820d2a06bb016280ba28bbb02ee01558156413f04318a205d0a82053c029f028dc1466051804250212c108e0ac70239093d418a68b7b11ee8193809b893de0bf40fd346578962517ec0bb602ed015c54a10950a080084984499218e10ba28d5246a9a1aa9196c065c065d819c81a4e0d66035b035cc0ce80cdf035f015c50ae08c1745550953118e60c8a05fd82fe8191c0c8f10a7218c549d08541029e028dc1466051804150105812a62515449fa16601664095a08708257d114e08c746cf2367d1b0e0d8a036c01c040948910f02c103f180fc291420c70864051fc2326c14660c370c630cb6065d835980d7c94f21a4e8d2a465b032ec1af406b40bd10c17927c094e07e9c90c06b3432bc0c70a5211295231cc4a5e05d151fc084f06a9494ad0bb4063452180d7389a22011831c21901429c8cb606a90890c0ba2863448c6104d86bd21af9196c0cbb06b3035cc0d5412960c191025489a092e856da623c320418e14a1605d146a9a1aa90cb80cbb035c01af818a693fe17ec05da0a9e0631831c2349d1a568cb6065f035e81aee0640464d863189140631831c22fd80bb40aca432021898318c28d87e9c4ddc12be24fe0930863847ff831cc0c928c5342df241011266170a49c819020a340a361dbf18a60ae3057142ad24638348441102e8c35e90d7c8cb6065d835980d54446212648b9646070171012ce216404dd214d87e78c8785cb231c90c2006120b29040145cb23038103e8bb244fb02f9c49900a7644d50514826a0216d13be2f5a08028b9642ca22c9d0bc824bc0256220d815f6158218e48c96052d8c478499292c0ec941a18503c301c60bc2e59495431ca1264871e525411108200a362c0dac092e4497a241c822c18400c2218da12648e3f439021b180d92070e06d781725096424ba0802893245cb231c9205886c6036901b581b8e0e37071f88204125c892f4483812c8090804b0047b21725106e0e1a470da361c1b1406e4037401c841b9c0c874274226ed48f60636463722efc625431c90c540651026b09e78499212a8125e85ca488086d687e9a28fc769c8340497412c0252424c909548f9208a0405209308638456da349d196c066e069f835e8127e86404240018a059bc2db87e9c361c1b3c83422ee0892e48b920d086bd21af9196c0cbb0693832e8402262b21b0c06d8202907de476923d1d11dc05b42ee10b071f77244107c781f880fc02438505002fec0bf823f8182f05fe121f03f3921c418e11836060e03ff23199195e4fb6195e20a00c190400424c22729138c887f09b9051a1da7136740230e1a4812240586c506c4881621b181b160efa48370d8a04c30261c175c0dd2071917878891872185b302dac3f741da116cc1daa483485aa48301f62480a172a0bd8174647243a1a42f00b660fd50721472321c911b0e06c60364836781b160db641ad0cbb066f922b820025005124ca138446d979586c50e4b870d238791b0e0d8f036c01b4506b42ad857f41898189c3d7a0a6019320da020e442288464831c2828d0c708c9b436d2011026409b684c7881785bb0649831c21a041af406404302029ac4edc1001093088cb04670502831a2836c281445c8232435d919760676068f23db83882361c38a45ed831c46350304c12610c708fff0523024dc1276097340090498431c2291c27d418e119ac866c466da32d81976066006a901ad00d78217d18cf222743e4a3c28d7809b688b921449198818d11ae686ba46bb235dd0d788cb6032e032ec197c0660032d019b80cf00681068381a281aa406b006bd033fc1a1c0d1a068f01ad019ee0cdb11d2213d8b9f410010930863851c308e38472404fa027b08b9508800441040508b3d0a02a0ca053b81901406c269a08008498446581198248c29fc4712a235074b214703a4c13e824568501459f050a11a801745176604f60200212610c70902242690134010e4042e04358205d10fe0441039601cd0126c072e47352547c46ac23584639814d046ba054451af0396d0a5884fc029021bc10de28d870363036180da084ca0bf8271e14fe091e048d8281c13e6143a0c709fb80c810b96431c2313c189c0e72519c8640820021261172c8638446581198119c0e8a074f812490922842e053d0143910e40c4f0627017450ea28eae432022ecc0b100b5f05fb040952a4a86c60555037e80e24812a08008498431c213d845ec88cb0233023380eb4230003a4a14701d2c84d011830124514f42309465b035981ae60c67462708c480c808c8a10bda18251aa6865c03588c0a86bda1af90cb80cbb035881aa80ba285da0605060983450890d189c143a19ac8cdb465b01980448686bc42cb222d0280229fc09228cd6466da32d80cc00d52035e216a820028ac045de973e512021ad1084054fa0800a2cd116788b9524568cdf4ff4a32ec0840086b2f6f0400517021080084818b7136d0400516ba32d819e61022443585df8102e9fbe134d0400432d019e0102e89a64435813a8b73c89602004397d0a38397a08008c2b0617087e4204484200435810010930863842e8a354d0d548d57432e032ec0cc00cf2035f032fc134c8640440ba501814d604400220929f853f824782804134809a022401155230ac185c88ce080084985140a29e814fe096f025b08a61196c0cf30811221ac2146887f022081cb00e68228f0e5d0d0703450890d13e60c4e0633a14391aee891b2a6f0cf3067f035cc204484e21041810b810e40e5b4739239a92a3e0b5f08b921758200212610c70a25b443f81104100c093611360319d0a180c4e050b8890d196c0cd6068d812450a88944a032320a3831c235cd0d748d76465b0197019760d521121a33fc1a340d1e02e8a31cc0a68054442ed138082002894818ce8d7346bba32d8197c065a067ba2378200218e10a180c4e050b8890d196c0cd6068d824990a88886b03230205d30a819020c708d5206bd216b8200239dc2e7c8d66435a232d81976065a067b0205d10d6408a0800a22f0931063850ff01901189c86da119608ce0a0106864687232d80cb80d52035d216a82002126144208816046701d68443284f6110e887ed10ac26c919e68cb606a9217b831a235dd197c0cf74321218f44d9285a419e6936020a10400431c287cd08120e7710fe213d813648cf3467ba32d8197c0d5206bd035dc0c688c6750bda0f786bd287a035f4863d09ec09b24679a33dd196c0cbe06a9035dd0b5487bd09ec09b24889973e90d3a86c40f9221e44915a19b919be8cb6065d835cc0d5485aa08008498431c23ffc436e063446b9a1ae91aec86bc465b0197019760660032d019b819ce0d0706a9035e81a1c0d36035a0336c09f420e10280a83750c808a7e053b8294811b6093f440ba11f0124c91b408fb820f812be8c9e0304a305d205a2c2e185c86d218ce918e1ae705d150c90d52885c06d890c8218e119e68cf7465b032f81af40d77031a285d8633c18e1431e84f604d9233cd19ec8cf7465b032ec197c066e0358035e81a3c06b406bb848ac0c688c67462708574320432d819e604f61365063850bd013d813648cf3467b233dd196c0cbb065f035481af406b406bb818d118cea17b03202326c252a18260c2817461eac851c0f450b5e05af8faf8615a0f78812a4e1909941b45099418e119be8671465d819800d540d7f08ea05d190b30634829a03138206a83ee185c1746189c319e18e48deb0723084402a7437581bbe09f6144d06460645015110c128a66181511100de906384337219c5196c066006b3035cc1afe133b182f210f0c7109e64278217a0605c256849fc24c9224804a445390448502d484fc200c18e10d020d7a418f05fe427508c7423221160b95c500860bc832c6bd418312d5c271a09308d734a00a32d808d877ca19ec26ca080288c7501a0116040fc29c81164054e502b08c783130640832e0cd7831c2803d13648cf3433d232d80cb8068106bd033fc418c0640452b1fe28639236a90dac8d87036301b780e420deb04b5215390b880a5f190f0d6606b981831191418d21acc18320c708cf3467b233dd196c0cbb065f035e80d680d77060ba18310c688c67464d9228831c21a281af40a1b462706408639214c02ef82e3e0802854e452d026e813cc842a09e308d6023a03b9d1466837a080285b108998207d11ce5dc2126486d006d9978686158832941b618d2185e0634450321ae90cb8343a08028857021489e78200a24c9118e8464422c022c8bb541005118e84644214820cc40fc32d8343428cc18560a530a030640430210aa8ba48deb8200a24b9125e8907203104b40499212c4125c86d6436301c385c7c1ad141408cbb031317718200235cd1aec8d77465b032ec197c823a08008d66435a235ad196c0cbb0330019680cdc0d2a0334208a8320242f82e8c17845d9418e11acc86b4465b032ec1af40d7608c58640842308b78ba608b7832d232fd196c06600693835981aae18ee15b7065a0337033381a560817485005d300ae08847116f0d7348df8d76828c0313c633c42b4189443a2080289325036a1b991b9c8d8706c5037cc1b5606fc070d81725170e04b20495a10700ae8a03c15a50401501e826ec4072204910212361c0e20204e04e7a2739106c814a1264902c436301b58125c84b20258817250a9c8e1f43648dee837b2363c368c28d814643d4a172c8576501e02ef85d941005172c899a041d080f05d9424c91bf48dfb43630363c0e1c0dae407f093246d503868125684b20b9311230dc90b9642ba217982bb480ac200c3ebd16961f620c08276e2246361a113c1192080285b60497a24b90b92841c048b22cf82ba420cc106e273a0802a01c040fa227808c88d9e46c3824c90db0176e02522119111ce4e7e12648d8646c5a361c0d8c0d9e06d98119108a01292122e5c9e211018260800886e3def09f20ee109f20f210c6746b9a32d81a0e068a04f98a1b84f90e5b84f907468e530a1a824c218e10a440f8a4657854482002217c0868205e0c601b7e022d1f858ff706d68200212610cb4066e0c4e881782ff04e48bef826d931a862721bf486c603871ae7847d0299c50d42f7c56f419b919be8cb6065d833cc0d5417df136d0bfb138d08ae04a708b68e5307f49196c0cf3026d2303c2fbe8d5343552197019760682067d903b867d01a041a0e0d6f0e47a26dc13e608ff04ed2286d0c08314a0d7c5e8a3f78126209308cc603330346c116c854444a9089b865ba197067942548129c054448e4091f860502fd8304c22b845b4196919748cbf465b032ec0cc00cf306b301af81aae09b64bd101745176e18320cb48cba465fa32d81976066006b301af81aae17a2223106664c4e232d817ee46660800863842e702fa817d6060a46b321ad11ad68cb6065d819800cb40cf603340205d136c841408b90beb0c150e26176509324fbb015392c2a06f4437b2361c1b1e06d803688129131a689324bd7a12a8232427a83d089efd428d021ac10e404310fb1212f80e580e8a0775a3bbc1de407840787013e013e40ee64f9e07718fb027d5c779c7c243eb81f5b4fab8e6a8fab87518fac87d5c3d647d550f8c8b6b0dcd9f3282002205d0cb48cb7465d21979197e8cb6032e032ec197c0660067f0346c0d340d66066581a081a2c0cdf067d81af81a160d570f9d1f33853301340e36c12610c708a460292024ec34ac84d0292b09f33e63115608031f110e220744109b817df0f8f229dc14f605340533812610c708fff0320224fd17f6060c427222258585c18e1245617a202a2217450a540a5602fe0428d0c808609447d0326c287418e114cc04d0050d223e839588bee0e3689b7820022e7c0e7c0eba03d927115102e8a660268032dd3b72865c1a2d04014f6f07bbc3dea1ef64f74076e843308178f769eeb8200a1d8509f00b6e08998720040fc10053dd01caa08029ee81d0d04014f72a3b2d16dc11330dcd881f8f7123d59145c7b123dc08a2e3d830eca4e6e1daf8200a24c9172c8c724261013100ec48b6e0be7812910db08db246db2361c1b1406c906d501bb01c340da70392024b9141c85c9448b230ecbbe47b053b5684f839130401449927a78103e9d990ed3236190d888d8b46c7213a814cc04d006c3836280d8c0d8f06cf01bb00d9c0db306eb8129113ee1ea144c5026c919e68cb60f45221b82f9440b2126485064255174d820807a6d14cc737609f009f20f4b87200e6dc13403d148cb6067986e6d16dc05b00be523b681d8c8ed645ef87220f43410010cb41c8f441f881782e8a26384d9476403d00851a05171daf8200a24c939141dde4f3083a580f6007b2077503d4c1eac0eeb040fa13e01b0c8d8b4795a361c0d8c0e1a06d986b9c0948913343d6225280b4805b005ef83d7933c0693609309c270ef88790d1d140ef203c203c3809f009f2077321dc514cc04d00e872131809b08cf3467b232d81976066e06bd0723d1a3c122b0bd1023e80a88852a127f040144992207d1b0c8d8b46c381b181c340db30d73812913b18094a0f17a71151f6e8a66026802f7c3ae476e6226685a402d80789517be0bdb03e301f680fb099e00ba31e214e21a299809a077e208009d8d4f05013693bf08cf3433d233dd14ee0a7a0533032d80cb80cbe0e220744119f40cff066d0131809b804e2441389278268071103a2084c604db233cd0cf48cf7465b01970197c0cfa06a9033fc19b404dc02e8a17f09e5c126109b49c914679a23e8196c066e127f0401424c218e1148c0a47077781ed01efc07c20d2b2207d09a00d8b4e5301b18143488ff03de216c0816412610c709d990e0a076993b5e9c2705330134009b48cf3465b033280cdc06810345076e43b928a470292024ece46424c9392288f70ee0a1d8916dc092e4be79beb8200a24c9103e8d8b4363036cc0948894a3b6d063843070307c50dc12613922902c45b7016c01dac8480127f04014775876a07654709ced0410051de40ece440fa2db8899c100539b68b6e08998207d09f03b9a0c708a6602680764509b4860e060f9bfd8200a24c917be17ca08998207d2f9e112409491cd608010401440d01040eb74709cec4c705117be1d462edc12b23af61c440e22874413a341d0e453b829e80a680a67027c01e6117be1d3109b506384533013403ae2860e060f83edd14368bdf0b9a868a8dfba743917be1f6a393e1cc40eb2872283ac69c1445ef86e6d16d61d460a340a2e39c51d614e138eea8ea921f481eac9c4345330134037368b6e05b5816c01d9c87c647cba2f7c11fe724639ce9d4103d801ec809f009f20795a3c593a861b9b42d202d9c0b6007ae4d7e0f5e85ef874c83d64742c38881c450e88274683a1c8a77053d014d014ce04f80e988136917be079845b59b9b8200212610c708cf3433d233dd196c065c065f019680cdc0cfa06bd033fc19b40817449fa13700c80847e05fd8247d129c1392080084d2040ba1969197e8cb60330033cc1aae17df34d104f804f907898200270c82fbe6fd20c708a660268073e038641bf745ed85f7d21101c4245f7023fc13b4868246832197019760684068b9c8d8200218e10c1c0c1f050da1a291a2c8cb6032e03358196e0cde040ba48ac08fc092642d21b9b8e6ea738939bc876e4e7007e2876523d6916dc089f22df0a6639b51cdb45b71b9b827c0ec7820021340398a8bdf08cea136939228cbb0679a3418196c065a068381a281ade081744f98108809020a1b480b0c528be51b9b824c218e1148c0a47029201cc40e98077603da03df80f84093b07a9a1ee134ac889f051701340394c0a1a4e56211f81d968b6e22df0400440ba32dd0cb80ccb03411495834523459196c065c06798354c2fbe136a37c66e6e0800847e047d0205d2146865a44b79af3832d232e9196c0cbb066b0337c9b2c136927a40d070345027cc50d452552e54286a38ae702639003b3a08008d5346ab2355d0cb80cbe03301bea865b06a18d6f236a90dac8d8703630366c2edc5d3a0c70865a465d232d819760d1b06b30337c0d7c122b0bd11a9d848d050e82002205d0cb48cb7465d21979196c065c065d832f81a360d16066f81af81a16122b0bd1027cc0a888a1a4295023e8851c10010930840802048110008820e77039f0397d2fbe84f806a9a1cb90cb804d0053301a08276432fc40bc13e079dc13e03ce413e0797c18e1386417df484402fb818f409da4341234190cb80cbb03420345c1ae409f306290a1b82002354d1aac8d57432e032f80cc00d160685832fcdf74693c200410010930897e04bf8130009820406026c213e019e68772465b02998199406810345013b1292a895b14350400424c21198119c0e96427c03a3d09a00a66026d2460050d410010930844002208397d09f0072e42680299809b4901749450cf388c00a1b865fa32d80cc00cf306ab9a6882002134014cc04da4679a32d80cb40d0703450205d13e6047e143511101b550d160685832fc13e6081742408a1a84f90ec682d202db816d60b6702d806f502f948ecb076d01db80ed48b0704f903b1917be624e37186f4611fc047e1ebd051a0de726e887b746f10378a8f06078583bcd1df689f205838624c3b846e9cddec3e7c0fa40f9643e3227c8160e18931e3504984dd703ebd1fb4073803f601fa9160e04f804f906c310f348f1f4499866a0d26c6e951cee073e0735227c8160e18931cb707514583999f8dd1013e013e46e82160e6cea09a4136a1f6e07da03ec23c6d36001e621264902c42e521b181c348e1b46eb0361c1b1409f7036c01b702ed004a4447784ac85b582d9c0b600bdf028d03edc0fb40f6e073501f181de6075107d7a6bfc3ec4100512649ad3025221b611b648db346db2361c1b1406c60364836781b5406ec037a038680d9c0dde06c581c900a9c89ea0d6e0207d08201ade0d73817290b480b6702d803eb936080bdf0da803b2c1db4076e03b5213e013e40ec64d7603b49160e624e0a34077c027c03ccd0fc88e6e07b981f243686119d4801048ac36828eba04f91a75820026c80124e88da0d0a8fca866b24634d2241001093099d0449981268126c093704b786cb03650897e077da26d911b46bc208008a9f07cb26c9c2b8c13e0d9342368bc5c100136348fda479da2368124e8cd6466d232d8197c065a067b919a8d8406c3111b40927466b219b119b48cb6065d832f81aa40d7a035a034acc78c1fa90f3495d0447f11c683f821e7131cc88fe2ba11aeb4ce306728160e673635f897df4cf0225bcd7ac467519760cdf091586bd43488178d34470d524cf0232d811b45cda1096205e124e978a19ef0b4f05a987ea844f974d8d7181f59113e04f82e9b0b6b0b9505f002f88bb2861f0bb2843903b4909f0089f0bca046285b7023ac497c1005172c8c7242610261809880a0e4513230ecbdc42528312a84f602d202db816d60b6702d8067f9351a9ac643b1221c83bd4689435801ac20d2a079885839a6286c38db78200218e135348b0707db81f681edc0e6a03e303bcc0ea207684218821ac0a3418d34851a205d13e404b605350196919748cbf478da32d81976066002ff0346c1acc06be06ab85e882fbe05444304a29588f2410011ffe0ed34439010c410d60e6a03e303bcc0ea20b0b440ba4d9c34d468f9160e18cc05ef83b4d0a340fca4d312699831a689f20200212611cdc07e80d3b22a7c0aa00e9e03da02b7d1a4e98be1a571a534200212611196046603ad01d1909248cd6466d232d8197c0d52067b826d9131c17460e580e8a077903c38d29c1005172c9a5844c3013101dee8ee64bf9213e008a2577a31a684f81e670eef03cb213e0c69c3dcc0a3419e007e71a4d832d05d1840bc1261348818ba43372337d196c0cbb0679832e8d14c335919b48cb6065f0196819ee68a60ef40fb703ed03db81cd407c6077981d440ed087d8428d067802fbe18d344f9013e01e36879842e8a6849131c585a0800909a02e8a5ce840bc2c287d7431685d946849278c68560800863847ff823f80918081742ac02b7d165e0b1f42c8a322c5bfc2499124e88fb2f130498431c219b81af4093f491585e8811f60a6a0493219b119760d1e035a0151114ac06404302018250bf81746093099d003bd03edc0fb40f6e073501f181de6075103b421f6131a689f2027c03c6d0f30851a0cec867802fbe10b30bd0024fd245605d1447d817f0124c91ae2185049846a921aa9196c0cbb066b0337cc5d410010862086b040ba5741197e8bdb03300355c2e8c66fd338c19ca043901db80ec2672610e43b3a338e88721d0d0bdf338b08721d97087203b101ca831a684f80bba0ec78200212613198199f0cc9a1024127c072c073b81cf80e7098d344f9013e01cb6872e45ef866a0313e8d274695232d8197646f20c708d524355232d819760d66035f0412c2d86430a08008498440b0232c08cc075a075d03a191d568bdf028d06294249466100ec4076a476b23b2c1db40ece03b70634d09f00ec745ef862b11a4e91bf1a55196d420023bbc0f680f7e03e10634d13e404f8078ba1e5917be051a0c572349d0d2c8cb60330019680cf8109a04db2131840bc1001329a8a8702a0848ad0cdc8cdf4338a32d8197606600693835980d540d7f0cab0656431e28a9f02a8056e831c22fa817d6305a173e0f0e07ed2634d09f00f3b45ef846750ab015c608008498431c264b1173e060e060f03c380c780fda43f92634d09f00f3b45ef814683226119d465d8337c19d406a8049fa29a811f60926466b232d80cb40d3f0c5a0205d212e2cda080084984c8883bfc0fe00f9703f52634d13e404f803c823cd917be051a0bd0042d8216617a2049fa644c102e847c084d26379231a33ce08dc05582f190400424c2640d153e055002b72349d1a568cb6065f014680cdc0cda0bc90926824c218e131da093f43372337d0ce28cb6065d819801a4e0d660355035fc31e28beb063d02f7c846c62782f4405714c53060c847d8639831d08cb6066b18b586a9035e8c70418e117d40beb05ef81468235e182a313c17a2028d024990cd88cda465d832f80d680cf70306226d9176e17460a9c86f4437b2361c1b1e176e0368846482002126112fc097f072b81d100eec0761477f22f7c0a3409b34679a33dd196c0cbe033703368127e922b047d8926867ba5e2849341468493412610cdc0d3f049fa256c12bc166a0f788f764200215c50ae0989f42ac02b1c81c42ed82e8c335919b48cb6065f035481a5611830ae30bda0ba30454127f06664334232d80cc00d7a06b597dc857785818bf4a1f28c46c2aac2f3085714bd124d80693c32d833746060c45c44c463741005172c8c724c3921308130c04c405d705f3d122e17ee4363039182fe48d87037601c500e3c0a0e461d8321d18ae0c6e4607016205f34100530d4871e471f2361c1b140d86036e18558200a2e5918e49820461d830fc30500c6e4c20a1b181b74070e072302e3d190e8b860c2902ec91c4c86c903640610840fc428435f4500833741005172c8bce0c210207d1b0c86c446c3836281b540da706ef0289914548a0a0497848a847798298200a2e5918e48d8b036a0377c0e080709038904078103e8b1705d9223bc179c05e60515212290b408b860643a1c851b0e0db7022704ac85cb231c918ae0c5a0643a2ec91c8c86c60e2510e8431b21b1818ae0c5b038601c3817162e3e172c85d4061f060480c6c8c5730130401438f238f91b0e0d8a06c303768103e88ef2fbd040145cb231c918de90ad02f085fe4103e88ef0284a1bb11bb68d87036301c840e4c583618e48d8646c5a361c0d8c0e4a0723160d837705ec918b6289a162e16820da80ddf02892289918b6122a08028b964be922618098817ab4be7a1658122e5ece2f0240b217b617461336142608f8249a2f44183218e4902c42e521b181c3490e846c3830ec0e42321e080287ca0be4102c83b1211d0125e97af484c0dab85b702dac3b441b181b16081f44778113809588db7436e2361c1b140d9b036c0367c1bd404624bc008b3862b8c87865d08178340835e8202c190222460da603770122828941005172c84c2026205068200a2e59130c04c4077fa316c144c91321bbf11320e250638432b108986bd21af9196c0cbb067984675098c26da196c1b0a160e05fe055594c7823e08178bc88932846d023ec49fc12911b648d8a036708b3846d092782b8a46c4493c32f866d423f808dc428e181613c6094888b2118f045115ff102c42ba21b186fd413e02ec0231e10d604312bcf0b86190f093245b7044902ede092f4497211d0bb0c219810dc57420ca4321e1aec319e125e9134205904014499236180db0081f422704a48200a1b101bb4081f420d020cc283418582e8c1210252424c911640a6e02522296c2a745008306432ec340424c918e48b7207cd83d7d0f4c8b8e451d0440480f416d80b683ebe0da008b308c50498425c025b849fc1b1880f436a91b0e1bba080086384340835480ba2908805f704ee04edc18e117d40beb0c1306160b2304c9136d0cbb19ed0cb61a4f111b0c190cd6124f0cb6067984da8200a1c851c8c8d870363036781b160464444f881f8200210900844405e2dd88972053d012d82de20e6e2e3f05ca485c8c878915a19b919bc8cdf4338219c5196c065c065d832f80cc00cf306b3035cc199606820355019f81afe06344b84a2e5c951410010c7096fc45f5032280c80860402e8a20382138045613b705c945c384a48304a1f24844424c918e48a6f029c01291190e8db64364872486c387218200225fc09800e570203137f820025b9d100e040605cd9617831c25b342da816d50b64a2fac17dc0b970304a59cd1acc86b4465b032ec0cd809264493a235cb25c5b40200410010c708bea0b64a2018101415ce2c2f040042020203817345802244e09264493a5b0911ae15ce2ce70bfb0c810400431c25a312d3416ad0b0604edc0c809644430a05815104e082b0b27833e81aa409b74844027290c12903c19ff0400424c24e982724134409d6824fd2ab809b7447d023ec102e89be020b05518280c05d14304a50086a9418e129f8168e46478138024648cfa465b01a301ae6052c44ff86348b0604638b42c59ad2cfe160c0b42a32d82c968bf62ce50638468d835cc0a88863445359228831c2323c2ce48cb6035b035cc0c6889ff02ed030dd08dc59ce0844205e2c72579e093086384337035e8127e864044ad92a48200212612cac9392049fa11f012b608fa047d84a3c2cb68cb6032d0592d102e84162ab3063846b98319d0c6886462a7906384b0604edc0c809644430a0592d196c0d1b02a2229a8a7cc12610cdc068106a9024fd21100a6a26bf063446b9a1ae91aec8cb6032e032ec0cdc06c1068f04dc82a2410010c70840604070589d17d40beb063d018251acc86b4465b032ec1ade066c06bb0249927a2319e080085d14913835491aa68926465b01970084808fe023f010881ae60682035c040589e841df0b00432d89de41bb11bb48d8706c501b600e420dea0831138583260c87824c235e91afe8cb603300346c0ce2575a0c708c2a0323030ac2bba239a08008498431c257a1081204400220839dc126c05d1491384a901aa486aa4493a32d819760cd206b981af80c6886404615030ac47341f2408008638440ba196923e88cb605f502fac1acc18262732119209308cd24669a32d80cb8066e0347024fd14d415120c708648052982c7847341001216c205e172e05cc05cd02e6c176613fb0913847d0124c89274ac0856ad080084984405023f808fc155c44a7856c00c688d73435d235d9196c065c065d835e80d820d1e2441061402ed054ac276e153c18cf0400424c2205d2a38087f02200110408840936022d04a902b328c2e030b04a5111cc8d7a465b0cd2831c23ffc0c688d73435d235d9196c065c065d835481af40cd30699834d80d681092432022fd82a4a8b0b42be22dd80990239a13ec289e08008498431c23ffc0bb80bb609f8218d11ae686ba46bb232d80cb80cbb06bd0334c1a9606c10667034781a6c06b40910018250c0806404aae0205d10fe0440045b0557c16168aaf28150ab305790501c473410011014047c29f30400424c218e1244e09264493a235c105614f944ad823e811f6154642ed02fd829f806344952136289b006408a9aa18502a560c674a9e218100c1286b4465d833d84db418e10c808c5346bda197035c432f819ee26da080086344a92a1af110560660295b0b2b49eb2382d2074418a1ae68d76465b032ec1af406b42545063442ef21ae90cb8356a0b103eba1ffe1f9a1ffe0e6a42c40e76824c23ffc15a614f20a89a24f81cec8736487094868a78253dc29fa0400440ba1969196e8cb6032e033481a4e0d73034902b7d18ce86344565230b80c2c0c4f0473225bc9e2c235ca7d417680bf84e8e1ee604984922093f824c224ec248811f409139289858382fdca63c1001093094b6040ba53a1127604b6091389278a72235cd196c069129230638431a218500bb40bba0a63a2c28160e14cc466b219b1196c0cbb06bd01ad00c1286040320212610c708522052301490126e52ae124e8492453d029fc12de53160ae2911a0c190498431c253010a481244251306384a5da32d826228c7b295706610663033f8105e93cb1135065a465ba32d80cb80cd60693835cc0d24144f09250cdb124f08f209490400432d033280d02069106b78205d29220c67431a21768177414954a4a0124919ae865c03310331c19fe082f44e3089a822b04ec82860314d16644e121aee86bc465f0198019ee0d2b066d82b7d159493ce0264917f8200212610c708fff08fa04910244e1289443f021fc08800441039601cc81ce60e76439e039f8100c080a049b04a9012f6144d0493a124914fe1456094a019010c688bf606b9a1ae91aee8cb6032e032f80d22069e06a581b041a560649456fa16f915948b2f0b230d7a46bda32d80cb80d2706b981a4815be91b918cf08d60a23a32d819a40d7309508634831c21a040d220d7a094a019010c68864405fb01ae91aec8d77432e032ec197c0cd3067f8352c1ab406c1068f01ad019ee0d2b02ef2182515be898a05652165828148b1a046f0397928228a7a053f8405d09c80e5b44f90114814b404d0072fa147021be8c46471b238dd1b1406c60385016e0816418e1124c8b2f09f6213690c9009d70a890fff0473216f814a619260c7086040844242f8320432d86b3435cd0d788cb60330019b819b64fc60800849842050232c08cc049e03ad03ae89b3432d80cdc48ae2456249e0bb80bb6031a24630306418580c689178163d0401481621b181b16081f444f811911b3c86d146c38363c0e420e1e21d306c446c50da786c3836280dfc0701230b102c4595a1b187074362c40fc32d8679c11f89e7c314c633c23f8629c1001166413bd0925040044e3a2719104e0a7f124f0cb619ad066a066b81a500d740926456fa319d1664241a105626da19e626da08008847042584ec842309da8535818100c128d6646b5232d8197c066e068f848ac2a2418e119f4867e465b032f81acc0d7e23cb06384323029580c6889b746b9a32d867d412b11b3e8d8a0db904a442a72440c36c4361c6cf43ffc0d3c0d4b05bf8b1f85778afe84a7893f831c219b90ce28cb60330035981ae60d7f0304a18d10c0806460c8106c61b1710060a9d0adf434b219800cf826da138e14b214f404b60915a33790cb80ccb03410115880bc331c19cc0cff04a9a27182264126114d40a77049fa12a0324c18e118360eba031a247dd1ae68cb60cb512270925122b124d0817423e093f8320235cd196c35ea12b6276e102e88fb046b893f8200218e10c2805da02ee02ee8185c134408fb84cdd26720817442502b7d1a4e8d2a4695a32d819760cbe06bd01ad01aee4cf20c70865a465d232d819760d6606b981af80c128c67464d864082002100898dc18e1264e8cb60337035e8245606404493219b119b68cbb033001ad00d780609464d8c67831c233581acc0d7304932182518ce922b464d819c50c8086601aff0638497c04c1826228cb60693835981ae60adf49738609824c219b80d22122b049fa12b811f60544468f232ec1a5448ce0c70896f046b8249d19ac866c465b032ec1af40d1e035a019010a888c9f0c130498453f84bbd129e09520493a20bd19ae865c0cc5063849698182525c08cb60693835cc15be8c6745990326c159486404349219706bdc12610c70866e034881ac0127e8c0a447d8326c15940c67456fa46c06bbc10011acc8d67435a232d80cb80cbb067d033fc1a34066c026e014b1124e8827138f0400424c218e10ba28d5243552355d196c0cbb0330033581a360690069381ad81ae60cdf065f818d1245611f704932249d2462093f4257011f00a8888174323027fc08dc30de14d60604253f11e70c710616061708e684eda1a050d048cb6032e035981ae60d530304a18d10bb417460c7085da030a04a3c32041144252429ac0c08060944eda3599196c1a06080084984915847dc124c89274931a32d80d220d5206bd0174524e686ba46bb235dd0cb80cbb065f01b041a3c0d2b24730400431c2319d0c6885da02ee018500c8086040313018250d688cbb069502b7d10942b2a08008498431c21a301a360d2706b301ad81ae61218431a224cc14d408fb023e01511102e89ff0323011b8082c052c461ba2b7d0bf80aca4304a1a490c08065c06bd8640831c219b919be8671465b032ec0cc00d6606b981aa81afe47a62440093f447d811f0102e841605650adf827009b782002235c11b4081742ad0212856fc126112de04b6127f0c8a0c810cd648c72336d23c6866002ed01af031a412610c70894f02540151114d60640430a110a8200233581a3606900693835cc18ce86344904a32ec1a4c06aa02e8a177023742b7e08008498431c2337c0d7c093f44b78249d129e08d7046d01511102e8a6b04250190115be86140ab504004219010d840bc18e10cb48cba465fa32d81976066006b3035cc0d7c0d57031a217450bb406140304a1810320418e119ac866c466da32d81976066006a9035e80d6806bc02e8a18250c688604030a0640824c233581ae60926431a225bc0c2c093f42e8a337d19761aaa0cd88cbb1a3d04984837824fd12de0926466b219b1196c0cbb06a9035e80d6842a610940b3215950b9645e311a085ef82f787dd4100110bc0867102f0cda465f0d2b84932461035a41005172c855c055b8207d17648857021602bad179409e7427a227bc4dd41790326432d80cb4205e08008cba067b0426840bc35482e8c41bc20fa10864333219a1196c066006a9035e81ad642a60ba28cb61aa511121aed0c2a0c690400465d019b0102e88fe09250aef15ff0cbb0cd90aaf0ba30f5b46278fca88bb8cf385ab021c818ce917a136d0632467ba32f86bbc45d835d432d83454197034f431c9181c42de0c0219320da28d8f070f05ca8200a4571205885ca43630386d1c3c8d8b036b036281b1e06dc0368812b111ce081f443981189085224ba08029105427c0455510e608770899881f84992452020b205c94497238691c3c8d8706c781b600da204a4425804628200a24c9227404a4436c236c91b0e0d8a06cf036a80d9c04624497210a4459c24c912ce04b20231224b90da086c60dad0d8b4363102c85cb22f2c179432aa080285c9470d238791b0e0d8f036f01b4412d4884e118f06d846c3838682e5424c90968054e46f7217290d92387e0ae086b4465d8d2a82e8a2fdc306414f84db426d90c188cf6465d86b486598fd3881d04a48228011443c7442646e741b181bd6153a17ec19260d2c86600cf905ca485f8aff888105ca832a0c8786c386f4887f89328363070e82e20c87870d238791c3e8d8706c781b240db006d106f701291118c89660a9d09324803242f10e42872446c381b241b3c0db6087108c6880305ca85cb21c481c7e0bb2431b22f2c637c259c25242c3c7ddc32cc86bc14250dd88ddb46c381b180dc80dcf04dd89ce8200a2e590b948e1a470da1c391b0e0d8a036301c400e0c0e3f0637a18d917960bb242a901550593412610a8884ae123f063848258422430644264380c1aa919761afa1536100645c721c851b0e386a0c94180a0c70865a4858107d831c219b920de8cb605f502fac811c2e59177c05e218df0a6b13b5104b212505d14565241246a9c24280a7425aa0800900509310cbb197504004218104285650ade85770af684dba26fc4db4134426d4362870dc36286ed410011ffe0ac70425017044afc18e1211a8beb084424134320418e10c148c1745f5032b8320418e117d617460800849848398205d11540430045ba4174097024fe0c70865a465d232fd196c0cbb0330035980d7c0d5720cb049844350416c20ba24fe0c70866e466fa19c5196c0cbb0330035980d540d7f082581901209a174612648976025e04a4824c2414431c425b8115622de0970088b08b90daa436b2361c0d8c07210387040182e4c18785d9431f849fc12610c70849e0c810cae05fb060c832b0181060bc1970349424b9125e8486023b081f843502ac82b8c21a840bc32d869fc1001158e0b33441f8570832e0d6784db89da86c386d882e8a205d1aae8660197f0cb606b98c6786c381b181b0c06d6040fa121849742fdc2e8c3918200c409608028d8b036b0207d121624ba0e1c172a1b0e361a1acc182a146c0bde136d0a53028b05448200a362c0dac092e4497a242c11d6207e13d613b214d6060409dd04a44457881f82fe09ca8499236cc1b740deb0723040180a9c8a7202522114008e812b2200231ca102e893f465d232ec66fc19601964321e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19353 23448 == neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19353 23448 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [23, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 102, 113, 145, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103 b110

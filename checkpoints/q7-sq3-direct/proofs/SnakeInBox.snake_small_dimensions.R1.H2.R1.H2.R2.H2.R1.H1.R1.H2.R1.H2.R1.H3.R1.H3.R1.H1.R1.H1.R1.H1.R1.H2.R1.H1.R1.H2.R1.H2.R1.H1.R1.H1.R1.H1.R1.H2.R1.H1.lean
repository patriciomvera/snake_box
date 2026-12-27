import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 2080595987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551710733) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 59929625501773) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131405666967751) (leaf 122609573945487)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434513)) (.fork (leaf 62127843418129) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426865689) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 141302345490653) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202577))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8523833451)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4342095) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4260201) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 112159850332176) (leaf 117657408552976)))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 5538369) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 48995361355) (leaf 6062811)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff9516d09840f1f03ca01e590f3141f209288fff2a1e2236c125e0e7e076b03b980eec0ef7077d23bf80f04534e427c013e413ec076e476d23ad90982506842c5016a00b4a04402a142b9c00b543d492260d3f387ff950d50f1c0f7e07c381f110f8d41f2a7988b462a18a1d029bfc3ffca85c8b560ea50fff2a15a2d5877dc3ffca84c8b561f8d058a022053f587ff9508d16ac1f460b94864e47ff94f38a8208c460623818900c4a0b9a03f4b4d3909f40a7b029c829dc747205aa032407ee87ff82d581f9e07ea03e281f401ffe09b7051b8fb7c1ffe5316427c827d8a7f80f5b43d321d95088051867ad70fff027c827d81eb687654220130c5d11d46189b1e782674ac0a86028d01005172cd3e15d0f01338133c4fe75cc80105917748d9f055d01c241c2e05560ac1040145cb2e8789fce9e0946cf81b650de206ce04dfa37bc135e09ae05dd210595efaaf9e427901840f53c3ffc16ac1fa2172c8c9e47ff94d80a71485d902ed02ed80c0c060903050305c196e065c03aa81e001f4c07ec03f421300a75289f6299eb4ec4146e044127cd521fa50f02ff84cc007dc68b43424d5ace867a73cf0ece42c5021fc91fe856604db828dc13fc46e3290fa13e40f5c8f4e57bc278253eee0d9f036c21b651b6cafa6037081c241c2e0d9a036701b441b8e0def038f01c19c2cc3ffca700875003be01e541f3e0fc643f314d4d13ed3122a6fa879003ce53548200b4de9082b40861ffe537703e8d2a4a9b594dbc172cd37245dbd021a9a7227d80ec540860ea80eaf073da27da91ec100508c853674413d23e8200a2e59a0d08a9a054d81f001f5d31661ffe0442039f01d001d2c0e9f03a8a3a9c1d5c534e44fb141a073d41e6658443ffc0ea0077c07e321f98a690879407cf03e7c1f8e07e5a4635346478fd07ca9a221f5a83e54d091d2d41f2a67e8f8e07d3d11aa91ea1dda83e43ffca60c5307299a2236c0e7c0ed7077da1e0291ec3ffca658878d078f81e500f2c8798079bd11a85cb23ffca64685d902ed03a9c1dfc07e868b68ece87ff94c540fd40751077d01f44a54885ac07ff83f59a6108515028c011068f854ae0a6228ee603bb507685ab148f51d1e0e9607570fa0d1cf48582261f8e9a833b527a82325304824aa24fe844c10051ffe52d24673819d8a5ea8415077da1e001e0e07854260816a813fc051c955d0fff297601fa00ea20efa03cb01f140fa20fc6a12d04c12973a3c7c0f280798a2df52df474783a581d3e0ea7075701d650b54f57e172cd2da42ed03bf8a05e3f6ea5a852d66844016aa868d40a91f5d422a0eec0ef7a47d0fff296621dd81dee0efa477f523e8200a12551ffe52c4420a812781df68780a47d0b96464f23ffca57485da065b81fa10b14529a52df50bba95ba1e501f3f48c61ffe52a3294d21454a5608f1f291f0796a956b48f51d2d48fa1ffe07ea03e894a9d0a300440a3e10fff07eb216b00883401e1ffe0aff1f4194a700b14058828140fb687ff816283cb43ffca5285290478f81e590f3148fa1ffe0e9603a8a3a9e91f54a2d0eec07c003ea149ea93943ffca50cd113693d22d5877d54a111dfd41a2193c8fff293d149e50cb807e847eda130413fc051c73d10645a4c15265293aa13080e81451aa4e4878d07bfd11387ff94989a4da8a96078fd113a93523cdc0fab444ea4cc8faf433d02d5e591545be889c10010812040aa227079603e8511387ff94961152c0f9e03e823e98a47c516e0ec30b96464f23ffca48009b7292221764196e065c03c001fa108820b560260028dc0b0a516869182159813fd404e1ffe523d077d83f1a91e43ffca0f61f4616ad41a2088346121ffe09b7022093e5da3ee518405a301f14146e0b4f28ee0fbe83f351eb87ff9488ca454860607e39459c7e7c3ffca43e874a03ba81ef80fa08fa6a3090fff03f281fb0a2ce1fa6172c8c9e47ff947dca3e08609030503058182e0cb7032e03a9c1dfc07c602eb019580cb007e8426002d58a2d0cc2a02c281598a026cfe50fdc31b8c0c8a07b5451793faca3f207e045bd8156491de92f215ef506045a3b903864f23ffc0cb20eae03c101f20a3081faa1ffe51eb27cba2d580f8b47a21d3e0ef707c3d12587ff93e5d168c0b5602d602d3c0ea20efa03e203f591f7c867607ff81e9913f6518626a083ffca320846403da228bc18b6517f0fad27d541b0c8d87436234498a252d1924f02833dc0cf80cfb1bccb363c1a4c0d3b036301a480d2806a006a70367c889406e50374837580e0a0721073703dd93d364a6b026b0297ca34a04de46efa36680df806fe0280924110a894682080284c90267028392090105a092a8c9e437e01bf80a020a2642892eec819b63ea22540012851974be7f509f0fff28b30f5b87ff81d9543680fb643da228bca2fe1f55227b8e40e81441b6198567e3216ac517228ba13e5d1f3d45c20d6a8d6e46b7a33dc19f6067e0693834fc1b0c0d8f069f41fe824aa24fe8b3c1d301ddf41e20fcd4496a1163cee0c8b154aa2d40b560220d16882b30160a8374998247fc2d5a7cbc2e59193c8fff28aea2edc0bb80659032d141f03f542e59193c8fff28a4a1768176c0cb7032e01d540f00079807d301fa109800b562815011040b0a48ff42b35013a89114454a28a879096110fff289f22a581ddc0f7f07cf144683e843ffca2768eefa22d0fff0220944949efc8b4605ab016b0169e0fd647df219d80f688a2f1686323210a4818e3652a8d8687ff83ed90b0540a20a7937ba1ffe077c28310fc687ff813080e820ed703c683c7c0f28079642c282d5809802ff69f2f50770fa30495449fd08187ff944110e7c0740074783a581d3e0751475383ab80eb2be83433d016a815ff294a1ffe50f8446d83b581dcc0776077b83be91dfc078203c2216aa83a42e59193c8fff258414391176e06260627019640cb40f0703f523f790c0a051c033d016a8192ccf97634507318200a3ffca1605088286ca10541df6878003c2a3add0b5541a21ffe50d543e8a1f5284ec3ffca17650d007eb23e5e849c3ffc0c0a051c2810a16a80f8a07654220027f8a1883a2307ffc8fd87ff8371d0dca8d9a06cf8377c1c9e1e0c5d1584e1864f23ffc0cb807e847eda3b390cf405aa028e0130413fd2ce6172c8c9e47ff942850bb40cb7032e01e000fd08fdb433d016a896c0316242b3506087ff94248a13687d143ec216aa63954260a0440f97a12d0fff28410fc687ff940881fac8b56980f0401424aa3ffc082a049e077da1e150b55408698e533e20eab42061ffe077c07cf83f190fc807e628338fce8200a3ffc104c082703a922d5a810c1d301dde07d407d702d5a63941e0816ac4f9742600eef11b3c8d9f07374c33824ab40f4a0cc849e03c002d5a819c11027cbc16aa67c54118a0c287e403f302d5a67c42d58172c8c9e68009412d0bb20609030503058182e05d6032b019600980504e02c293f94a0268a379ffb0431043f8f000767531d99f2e8431043f8f0003b441255127e075503ac02d589efc8431043f8f00073dc19d8a070078503ad02d5a81541255a05e849e03c0016a89f2e84311e000110075bc12550b54502a449f81d56810d4004a00730aa1ffe0efa079701f44a03c50201fad05ac0220cf9787ff816b280d419d86e040fff280b1401d0862087f1e00076587ff82d184806d8ee172c8c9e67cba17640c12060a060b0305c0bac0656032c13f9476743ffc0fd007ea07e34f7e83f201f9a67c43ffc0f8a8f8f03e54dfea371827f85f6e864527f58e861723e0d9f0370838bc1c740730049322c5c9f3007b559ef028bdeb3c2fdc08029eea247abe6d836d01b94da141190943c058203f8a28dc09124f9a27eba5a491a3cc910467d835b83eab3f5a9fa60fdb433d13e947a7419141e9ca5be27d2a15080a884fa903d733f1d1b3e41c045fbcfbc824aa36b80df00df70274213a9982884f444a7826ec8540249e0dc20e2f071d01cc09f3209274493232189f620b1719ef379897e0af9c43fba08f60372324650d9c0df6368b318418c40cc6993e70d6a3f8e26ac20eba60a81b8e86e546cd0367c1b7e070a16c3ccd284fd8f4e826b1032a2fd864285cb232791ffe4f7e462301898189c0c4f0314032d81d5c075803c103c1c1e6e07c803ea83f5c175c065503f521300146e448944fd87a887ff936689eee8a3b03a403b9c9ed61f121ffe4f71475783c180f924f6b0fd30fff27b4a1d501dfe0f8e07e7ac124898737fe1ffe4f354673819d814f64f5f474781d240ee84dfe0f8b4f4167a493d2c9eb4cf511e774f4e27aa93d491f5e851c9e89044203aca14717ed53d410a392b560eb40784980f0546262b81d6a61dc1e15098139d2151e054526d012b540eb53d0a1ddc4ad51f5f4ad597730fff03a903bec1fac8605028e137fd9a040d9f03728fb7c51b53a721ffe4df42762213e413ec0a77279101d481df607c503b2a1e991eb6cdff46cf81b680dca3a231d0f280f8200a12559dd04efb422302238111e093e02060207c0e8a8e87473da23597a9204c1036c21b650db48db646cd01b381b3e06d106ed81be80e4c0735038401bc41c2e2cf643920e85474ac05624563215009d7617229de04ef7426083ade60fc1005092acef1423883b799b2c3b6e146f0616092a8c9e4290014840a44077403b0330443d5415989dc6874903ba01e3642f53b7109820e7a03b081d701cf60eb798534ed724d223b791db6c67a1d6f0401424aa1118111c088f03a2a3a1d1cf6a1b4436c21b650db48d9a03670367c0df4072606f781bc5d00c1005092a8fff2757a1118111e093e03a9228de759c2e597432057a02ad015596e8609b605ed09bf8260139f41d0ec6168c3d0fff26fd93a381df40efb03cb01f140fa04dff46cf81b680dca0e6e051b93a6160560605146d0a79c8188092744932fe4dfd643ffc1facce945201c8d987ff83ed981884a6303b2a160a6a541005092ace03446d811c408e4093b076b83bb8081a0936273c81de5146e4a7d46dfb2b443714cde80de20e170727c8b282b3013009cc00785433d01470172cb03a4bd90367c1c8e0e6e0873217210c0a16fa42b122b192f3c07314270a13891b3405fa05ed39ae832293965151c1009439aa36681b7f29f69c8e0a370248236fd0dc086e14371236680d9c0d9f03688379c0e4c06d606f7839580de43a568abb04641d06138cc9c1a8580051b913512d0a981d4370a2dec16bc0d9f077b2e0d00db439dd648603b79723c1dc217ee1f55435aa35b91ade8cf7067d819f81a4e0d3f06c30363c1a7c0a3705cb3385c9c388d9f03848385c3c188ac645ed055687238172116f60ef660ff0770a53c82e590de20e1707278e9580ac48ac64270a2a9dd2bc12411b7e86e1482e236681b3e073507238e86416f6e05e9bfc4c3e20c2a2a3a5fd4367a6eec3b980f1a0f7f99f10fff039f03a3c0ea2cc3e1824828dd7ed413e0151e054802a082a1c0a8b37b63c0a5a4a1ffe09fe04fd937011d0c4de3446d839f81dcc4bfa1df50fff26eda1d041dae078d25fd0796870b8393e676c1e881db6049545cb23ffc9b824dd2449f1133c3a943ffc99f04dcd43e28900e6e543ffc99f007c591f30fff26e3133e09a083f5a092a8fff03a9224dc95981d6a0b0536f21ffe0eb72557934643b2d36b10c8a0edb074383ffc9b684c7426a50765824aa32791ffe052203a481f1509380cae999d0fff26d01369d0f8acc791f2f0fff26d101d480ecac0351fad4c74656a875a824aa3ffc12760efb626a25f083c2c3ffc15fe4d9542c28efb851bcce787ff934c49b1484f804fb13635538c1b4991b706fe0b140e7b03b04d8787ff936190b0a1f12098135ee1ffe4d811538a16281cf734661ffe4d7e42c287e987ff935e90b0a1e5a146f359a080084946699135a508100886044383a980eb2be8364d382ff83eaa86b5467b81a000d09136e1ffe4d5642c287d0a506240250e6a8736473721ce11b3406ce06cf836981b7e0ddf0377036781c9e0dce79b90fff26a9a16147e7c3ffc9aa085851df50fff267c01f141fac86761c06a3ffc943c49af051b921d448060fff03d3334ed818886e543732367c0da20e4f8a510fff26998efd992202f560b4910148869a3d6e17ef03061fff34be1ffe4d2e42c28752824aa32791ffe4d1a451d814800a420522074783b980f1a0f7f03e2a3e380f92049c0657133390b1409f60ec105859a27075c03b0839e81d6c0ecf03b34cf887ff83f3c0fd20751077d01e580f8807d0028e016180eca89f6201aa2a3c94df03121ffe486e1f6d06cc46cf21b491b340d9f06d301c280e620e6e039448dfa672211040b0a4c1a43912391d1b340d9f036601c981c2e3a5625f022b190a8a3b1242aaadaf8493a36fd985712d6092a8c9e663b214800a420522024e032b8999c8aff266b81f05088321720acc058203b02130410ff333e1c76072205bb05c9851bcc9e84db931e41f2e8676265681ea909f804410260028dc995c856602c28bf551b3e0dae036d01be01cae4cb7265c124303b04119260ac2e590c382f7f4613237990bcc05ea06d301c34563523f83e0cc61063100489022081300146e4ca403e0a2c3e42f41598993acc9e03b025a4893e6beea991410065eac3d2e46bda1af91afe8cf7033e019f80d320d37035501b181ab40d4f0200a1104146e4c7d03b02162813fc2fd546cf836b80db406f8046d211b194ba0927420f1315822ac5a485f7489c61023c19c833d011040981206a0b0a04c0051b930f661cc12551ffe07c007cf81f4509800441051b81614757a870a470ba1c311b340d9f03688371c0e6a0e47087321b88201205c85b0cab5b4493c1d890982ea820cf52b56172c9f9f436621b491b340da606ef81c280e5049091d2b02ee909c285fa0ac50495464f22d6816b607644260816289820cc2c0b8d0b0f8db7054698771009653bb04885478ecae60b4ebb11b3e2ffe070b8393c5fa6ee6e201205855ffd06e546cf836781c9e3a56744b0722505c3a56833b4bdc827c027d814f64c1f225922fdc97da075e475daf5265f2415180982106364e1317e475dc1255193c8b5a05adc6dd82a4b75d83d0a13a909d084ce08a904c15f1d044002c5027f88dba87224723a36681b3e06cc97c10fde03ec03f6c09804bff44fb029ec97da1da697b84bf5428a811040b0b13165ffc3aec46cf8385c1c9eee6e97deafd34369236980e503a5697cf44b245fbcbe782c5027f8088044b365ef2145640cc11045dce3bde02c28ebb11b3e0d9e0200b2ef05cb4100597802e5a19ce0a6f053b029e80a7c17094bc301b191b1c8d8f4364a33dc0cf80cfb067f81a080d120d2e069f8341c0d3806a2067d035b80d204bb607ed83f7a5dcc110020688d9f06cf01bc41c2e0e4f74d104c0051b8ef7a50742e59193ccb3042ec817680c12060a060b0305c174c05d6032b0196096dc973b25bf22bfc96e484310be3013001d9c8a3a23718f6e83f7089fa03d732e608fe41f720acc26ac1cd892e1497148d9f03708385c0e5c073016c38249d124cbdcc6dc70495436d01b9408d49fbe094304004200a115808bc39c2420b2109971cd2dbc1d9c84c102c512dc508622fe04ba1836790f5c8d9f04fd2f799ead07b5851d0db90fdc45f19e8a41470967acb6025ada2fdc9628316242b30bf0109800441259f01eb909f92d3215fe058203ee3129d5fdf202696a604c018b12181408823c0065a932cfa257c463a590cc589088205661e0032cf80f5c85851edd10a8073688c9b5b0ca249d18ce06291ede0f730950007bc648387b5a087ca1c87672130413fc087e4bed04014302816280880102746cf836780de20e177cdb0b96464f32c5d176e0626062701300147439e64398a36680d981da602c2c37b828e4af982002125191f6449502342233d8962caa2024b0251a485c1470961604c094a30400424a31254231c04684467b12c5128c105e604509fb02c283d1a56ac1005172c8fff0263026380e84076c078f01e541e5c879a079d02d580b0a0a3795f104c194fd4af342a4019e419de044163054add03cf219d895c004c02507227f81d74cae525732160878008431789746d20f250bf71d762367c0de2044109c104f804fb12b6650752b6109f009f62528a130475d41814756a44ae94810495655ea24dc09812b321b3406d1039301bc80e1922ca2f8417b2030292aa9193cb161422081598124ead5f45632367c0b2a0e3e136810e682600ef847b744ab8653b10558bcf12ac91b3e0e47073705d6487341b841bb40e4f775709fe1cf70401424aa11c408e4bdea953c851c03028326d0e688da606e30110653ec1001092890600457b09d8200a1255950a840c049b814700c0a3b32464da367c0e648e67439a21b380da20da6036e01c301b8c04c002208249d21cc8ac64593847ca541215187666dd767aba851c94e1040151d1849584ff4a518200a125508e2047209250d9f1c8990e697f78e6e83932393d1b340d9f039101b95deec5dbd7e9c37395c548da6039c302b86dfa1b891b3406d1036601c980de43a567a6508da423632974124e89265f101b2286dfa1b891b3406d1036601c980e183a567bcf0459067b81a657cfc28e97e35293494988a9603c82fe382614a0da520213e413ec4a44252303ae97ed4e8f50b14e6621efc0f5643b1221fa4d1c1005172cca102511a2a6815360e9603bb03e9c103c4a33457f8c3cdd94d28a0945485851d94aea741b3e0762470b8f0e5e0043e69161ec58617ee05851d94a367c1c2e2afa942285851d94a367c0de328760b05251208825cb614de0a760b84a5e181b1c86c8433e019f80d380d3604e340caa274ae5883c703df985a4110650643c7d7ed5263894128f1f830d49b624e910619152c0e9603bb03df81f4e07d607ab30a590fb0c9c1427c816080cec494418c40c6102d24331a64baa12510bf80bfb0faaa1ad50d6c8d6e435c233dc0cf80cfb067f81a940d5806ca034b01a700d340d5606c7833f8138c419c429a814e074688646206524b99187404590331216c824cd06c908008494433b1271508100886044383a581d4c075624d61270c73d526f49383061a0b14ea128966461a08028b96454d02a6e4d8d0619152c077607bf03e9c0fac49af852d04ec24d9a3dfa4cf506190fad268e0ec4ae4e2e0309f602c1025da252427d8934e8aff02c11218074d4fa0d416cc4d73eab056690c1499c43cc83e9c1fae4938173aa2fde49cc2e59193cc93724c7a2edc0bb8062606270313c0c500eae03c103cde48e526350b0af12a08028b9657ef22a5815340a9b074b01dd81e3e081e02ea02ebc0ec489f61e1890a590b04497424bba18140ac2c4e91c2f07d8433b08116306c2fdc0ac2870a470b2385d0e18870d46cd01b381b3e06d106d30371c0df40e5e037601c140dc40e6706f30249d124c84e14271223e809a204d603dc3253c0fb086760faaa28b81adc8cfb068f05a4a1484e6d118ce0f6642682145889ac427e02a5229980a6448475bf348e04b9da1ad51adc86b8467b833ec19fe0684068f033f9e98d13a5d13416157e341190926484c2078f83cdd7f152498925e8b0e720b492d214b2fe282b3124a50802baa2172d3bec45fb82c3a27442e59193c8bb702ee01898189c0c4f031403ab80f0407d505d701956244c125509428dc74372236680d9c0dbf036f01221b0cc1a417a728cff036497098230490aa480045c8587046c84cf0b1b02744100176f82f94102d0a5f17b921529149cb79a109e122a90121f72161f21720f4c85865f5d3c2f5e19118e87ff83ed990dc48d91fad070a470ba36681b3e0dc7036d48e68200a11b111b4c8e6422f0371d082c8d9a020f39208200a125508d888da445f81178b7641609eae42e595a6a302b169d21d086d301ca1d2b428dc9198c8d54547c8c6a46901564540ef63a0ab22a0704870f66174ac44680d990fff07df3220c90eb231e168eeeee9186afd546cf81b96062522481ffe359404932249d136e488903b2b22551b340ddf0385122c90e508da60369122b03da42e5974ac0ac642b1213850aa4e95e08028fff05a38316c3c0a39dd46c32361d0d888cf7033e033ec1a4c06c6034901a500d400d4e222503dd9090c0484118a8416839311a2174acfe4e14dc053a244523ffc911848890ecb284305a3ad0c87ff87b49aca0bf55124c892746cf8f88243a43ffc3eaa86b546b7235bd19ee0cfb033f0349c1a7e0d8606c7834f883fc1ed21ffefb7e0db406e50200a125508d8b67b57df48671815814707b560fff03028fb7e41241cd51cdc8d9a06cf81c281b3c0e4f7353485d240c23dfe42e41e3640c52061092a8c9e4250014800a42049c0260120c50c8a067a051d0f6ac6074bd9e06cf82499124e8e4702e4a2d9e42342cec32241005902c30a81b8da1c291c2c870c4386a36680d9c06d106d30376c0db80e6706f30e6d108f8bffe42100144427043e5d0cec46d945fb828dc6b280927585b0fe4c8d108ac646cd01544ff9d20490e14870c4386a36680da20da603930399c1bcca346616ce6a217ef12ca902a8a8f6c5306051f2f481318bf361a82a436298200b1a21158c856246cd02a981bbe0416442f84e185cb232791ffe0606030481828182c0c17065b819701d4e0efe03cc01f181f4c07ec05d3017580cac065803f42db540980471c076731d8c146e3e9423f431fa50cf439e78fc525be1fb7477523f103f6d8f9686761867c79a8200a19e87b7444a753560367c0dc2072e039802499124eb43d1a6dadb8d0d9c0dc7438a8366869b80710020b22a98083c2b7e08028fdb433b11e691b7e86e04370a1b891b3406ce06cf81b441b8e06fa038a01ba00dd80711037911ea4082c8401424ab129d156c0548057ba2be90b80085a1a6d8128509bcbbb009a10495455302afd15be84510250a2568894e855902a1015207aceb8340ffe2638c3dac1005124c89275a1e8239c0fc0bd675c1a0e7753c0a0d87433e01a800d5006b123c28105969b88907038aa1b39a6dc1005154c041e023d01ed515be8c5b038821c451c4c8d9a036701b441b8e0e46071fbe31824aa1b311b368d9e46cd01b381b3e0dbf038801c540dca09264493b1d90094284b404b30afb9a6b84958200a2fdc8e3c0fdb5838a1ad51ade8cf7033f028dc1a7e0d3e12df11cdc0ac4bea343662366d1b3c8d9a03670367c1b7e0ddf039101bb81bec0e5f037282499124eb494442f0239c0a8405481a2e8138509c489b64264814243d361ae90f6b04014385238591c2e870c4386b1c5d1b3406ce06cf81b441b4c054202a401b301bb606e206f302499124e84e15a6dacf74085c0484136d067a051d3092823211c590c8a0a3a04ff2fb7a2540e1787eda19d8146e3e942371827f86d0a09264493a6c890db086da46cd0367c1b8e25b91b3221ef117ee0a2e024aa28dc13fc39e223718da146c3289275a1e86c8911ce381743f021b610db2b8340f028e7751b3406ce06c3a371c0e3c34db433e012680d4006a8035881ed518b6f8c60d98a06704932249d7b7885487c4105c642a485c5a25c1187db0d51b4914760ee703c703df88c4804c06c35040145cb31b2915340a9b077781f000980f0d28d8a8515051781e280f63134a8d7c8756078301e700f924620625baff6824aa32798d0c85200290814880ee80f1e024e0130008823594051b8249d8d1e468846cd036dc1bdc0e07038801c888d488551082521521f46410058d3005c842a411a50157e8ac6455b0e9590e508da603693596985b01529170c46934553047c8200a2afd0aec1f9415bd070a46cd01c9874ac30b67f270d9a03662fd3836601c99804410058cc084f8027c827d88cf08414075ba3b791db684c102200227c7a92e82608028b9663330c08064588d9f03788385c1c9e3008426302638131e0f0e475d2110075528a8609bd054902608dd751d740d9f17f736d5a32a21d001dac076c02600f4410b4804411c8283ae96b8ec5ed67590401424ab18bc8c8888db0238811c81dfe46214260812410dc28d9f036d03b6d09fc86d28c408400440703a988c7a0e7a4260bd2fa30f8c8b1634e8d9f070b838bc1c6c0e3a07278c044162e45ef15e41154e28f518a90e7c4622073d312de293518a11dff18968c4a88db02204621a25bc59282600c0816b3c1305be15163c75bd1311151ed876825e0b96470b8393c3c18ba5604cf059f02b1415100cf21009439aa36681bbe0dee03950bdfc27541005172cc5fa454d02a6c0980044107a3227ec146e0585055fa1c291c2e8d9a06cf81cd42012eca6121e321a0b0b17e28a521b96098004412262228dc1e1cbc4b44fd833bc0cf2c60a172c85596dd93d1062f3a3e6966f28d9f070bbbb4a2f201e485fed13120802849545cb232796040322c46cf81bc41c5e0e36071d01cb80e604593426302638131e040e0208017540bb0381b22d8116c90aa20b671e19a15640b18166d42cb223d80c6284a1433c81990198c05c01ca72c0a11c8c86ce036b037bc0e2208a74f9e213a115de05418a870b171cd6b834a2d6a1238091aeeba8b5085511ccaa59b50b38f0ce092a8c9e458b8e0d116f6055904878121467bc84a1464322db819de066e02e3316450e448d9a06d78231d09f87db65acf1312604313122170313c0afd0401424aa1050082a04710239024e81276073e076b83c1c081a093622aba2d180b4804c0051b9156009228dbf437021b850dc48d9a03670367c0da20de7039301cd40dac0def072b0391c0de4070c08048110474ac4563457f816083be21de6172cc55d03bcaceb0161e41b41dbd0566022a03b6d80a604e5824f09fb1db70a370260114790a9114de151f14f21ffe0a96074b81dd41ddc079007bf83e780fa08fa603ea813008a7a8b4617e8450e824aa2e390e448d9a06e381ba9da64bf4228f4bc3889da840042e52130a27a41005092a8471023903b5c1ddc0b560248a36fd0dc28d9a06cf81cd41c8f13ee1b3eb3da74ac44a53c190740074b0fa0d15fe0582074d2cde56040c8ba8a3284c203a001db00f2113b68a24873e074b0fa0d15fe0b5617fb3617a285a2a581ddc0b56051b811045c6913ae146e0401424ab13e108e20472076b82d5809228dbf4370a36681b3e07350723840240b0a1df11d8e8779a27b44ed857fb811820021729130c09870262013141e3e080602e844ec85ab3d10851b9df0822082d5973ac367e13fc10057652bd1206cf81b841bbc06f107278e8986c3289274270af4c9f524100108040404021a90cc88bc068485378a7f8b84c10055eb4125609800441074744c6874dacde51b3e0e1707278e9580ac48ac642ad41b383b80c121d8dcf531e884367c6ebaebb20e4c8e4f4394236681b3e0da6036c01b940da46d0a6042854917f7b75d86dfb095437141305d1fcf581e88410018958125209f81eba137c90d06ebb0499444ba257c106cb7fa1b3e04954372c4a29e668b96a24f07d562504391c6eba419e5eac118e76cd06b546b721ae119ee0cfb067f81a101a3c0cfe89150a6f053b029e82e12978606c7a1b2519f60cff067d01a40231cbf02091207a861bca2bfc86f60fde433b10df41f74be8144fb026dc1edc8a2f2233a2fdc60ca86b546b7235bd19ee0cfb033f0349c1a7e0d8606c7834f883fc07e159ef215641c6e97500ac5443c46dfa36680dfc0e3719ef01f85168e1e05062d8e7752d240d8646c3a1b1119ee067c067d834980d3206c6034901a500d400d4e04e3111281ef4b9c0872504944327218e070880ca742960a10d148e049942408eee10b7829fc045729de84932249d11f408e721d9236681b6e0ddf06f701c64605a0c5b21f6213b0881286ce06cd81b9044d007e15c1a0b3903c0a39dd4b49036191b0e86c4467b819f019f60695069d81a840d6406c6034901a500d4006b106b3835dc1b2c0d4e220583de93d3604d613931b4982e530e1c327437f80e3839c019ef03de90fc2b8340c7c279a859c81e0506c32361d0d889692067b819f019f60695035081ac80d240694035001ac41ace0d7706cb0353a1c641251092a8f5e61e92366d1b3cbdbc43670367c0a88071c037a8cf7809ca07e15c1a0632073ba98e3423e2125814b4094f0c480e79509927b720802c3c1437221b380ddc071c19602cf78102e048603f0ae0d008f88f7a5ceea128814ac624208028494424aa89a00fc2b8341ceea638d12b40496052d012853120047a0da60f7a83660371c0dfc226803f0ae0d018b62ce40f028e7752d240d8646c3a1b1119ee067c067d81a540d3206a1035901b180d240694035001ac41ace0d7706cb03538138c438c07af2638d08b20a5a0f9121491421c17290c9c84ec1ce003de90c7038441d712329d183e852c02f10a10d0b248a473d0905821f338768833d0f6e864bc26dc85dc856607b730dcd13ed0dc60ed0858a7cf5436d433b106e50c0a3f7a86b041b94322828bc86c084ec21b230a4183d25a4a7a723c005b8105a4a19f43d79630831880b49106c46634af5621a5bd2e85fb818147a722f561e002dc081fbc9692051790cf81ebcbd2e58c4035ed0d7c8d7f467b819f00cfc0699069b81aa80d8c0d5a06a78271a0ce412510c9c84ec2192a25680a6404994523822588092c32607bd2f78c0a582e0f031123078194e86c646c7233dc0cf806840683c217826b3ab282c281255860004a146e3a1b910dcc8d9a036701b441b7e06de06ff01c540e380e1f1b0cae7000aca0f7a5ef18cf780fc28488431c0211c69b8be9e4647ac559184e0b77062b811280c42aafb452bae0fa17c0d865124ec2f44391236687ace86cc5b7b0dbf46cd038dc67bcf59e092a89274254823d80b8c8b7b70190fba5f40a27d862c8319445878ceb00cec07f160dbb0b7917ee24cd1a4885a486bf2d80e6cc88d9f03728391c85403619447d09334092ac2bf0250a2db80b8c8f6e616607d54692216926bf306b546b7235bd19ee0cfb033f0349c1a7e0d8606c7834f816f641fe0fc30495432721210090a04b407bd21f850b8c863805b38e031168e3065435aa1ad91adc8d6f467b819f019f6067e0693834fc1b0c06a206c7834f80c90c0c6062b027fde95410051b7e86e246cd01b440d9806f20386013857ce0be0208028b96454d02a6c1f3e07d478c9040145cb2159884ca8a9a054d81d301f3e07d407d7015850e148e1746cd0367c0e6a100902c2bb29824aa1939148c0a7f05270293c09cc1e405eb3212855fd4866804b302d780b2804f6464d8309c0fb09f55568e035b90c408cfb060f20438200a125584a284460447824fc0eaa075803a2a3a1d6f328d9f037c0395c1cdc1009824f0d9a036881c980de5014e849e85857143424c03d703d7a0c35075884900f4e03d4418685cb2187083808d9f037281be01bee0e47072b839b883c841e920fea15100cf2100945d3906e5184c1f55435aa1ad91adc8d6f467b819f019f6067e0693834fc1b0c0d0706c7834f8092a857202c29085d12b404a1610a813a983ba894f04ab0249d0b8c86e242bd28de824a2fd7024cc1255840609d74267108140b8c84a902da8249d0dc086e2436701b440e10070c02ab0ac685bd907ac3f0c1255139c094f02712f5a4493c2d1e06341614765285c860a722dec3eaa87e1435aa35b91ade8cf7067d819f81a4e0d3f06c30363c1a7c0b4720630f6e868f233ec1adc1f5520dcc18685cb232790c12060a060b0305c83ae854202a2013d909d48456022408cea0e18495824aa2e59193c8684467b81ad43eaa41b920c3218240c140c16060b83d391fb6867a20e02367c0dca0585135607f1c250c7df4200c1b310da48d9a06d30377c0e51014e1fbc867a829d074507af0d74c7abca9596f1415485dd41f620c3506410c8a1f5558c20cc690d6a86b646b721ae119ee067c067d833fc0d4a06ac06bd81a700d340d5606c7833fa072412510c9cc184206b2159014b40a5b024ca329d112c0c1e02d90ad685ab1063462c8ceb20acc416c07ed83f780eb407d807e7016146090ecb2080088b6030c02339119e889602250c559084c084e20b6a33dc0d4a0d7b031022b38183c216c57eea1ab90a680cff069d2dc3a0960494824aa32790cf4416320a7a2d6816b607e403f32f218200a2e5915340a9b020882ebc0ac2870a438621c351b3406d106d30376c0dc40e6706f30d8657368b07209c341374200a1d6073cc87314399239991cce873446cd01b381b3e06d106d301b301b8e071e03828391c0de40dc610fc813853fd0d866080284956091a1118111e07550743aa7051b3e06f8072bc127834681a641a6e049944e33b8a82c28bf3d21cc8a4f5115049445cb23279614c8609030503058182e0f4e60850bee9821e08ce444b011280932b15644ad0211c0b0a60fa0800842418ab220b80b0ac5320b94868d4347234791a3e8690467b819f019f6067e067f834fc0d4a06ac06bd81a700d3c0d6e069b0355c0d9209c6207905e5053f417290c9c8a5b052b0329d3d360c1e03102276c211889da02f002ef826f41ed60928864e44e302d586740c0d6452d0296c09328ca7444b03078119c89db0c410400424a229f981948459045b022bc09328564040b212980834856e080088ce480c21129df5c193918b70172092a897704bd84a1824aa3ffc806a0fd6433b07d5517f606b5435b235b91ade86b8467b819f019f6067e067f81a101a4e0d3f0352836180d380d1e034d0363c1a7c0cfe0b49101c01eb6b31a43d32271813f6408004932249d81204083452d0295820d68f764251012100942a31514f806e5820021344084c04e1440b2377d105c082f06cd023397af684590251106b880c2659008b241ae1b7e86e246cd01b440d980726037903ffc09c2bd32026883dd90f688a56080d04b98823413f0744c8d9f037290194124e8dbf4371236680da206cc76810fff03d33016c1f7c864e47ff81ed118b60b470fb3304a95039014d1bbe86f246cd01b440d9806e24563404b172d0b965eb3aa81c74ac3d7646cd0377c54ac1f1c09c505ca4327229f9508606a546a7a33dc0cfc06b5035e01b181afe062143112ed145cf82e1802e8a329d17bef51a0b948fff0322828e87d7409b703028fa687eb6c0024537014e80a7816924346a1a391a3c8cf7033e033ec1a7e06a2034f035b8800a88e7200483d6d09f828da14f382499768808fa1cda2326d0f688c670314900200a0c85d14f4da2f7828743ffe000417290bc00bbe0a110fff0493afb7d46d43ffc7f8684ec1f6fbff88200a2e59102e04200270217e44db41005092a8b96464f2b961537a28da17150367c124c8927437a81be00e000e061fc9813947fa4219314f9ae6d1193688f7023d0107808400421118aa7fcd0ac2896706cd017e07350872605dd219900bd2b25e08028495464f2241c090c042e0250a1385095006f242a521b4414ce8e67066fb9b487ff83d6d7d3684fc06cf8a36853ce0df7070f01c580e420e6e04932249d768808e71cda2326d0f688c671f51018a47f26fea208028ac642b12108503ec10051ffe05721f51815947ed088f7023d01084462aae11169282b190ac28f7642ba014587f1a8a6f0b84aa7f4c8cc10050e1ab1f546d3010801bcc138a092a85ca45cb232791ffe0fb642b28fda1105c08f7023d08c555a4a1ff344ad0259861508d9a1f4b829180cc80726065d22ee90cd00bbb1df5219f01a0e0685035d01af85c048bff42f701881183c431e08028b96420b2c7d40858085e02170fa5c0ac284e145eb882e46efc2259701410010802849545cb232791ffe3f1842760fa6d09f80d9f16488a36853ce2e2a0737012855c2209264493ae8b87688095a048383dd911ce30a85cda2326d0f68a9f3428b0291818ce06290332020b811ee0420065d27fcd09c4863e06cd037990e4c0da605dd21c3417763ea31df5215c87dbc0fb6433e0205978008d07034281a8876f88a6e05378b8097a72089620d70fff07ada42ac2d240fff1f7683ed97e003d2e46bfa19f81a9e3edf07ff8b24451b42e2a17088e8b81eecb9a843da2145814ac7ce6092a8fff053b05c250d8c8cf7034881e9913f62c91146d0b8a80942892744ad0239c20d6889602d8094e87ff82c1c7b56371b438521c310e1a8d9a0368836980e4c0e6706f30a34513f61e9a08028495464f23ffc5eac203d501823ed90c180c2705838c0e97b5607a646cf8f6c813ee06e506eb037dc0e240e3e04932249d59223a2e0250a7901368a04b4032a010597cfe08f70210816e82b8c152060568735439b239b90e708d9a03670367c1b4c0dbf06ef81bb81b3c0e4f06e702499124eb0130200afa6c457c904473d70b076e370495464f233780968170a0802842c042f057c827e393f95618a81c5c84b986172c8bef02fc0afe85cb232790c120c16032e07cf10e20afc40e2504411aca0d865124e88f718fa82b194102b1b274ad0ea603ab2f4483b421625f3d41005092a88a6022906474250c3279188c0eae03c103cdc0f9007d507eb81955f33c8599689c1005158c842209c50ac642b12138509c4885f02110416851b83ffc7bbc8ce702a4019e81fbcbded447d0f7dc124e88e71f1006c897c2e86d8436ca1b691b6cafa606cd01b381b3e06d106e381c200e3c0e1712dc81c9044d00f7a47b721f85145c0c5b05a3818e00c908d8646c3a1b1119ee067c067d81a340d4006a80358835787c62847a165e21598f9c41251092a85ca4250af5ed12b404b40417012650b8c8a4705af02dd90a10859242b3017902a8412550d988d9e46cd0367c0db006e502362f3d046d46c890db086da46cd0367c1b8e06f112dc889a01ef48f6e43f0a28b818b60b47031c019211b0c8d87467b819f019ec06a1035a81a803eaa3d67429b014e40f50850e5d0a1913824aa36fd0dc28d9a06cf81b6808d888da5d0582598b78424991b7e86e146cd0367c0d98e86208028ac642b1220fdb274e6ad0d7c867c062d83659e93cf77013fc804a7b783dcf0493af700124e89fe024aa6c893f420db64250a1b44096879da0dc28d9f04ff102786e3a1b951b340d9f070781c281c76072216c38b2f10b92847a16ed0dc746cd01b6013fc6c8a0d9890b469290495473321cd13fc08d9f06d30391c1b8c7efe1b7e86e246cd01b440e4c070c169abab985cb21b310da4a1d046cd036980e140728169a82b190ac4855202fc0bba86dfa1b891b3406d1039301c31cd4c1005082c8aa6055fa1c290e188d9a03688371c0dc4ac66124cbd8a437121545ebbc2e59124c8dbf4371236680da206cc0717038dc0e1836f0458b82afd0b428bcf3c4b0401424aa1b301b8eb62a51b82afe0d980dc703930e958744086f2436881b88124c892751343d6782300161823641bc90da21b8a0b1ae05e092a86e50382838f81c8e2c9609433d4c7aa7058a028e3a3c82c2bd5897ab05f19e00426e97a52137275d8affe06cf8385c1c9ee9525dce0a3717ed227ec0b0a2ffe16bc87a983228f51509f0f1a6151c10094b8cacf6862b8c8f82c28f4f5146e3d1218240e9347a400b47704d3d3a451b8c121defcf4cde9c4efcc327428dc60903a4d1e9808241c0bcec81b0bcb93427145f19d8f482415d34e7e1e934188920a0060e060f2b1796fe8ca782002b5042e54e9f980d4c8b160400d9f070b8e9ad0a8ae92a172c8b7b02e421c891c8e8d9a06cf838b81c6e0726070b82c5dde048615770426ea1b3cafa877b53c5a467382a380a901009433d033bc0cf20735439b239b90e708d9a03670367c1b4c0dbf06ef81c280ddc0d9e07278373879e68aff02208eaf42e5aee6e129e7e8a0b94864e5e6ba311c0c480652065301e040f3807d605cd019400fdc8c8e46c3233dc0d1a3ce01d1f8ecf84fb05a48772c84311d2b0249d744004e1482239ee8200212517996846e0238024bc1dac077603bf076996f741338133cb49e0b94864e5e5e23038181e079907d383f690c3c8d7e467d81b105ace2ac312dcad129e59213e413ec3cb41e5aa3ae908805cb65fa6f27e0802bcad172d040145cb2f25879323caa454d02a6c75401d8a794e8eba422031828ed30ab0c5ef63ca003b4a3af9145ee05e0b14e0826090858a0f062e95809c2af920ebd078e07bf0e65875fcf2350f1c0f7e07cb27698124eaac317d48239d64dcf1b078003c6b5e368f2180b0a3c463b4d09761e4181e797e9c14642cd839d81d7a0edf8759cad2e5c9c0ed2c76f6048c467b8ec05768a0621431121ad40d7806c60f462ba0d3c60bed60b0aeed20862f18e78d0172d02c2b6178200a2e5915340a9b1e188f9a98c10f1810b0aeaf60802892744932783174ac04204a613ab402448ee6077a83c431e1823b580f1c0799075d227d878928431051b81614756a1fe576533c0003c92161062c833ac0220b5c78200a2e5915340a9b03bb03df81f4e076244fb0f0e1e1a410c5d5ecf001086205851d8e0abf87cd21105e18ced642e542c3d8cec1615df44f04c77ce3b56020021729758008cf422c01168614a3c17467b835ec0c429ff0430a836390d9285d1433e033fc5eb20d0703483c018200233d81a0c068d78030400433a814f82e12a94b1d6001b191b1c86c9467b819f019fe0684068381a40119e8458022d0ec1c40b4bd5877ec853e0b84a1b190d928cf7067f81a100d20bf020c9cbb664b4921a350d20ae38067b833fc1af606c93f932f6a5ceb042662ad06940350191e9df13be083422343d19ee0cff03603b4597ff2d679d5b9da6851bbb1b97d52e7584fd87a988732172175d21256092a86cc4c1524e011b3404b4557f0aff1d762367c1b3c06e106ed01bc41c2e0e4f07330eef40ec40eba0ed30ef0c0ed28a3a77570645051b85cf173accf796de085f541830582776d07765acf2d0c5421a2968c71c14b80b7812ca146e3bb34220babd9dd7bbad8242014c028942299dcf41104756a5cb6773e9da60493a1005172cae1f44fd8415461048c9a42e9017e409c0842009a11da677390b6e052704ac9dcd2e759d2b3ab984fd8c6307a3c1e700facee221b0c8d874362233dc0cf80cfb067b01a341aee068606bf0bf01dbfc186014b413c2146e04411dc1a19147640b9d65bc01fba0800846859d708cf860f86228352ad8add9f4b418200410010928bb6b02462245d11fe047e040b211d00932868d467b836180c92864a46379e6b8346233fc0d8a06495d84064a83272bd5876b68cf70342035ec5f80862243482b8e0183c485e0d1a06c675a30cfe50182bd65cf545a490d1a8d1e4348233dc19f60cff06bd835b80d92801212dc12861afc86c0467d833fc1a2c0d0f766b33be0c4307314733a36680da2072603793a208352a35391a9e8cf7067d819f819ec0d1606870245d766012321b3e0e4f07332d838200211a1119e88362af73b2946cf83679d8fc1c141c8e10e642e421255193cafc7488ca19c8e8b427ec7a7cbf4d7eac5a497e041609d89cec2470bcebb11b3e0e1707278ec495b5eba5602aa8ac6833b3a2f8200a36780de20e1707278bb74082cba561cd904e086cfbaec86379e75824a212650892105e4232a160422e412510c9c868d035201265128e3ae743432343919f6067e03620353cefe41a250d189e8a067b833fc0d8a064a4f411e6f824aa1b941c8eb9965f9e85c05be50400424a2251808e8157b08cb040042e521939187cbad7080d01439194e85f1026a23359d61412510c9c8534052b814b0758212660c9cafc0574297338200212510d08068902342233d0918891744a3020d8109e095f213f042a166f269d194f0581045b04600467c1005172c8a9a054d8abf85632e97c2b141b492f4c5d6213f63c3a08c83aaf754b0484049325a342894110013fc21b546cf81bc4146e5cb64368889f036ca42704e7c1005172cba85454d02a6c5c9c09fe02201701824aa21fc157e97014385238591c2e870c42a2813f81b3406ce06cf81b441b8e0735036b01b681c8e10e6437101721124e84a92e230a37748121b54fba0367c1b3c0e171d35ba7c860f0149135b41005092a8c9e57f2280c90b800b7f065d22dbc09428dc746cd01b540db008da423627e7db79c100573c8ba4572970ac642b12e98d08440bda5fff04015d2e826fd10be105a0802ba55172d0b965d2b02b190ac489bf42aa817e85dd49b585cb415696a3c1005172cb9aa569a81568156c2d69158d2d8246cf836796fdce69c64588d9f06dd01b85c0fc2db815b6089b08b58d93c55fce8f5d1f41629d1e427f97b8c2c39cdf427f808802fd620690d87433e01a500d402d0d0f6d053505170146013bc968409ab37026c77049544932b245cccc1e99172cafb044cf013685dd436780de20e4f74410495425f012f0250c13855f24138a092a8d9e4bf52367c09346f123e36327a092a86da03729ea9852f9706820021005099204ce02842105908f20847102d0a2f0ee104014216112082300235d0db08db646cd01b440e6a07243be30b965cfd02ee9135e09e75899a15017d041844133c13a60a901009424aa1cd50e70967646cd036980db00dce728504014493296e4085c26da19fe06152e71087e3f713153092b1fe21fbd0a4e139f08da4b3bb94b839121c911b3406d106db39c88327219290c92ad34462b2d079cea0172919fc92492e7305ca467b233f919ee0cff06bd836180d7006494325279680bc2488a08d888da444d8227808029f8e092b0a6f061d84f1826b0297c513427f80a382e56482aa393d0e508d9f06d3040d10da479060c0a051c1935085f0ac50b7b1c9ca15657b3c1c985dd42dec0ab22cfe0b00b9460b54b5225a6ac0160a38a6fa16ce05c94391239191c8e8d9a03670367c0d980e2e039301c681c2e2fe06025096709430440028e17a797f02e2385b3816a00aa20b2e495c10e68200a2e59193c84401cb587ddc3e6e8cba46cf816d81b3c06f1072782e3d082c9e2c445d826b80db086d946cd01b381bce06fa03888e5c409c809e742a00138554ac59e6113e2cf64309015000ae0857813dd0a660200a2e5908801f3746cf836781c9e04164f16222ec135c06d8436ca36680d9c0de7037d037bc13ce89ee4272230d859ec889f05dd22a180c22099e13af049542e4a77e18a6c12550b9292c7439121c911b3406d106e3836d808d888da445d11f686cf01bc41c9e1fc8482a8be48270c1698834419397250309b03252792418ae0ca74f8c2363d0d928cf7067d833fc0d120cfa03482f7486c321b153c488cf7067f825bc19ec068c3e8f0dbf124f3912092b0d8646c3a33dc0cf806c606cb0e45518ae05245939064e5c248ca782da2fcf851b8be9811b4846c445f811782de08d9a06df8d865124e9b2244a7968b8200ae13c5cb43ffc0b1a0c5b03252361919ee06c61c7822a581d2e0eee03c803dfc1f3c07d047d301f54098209fe71a90fff1c238e3900ef20792074d83ed91f340fba03ed01f040fb8e3560c9c8fff02c00e134194eb8d3422101cf80e800e8f074b03a7c0ea28ea70757013040880e13a7092044004bf8e25908028b9645ab0e30d15340a9b03a603bbc0f800f9f03ea03eb8f6ec3279714238bd432e01d540f00e236193cb8a61c5b8e2d5196c0758711b0742078f388d824aa3279715c388d4290014840a44be42080284954223022380e8a8e874235243c9bccc100508280f07076f2e23c76dc1255193c8b5a05ad81e540fc807e607ad21e950b8c90ec6f330fff03f401fa81e5c07d107ada1e9908c0168f6f330b96464f22d5870ee8bb6030481828182e07ae47a727ddc6e86af78451b829fc0a840d9f0c798804969280709070bacbc85cb232790c38385342ee02e9c0caa0f5e43d427ddc08c0046c436c21b650db48db646cd01b381b3e06d103660371c1bde0708038f039580dc20e1703830309816ac0a371b0cab2f15f3c854443f3040145cb22d58709c898e2d1d0b566c2f064e464f8149016bebe9e3dfe0c2f3e2b09fb04ff0e0d4763410010928864e464f8149020348a57024ca11e00b62094e4f4ba53c9106e060d133505821d770fff05a383c9c0f9c0ef6074f03ef90fc007de03f083e180980382416b38e0746f163b1e1b3c8d9f0737040257ff4de297f141520150edba20b04361a0fb30dce4efc236980e7040261ffe2f441c062e045168e05851f7d363b5b81016141ffe0b071f6d0fff03f8adf0c0fd007ea03a903be81df60f2e03e281f441f8c0fbe45a38b3905fbe87a65b1dad8e85fda062143060be3c1b0c8d8743622802c31f40c2707db233dc0cf80cfb07ada34181a7606a8035881a1813ee0441024aa3ffc6f8a07654b490d26d12b40a371aca0de651b3e06e5037c037dc0942897b0527022985922892744932275d0a8408e7026486d140f689b495156a1424280425fc6f347cde0882df066040bf82080284955bd70de6108e20472049d812780f000f07077b22d1c5fbeaf8f03bca130066f28d9f037084908200a1255104c0827049f024fc0eaa0758074f22d1c5fbe8e875b1dabe3c31f40e9b43a2a27dc0980337946cf828dd67b4de1531f4363b45a383c9c0f9c07e003ef01f841f0c04c01b0ba27ec3d2427f9b0bc2a38201296f4449327e7039ac1005172cb777454d02a6c0f800f9f03ea03eb80f9c8b4717efabe3c633c3e6a6ee28f2745a38bf7d5f1e04c06b8f375e4547815146eca8400424a211b808e00ee6077b83bf80f04b8926ec48b47027e07ac9b1dabfb46e0437452e9f04c06ead0495464f21b941c8e106345ad02d6c2e2c1255193cb7424290814881dcc0f8643d522d1c59c82fdf57f6818855f1e0c271ba181d812d2409b76b7d046031ed0c9e5b84a19680f040f5e43f0a2d1c59c82fdf509101ea16c76afed0310a18305f1e0d86461383ee919ee069503508dc313eee04600f9ba11b11b3e06d8436ca36e80dc20d9a03670371c1bde09b70f4c0dc5c7bd41005158c8562455320b7824aa28dc6c328927447d0d3a5093404b4023e217210a88be7a0ed0969204dbb6169b81a1f79168e2fdf57c78db843ed4dbe1b0bc17290c9c8d864362233dc19f606b50363035f85e9c18860fc08b4717efabe3c6dc21f7215ec0455441f8abf8200a2e59158cad6b0ac50abf42a902ee90beacf7a124e9166444f0226c23e413f87a7496e40c88afae6daa36b6064f2d8a5196e07c603f60dadd0a2a04c0024aa96f9b35c2e59193c84f8027c827d86c5287ae47a723b390c12060a060b832dc5ef0889f02608367c57de8d9e036c21b651b3406ce037d037bc09d48544053f82938221813da6d608a8f02a40151413f6317e07a7318c85cb232796c528606030481828182c0c17065b83a9c1dfc079807d302e980bac0656032c01300146e369b433b366e9b368d9b90c8a367307672d9e40f5c98fa1b44a1b311b3c8d9a06cf81b601b7e06e5046d2be70f61cda14687a07e045a3b63b8200a12551b7e86e146cd0367c1b8e06da046d211b1113c089b201d04ec0f9ba367c1b3c06e11a1c343399d60d2440f5c96921af6361398b20fdb824aad9701fb6867a03028d9911b3e06e5072390678200a36780de20e170270a1589158c885f5043365146cf2367c0b48364d57f6863e823a607ae5b1e87cdc7674d93131f4d93608d8885b082d05a46c7704955a4881eb923a6363d0767278b13e8406d8436ca36680d9c0dc7037d01c45a13416906c70064a462b018b1368c36190d88b62d467b833ec11de0476067b01a182f70118e119f0d86496f233dc19ec463a092a8c9e5b0ea2d6816b6362018bf21719151cc9060a920546192085c59b0d21518632c418e6b162e5a09800a37124d0a37677f35f91b018d74d172c8c9e59de213f0146e0609030503058182e0cb705d3017580cac0658049324075a29c2e59193c8c4e0627818a00cb40f5e427e028dc698ed5e6172c8c9e5af6a1898189c0c4f0314019681ebc84fc051b8d31daa3cd74d172c8c9e59de213f0146e060a060b832dc0bac06581ae921b311b368d9e46cd01b381b3e0dbf0391037d81cbe06e50493ad2510a84d1760f5ccef2172c8c9e59de218240c140c16060b82e980bac0656032c3453878f01e540f340f3a03c921e2164588a37027e1fe5824aa2e59193cb58d4290014840a440f8f03e501f050f548a37027e0bf551b3e06f806fb8d650124c89275acfa1b310da48d9a06d30377c0e140728152b02ee90c08b7866b300f864200ab3900c428c270da2b5968200a2438082c98c80f430dbf4371236680da206cc039301c318044d6190fccd1fa6458b1a746cf818080c0859f6172c8c9e5a3f21898189c0c4f031403ee91ebc8a37027e0d31c6a8e092646dfa1b810dc28d9a03670367c0da80dc706f781c441c8e356b1a6787e18200a125559c80b470311284880c18064946c32361d0d88a00b067b819f019f60d06035401ac40d0c07a847b72316c6936895a0250a293816dc08a604eba17190ae084ce02bc815d8082c89ae08610495447d0d3400fc2b51646dfa1b810dc28d9a03670367c1b8e06fe037401c681c8e302d167202d1c0c4286225091019251b0c8d8743622802c19ee067c067d834180d2a06a1035401ac40d0c07a847b72316c6936895a0250a293816dc08a602e4a12b10a841e2b69e904014493a239c69a62ce405a3818850c44a1220324a36191b0e86c45005833dc0cf80cfb068301a541a7606a1034a01a800d5006b103430d37c69e88509024307a6c082c882e0c970f6e87bd2d3a51b8e86e446cd01b380e4434d542a10b29d16dc17260928849542e521285455a84a204238126514ae19140a1d095a1a4daa1207b74b8ac200c12550dc807110250a2db8129e15c20dbc0df6696f20815816a42cc70b4d3311b7e8d9a071bb3de8493a89a10dc886ce038e33de83662366d1b3406ce06df81c880dbc0df606ff01c70124cb49442a1078ac1ef4b3de032721f8559c80b47031c063e10c42862246c32361d0d88a00b0613833dc0cf80cfb0da2834180d4206c6035401ac40d0c04884c8ca256819ae11cc024a217290932ae024224880d50bc41542092a85c8425a182a82e5219390d1a868e468f21a4119ee067c067d833fc1aec0d7b06c3035e81adc06c90310a18893fe0cece172c8c9e4b490cf110c12060a060b0305c196e0ba602eb019580cb007dc43d7228dc09f8345343662366d1b3c8d9a03670367c1b7e0df6072f81b94124c89275a2ea15080a6460aa092a84f6427a26d1412cc04d61156a32180ab20b7b542b34334360233fc1a1e343b42a10d0e108028dbf4370236680d9c06fa0388813d909e88456042d02339082c844805530adf84932cf94493cd0d51b3e06e104932249d67cad0d2607c2ce40fc1049543112d0591b7e86e04370a36680d9c0d9f06e381be80e220e471a0f817250b908b6e0250a12d8096a13da08028542027b213d110b40416455302b7d08a43d3a0b94864e44932249d67a8854219eea367c1c2e072e0398082040c6033e503f021908168e07f25091019251fce8d8646c3a3ff819ee067c034c81aa81aee09c7056383f7d0fe087f443faa1fd91fdc8fef43fc21fe50ff48ff647fba1ff11ff48ffb43ff03f990bc24a160802890e1134210591b8e8aa6020f2e6785bdab1f824aa1b941bee2268027b26d1409e88966026b22ad824aacf311b3e06e50723817250b908b6e5ad90e1716c389ab01e9c983e4fe381218121cb29e677807da07aba28dc09f830485ceb06b503631ff0824aa3279146e318c45ad02d6c1eb485c6427e3241973e0307d0ba2865e05ef8c8f841b810a040b413b06740860603aa03bfc0f320f8e07d383f1c1fae0fb74587b23099c981f601f9c075a03c281e781fb60f9707ef03eed161e302016b3b1948200a12550cec318418c405a486634843118c58161466d6841204130209c127c093f074da1d540eb0040c049b83a1d146e09fb19bb2367c1c8e0e6e08049df185cb236e80dc20e17072787831124e899e023e22ee90aa26332172c8c9e598f8cd95176e06596625040145cb2cd7115340a9b03e003e7c0fa8319d1f350494424aa2e59193cb31245db018240c140c16060b832dc0cb807dc47a7228dc13f6333e46cf81b940df007161992a10010890082f02752c5590a880847135618468200210051b3c0dba03708385c124c892750408ccb0119c844804178c559108e04164553010818814125108b208af024cac5590944082e08f908ce422b0116415f6849942e0177f8200a10540f0007794587b312824a2233d20c008af024cac29420bc1f5527d10401424aa3279086232e84238811c811cc093b024f03c1c0ef28edb4248228dc13f60dbf4370a4171303a8d9a06cf82e180b6c06fe039a81c141974877042df019c819bc0a2f062d83bd9144e054a45a381dc9148c0a56031c2d268200a2e59193cb24b42ee01898189c065a065b02eb8195e0fba43d4228dc13f632bb46cf836781b7406e106ef01bc41c2e09264493ac9c041020f6e59602205c121c0486023e21f851ef484a205a3829580c7018904d930401420b2631908400484303f0495430e01b940dea06f8038b0391c0e5804e5061b8ca800b9285c8581f02db80fc284a145a38256809680926437121b441edc870c05178c9c0c71c10010802854202a20c9f4119c84480417813a9139eb156430601324099c0847021303db9082c86cc46cd036fc0e14092759380239c0c448d7b435f233dc0cf80699069b834ec0d4009c6202d0494424aa115808b204994251012852dce84b402e322bed15b4056c09d50401424a22fdc3eaa8562456321ad50d6c8d6e46b7a1544154c0cf7033e033ec0cfc0d3f034e01a681a7c09c6055b010590d988d9a06df8377c124e84e142712239c3fe684d1026483db9202c84a231930495464f2c90116b40b5b03ca81e950b8c8a3704fd8bf58723cc8e51e3c079247872c8b1146e09fb3fcb323303e083d1d146e304804fdafd798f2842246456302019162367c1c2ec47a1cdcc65e08008495464f214800a44049c03d0a28dc13f62fd546cf81be0641208ce4224020bc09d489cf440b2183009920426031121ec51af686be467b819f01a7617ca4f5fa1a8014ac1e9b359b040045cb222bc102c882e18fa8c6e90c04060405dd21c990e508d9a06d3036dc1b7e06d204932249d410211f208028b96438521c310e1a8d9a0368836980d980726037103798082c8926421709b58270c100108028bf705fd87d550d6a86b646b7235bd0d708cf7033e033ec0cfc0cff03410349c1a7e069c034d034f819fc09c618d3a1e85146e09fb18d8a22bc102c882e18dd21c290e18870d46cd01b441b4c06cc037103798082cadc4124d040145cb21589158c8ab602ad015485c76105a2de41b4a080084944467220bc102c889744cd01098128c10160f6330345810040250e6a8e6e46cd0367c0e140e4f600b04c0055fa1c291c2e8d9a06cf81cd42012bfa21b8eb0440dcb0fce03ad01e140f3c0fdb07cb83f7862dc3eee6040c5aa2f8c8cfe4be190af83422460119ee06b53eab0d1e58b290ab864f23c780f2a0f3a486b0495464f22d6816b6079503f201f980fb48b8e458781c891c8e8d9a06cf81b300e4cc59a09800b0f1810028dc60902fe856ab8367c1c2ec022232c7d560cf4312f623f058505cb2327962928609060b81d540f000ba6032b01f710980c352080088164bb384358366236791b340d9f039101b94833c41942e44100508ac26ac619d040145cb2c4d915340a9b03a603bbc1f3484c017f42367c1c2e0441157f0714438aa36680d9c0722039b1df182600c4706164c4c609ea854113df30b358828e9b824aa327916b40b5b03a801df00f2a0f9f03f201f980fb48b0f051d017150e44b0ac1c8f04c0623b0e4f6011310f4200a1255082804150238811c812760780078381de5161e0a3a0be104918200a125561fc88260413824f81d36875503ac02c3c14740441172fb03a8274a2b7d0df28da61c4f040145cb2c3c115340a9b03e001f501f5c0f9a45878bfa11b3e0e1703028abe85cb2327961bc85dc065b03ee9161e0a3a0ff121cc51ccc8d9a06cf81b301c8e2d6702e4a2db8ff042e59193cb0c143048305c0cb80ba6032b01f71161e0a3a022081814607230c81e9d28dc0dc5182a020b22ad80ac48afa4b49870a84fd87f1c3fc00c9b5848231991b3e1cba092a8c9e585aa14800a420f1e03e0a2c3c147430ae02a5227ec3d0cc2c80b0a0a3a5b1707924587828e808825e9e1c0e870546cd0367c0d982d6760750441027e29be94e52e588200212511adc86b8467d833fc1a3c0cfe024ca417840b41ad51adc86b8467b833ec19fe0689068f033f97ba4c0e46082049543728391c0b9285c845b7012853fc004b4064da249918cc86e043670e5b8200a2e590dc20dde03788393c1ccc2e1f5063a249917748c9b427e017b009c0842e028889b687ff8c1950984078d03cb21e601e6e0791458782d5808820a3760a30fff18280c16c3eaa079e07ed83e5c1fac8fde182a0fbb87ff81e401efe07d047d301f540f988a370587811046090c0d21ffe304d45ab07d087ff87d5416ac3f5a3be41922151c05480804a1cd51cdc8d9a06cf81c297ea4367c0e5c0e66605d049543728391c5acc17261c2eb57e16ce055102e4a2b192dfe391e161e2d5717f42c0801b3e0e17600b0c6619370b6702a88596864f219e019dc32ea0ae2b0244388257f8804c1725219015c62af6122a5fa68d9e49c02367c0dca0e6e16c690e68327235ed1afc8cf7067d81b180d88b2e2146c96e6600a8b9645b381544157e98cc02ac82ee90b180bce0b2d0b9657e989b5808028b964563215890aa40aa616c40bba824aa367927008d9f02e001b945f9ea3d20943049556b3a367927008d9f05bf817017e64367c1b3cbf4e0d1a9e3a467b9e31824aa1b957a2c1b941c8e0e6e173510e68587204297e82fde82c50b925681cb50c200c64ac31142d597ed4193914fc949722ef058517e58bf4c5f9c8d9f070b8bb74f06410050874043e082d09fb0f451717193d0e470affafc78372ae6286cf24e011b3e0b7f17251119826005dbd6bcc36681b3e0dc70370af7b820021251119e8468422502258bda4125120c010bd08d10ece42c51fb8824a2361d25bc867c04a3921486cf079057a5c8adc3f3e846c445f97ea84fd87a0851787b08b8c90099688064e836c21b691b340d9f06e381b8573b417d0270c2718f91413381134275e08028495446d211b11174042c0250a253c48fc1060083214220802ae4c172d2f8e0f55060e5a0907a14200a2c3808c0046c436c21b651b3406ce036601be81bde09e757be826b820b4187058d8309a099c089a139f05a95ced2f6c1d6f0f4e437c0b921149c044e09d5091757b8048c826b2dfc843f2e7582002125108ea08ee247b087e146d0491972c2a79c5c54bd9615ee90b40e2929bd06cf838f81c8e0401424aa76985eae2c910493287e56c5411c4493ca52d0c1a80f616aea36a407a8c1e0327233e953e8a030467d81851021c18890c1c0c1e401b040146cf01bc41c9e041642671fc8936a84a18200212511ffe080f020401108110c0887024c01cf80e800e8f074b03a7c0ea28ea707570100808082f20427c013e413ec07444743239e909820440051b84bd059ec8d9f036d06f115106236a40b6a706136e04c002208bc3d19ce0676029f05c250eb286c6428e033dc0d0808ce073d227f8161cb9d216acbc3613f63a1a5db8af09433d014716f041d655dce2e9d073d2bbe0086a8a37034021a055cea8cf7067d813f00d6a06c606bf042803a2425d8119c868443432343d2e668cf7067d833fc0d6a06bc036301b100d800621485007fc1741c2a380a901009439aa39b91b340d9f0385078310b0a2ebf172d0b96574d8baa90a840a8e02a4040250e6a87364737239bd0e708d9a03670367c0da20da606df81c280dbc0df606cf078310dec0dce175e043301cf492f416d7a181017b42b1a092a86844687a33dc19fe06b5036301b000c4290a0061381d1159ec04e40493296e409ec89664d6b2e9d073d243310d088d0f467b833fc0d6a06c60360042800e8884fc5d3909fe051bae75833d014705d2810cc073d227f825e8b9ce0d088d0f467b833fc0d6a06c60360042800e8884fc14e0a16141b3e11195729ae4a860f0b874653c17290c9c8519173e0174517be06145cd305ca432722e5c0bc2061943348c8f971109279648acf182d50b5142f642d60204f0401473727d491b3e043c043792b696c685c88653a1978647c36680e202b7e0b908b7f02e00b928250c32695cb8326e1b3e0e4707371df185cb2327918fc0c7f5a610d9e0ed329c18bac07904206aa7062f64171f5abf06224310a307936fc16283b14b4b0270c26b8135eb4a23b10327a3f425bd2092a86e506fb812850a6408be09ed0731439a236681b4c06cc06e38371915941b492de42eea105c205a0d1aae09467b81838ecd419e820128faf439aaab0c1b340dbf0493a239d659c10b0ff1c371d0dca8d9a06cf8377c0e62b87a5748b77e161c7ace092a9fdd047b04a183788393d468c343d2ee88cff030a01b00310c17290d4a8d4f467b819f80d6a0d7f3feb28da16f8892686bda1b0119ee0cff06830343d701417290d1a8d1e467b833ec1af60d6e3feb04004234223390848117212ec122a0a58143214be144a0dc20e175b0f0495464f21b941c8e0e6e0250a5a545c742dbc250c12550908114a40e12ddf427c013e413ec076e475b2b7905922b40e14be2cab596d100945871f5285dd21548563416156bc42e595b9a8ce702a40402542b48735473722eec1b340d9f06df8377c1b3c0e4f0493a2ee9208840f25b8e2dc803c2219d85b7c856a0b0ab62e17762da102c2adc1821704e1830c022d8278c11045b788d9f5b5f09fb1db50dc744d106e50723839b821cc85c845af0b6340ef0860e054f02c7d0d60971e0d63040145cb236780de20e17072782ee93198860202b122ae80bf40416421104e0857f811045b160784433b0b65d1b3e0e1710248b5756b141b941c8e0e6e0873217215b1a077842c103ad913fc86d6092aad4c193d04415af104a144838416855d041696b38249d124c88f659c72d3519370495464f21b941c8e0e6e0873217210b6805b55a952d67024aa5f082f642d5f4493a24991b3e06e50723843990b9084a9025a04a1855b8157017748555082d2d64080305c845b71605821c821ec20b418b05a92192a1b3e0e4f07332d3d85cb21538153c18cc03bc22ee9092a8c9e43932393d1b340d9f039101b941cdc10e642e422db80b6c10e9094311732d012d350ac50bba42aaa0b78200a5dbc10de043c082d04ca04cb02059134e1746172cad3510d9a326d0ac48ac642fc02f5c5dd45d145cb417290c92864a463711e285dd2317865d425d8231c245e08028b96426c8136046762eea539e2eea50861922092a8532052f812851b8e8d9a06df8249d594e249a0c9c8d7b435f233dc0cf806c606cb0329d183cac52209c10061eee98f81f7f0ca7460f0315ca794b3dc200419390c9486494fad2315c0c6a4b8e084a04260a1d0c1e4da3049542c5086d52de8a01246cf836780dc21b224fcc81b6131dc446e3eb81416172c86f107278783154ac7c720b0a111946cf836780dc20709070b8393c0e60092744932b38c59b0b2fa168e64ae08028495447b87f74082c84a1442f0371d157e8d9a05939f3a8200a125541201df80250a96e4096809670483863b90b908416439123919083c042108b6836680d9c18d1055fa321c0e220adf48c202bb8f2ac100545d6040145cb2105910bcaefa194e8636191f049542420297c94c410010b948a9702a603e6d0f648c5b05a3a728824aa121009ac1e1f09430401424aa12851b8e86e446cd01b381b6e06de023e2205c2444307833143e590f84867605a3a71f827485298299017000a948b8e50f70c9e824aa126809442bfe433b029bc14ec0a7a053d8b1a5590086e146cf81c140b0a26b91365054a8200a1255172c89274493211e8095208f602c285d9021cc841646cf821781c2e0e4f15e321589157e85522c6b0b9642f302f58271412551ffe0fcf03f481d441df4079603e201f401fac97094363236391b1e8cf7033e033ec1a5c0d3f034b01a8819f40d6e03da2a36d11ce047a02540253c537a054a56088a55508008401464f23ffc11f42c2b560281d9553122c2c436c21b691b340d9f03660371c1cbc102c10d9a105944d00cdf042381911102ca9e84265018a42844161846d41005193c8fff14f9a1814108e042e04870121809c28f7646efa1bc91b3406d10380839781cce0c9a46338337c0a1c8a674322213b017b61352080287264394236681b4c0dbf06ef81b48124c8416421701814270c172953dea1854be30269c137489960ba30495464f2afa9095009570527014a0124e8dbf4370a36681b3e073507238afb865d4162046d43ffc0f4c8b7f171d1fcc172d29eb54f50ae7c5744849555ee212a4124e8dbf4370a36681b3e07350382abd582c289b000b92854a4391236680e6aaf520a948401424aaa1fc124e8926423d012a411ec2baa14f0a21780858af160eb28b470e9d2bc2172d0b9655dd8161421cc8d9f03848385c0ac48abf45e785568587843990b928d9f0391239190e120e17072781cb81b3406ce06f381be80e020714039d2719864f240b10a620d9f4dbd0fda45a38fbf83c222d1c3bd43ffc1fac8b471f7d0fff15038ab0c5626890e04878ad400a94ab1807e781fa40f2c07c403e803f591eec8a2e158f22e591ffe047a0493a36fd0dc086e14371236680d9c0d9f03688369c0db4070c15ba0adb115fe282007db22a9808a218cc05632649842343ffc09f209f607ada1e990eca84500267270f864f211e8124e8dbf437021b891b3406ce036881c041c5c0e37037401c680e7406f203860ad5414ce8cdf033901634162eac7e193c8a66065d2ad2d5592abea0e0aaa3646cf811e80dc2249e193c8fff02950ac7908f4092746dfa1b811b3406ce0380838b81c6e06e806f782c5c56480f5b4533032e919762b3207db216e408a212b21ffe07a6464f23ffc08a004ac43328275d0f6884c9062d8a955153c060e54930c9e42760299d19be067202ac8b3e864f2a8e055080cba555f2a7c9134092782c29bee83272329d25cc789e18ae198a124c8dbf437021b850dc48d9a03670367c0da20de7037d01c041c5c0e37072f0369c0dd00def038d01ce80e0a06f203860abc42a549b8832741005172c8c9e465d2a9f10b7004ac553a820f8b3f4abb40ab205a142c68b17864f2337c1974aabe423d0ab24162e2ace0256219940ab2040145cb22cfd55a40bba4320817d417de05f90533a15850ac4842202ba8275c09c813d6172c85550423217a02b0c1005107c1189026f2144064342e590b702a7502aa02ee9156ea9f60e6aa1b046cd024381b7e249a08028b965548824991b7e86e04371236680d9c06d1036601b500e020e2e071b839780e34070c020b2157055400b3f458ba23d80b702a7505dd219040bf229d014cf0b96554b0299d0c82051005dd210c10aea0abf45e7856285cb2297c08c40c8642fc84308200a2438121e041643662366d1b3406ce06ef81c081cbe0a67552b0c868200a1ce50e748d9a036701b300dc040de0bea15860802aa700493236fd1b3406cc1539841688c80317c597c15700b1aa83a0b0c1d960802849545cb23279121c090f020b286c00d988d9b465d236680d9c0dbf06ef81ce40e0409274533a12a454ac0bba43020138917ac05ec199f09af2079064e55230323d1b0c86c4467b833ec0d8c2a4346bf0329d19ac18860c4492b2499586be8327218d843b4329e0b94864e435a81b181b2e05d14653a185019b4a87e10dc8f7b864f2337d519c10051c0e903b0e0b0401464f2a894124c8dbf4370a36681b3e06cc071b81c14082c854a433912ec8200a2438082ca16602ac81005193caa0e46cd036fc1c0e092642a5224380ce4041646cda1b4142cc06ce036881c700e305c86080286cc0717038dc082c8b17048705a183932393d0e508d9a06cf836981b7e06e5036922b2828725da06c7417290c9c86a103630365c0a1c8ca742f88cda8bbf05ca8200a10594326a6e21b3e40b2080097c6040b213284dd4a325537e8585539310df172d06cc4369236681b4c0ddf0398a9b38200a1059257412220928864e434681aa40d6406c606cb81265194e8a5702de03369166e8c2e0ab1055e378d0401436801bc8082c84da09c30d9f443704955360015294d9409274254843991b3e06f10727a94994d9015291c0e870546cd0367c0e4ca52a0d9886d246cd036981bbe072851a30401424aaa36d08f404a9047b0a6390e4c8e4e4727a1ca11b3406ce06cf836981b7e0731038a81c801cbe06e5070f01b48124c8416442f089a0090c0b96464f2a63d19be064442e102fbd4a84181464d432795226865414a22a5a94bec10050e628e66439a236681b3e0da6036601b681b8c041648a98469882a81005193487314733a1cd11b3406d106d301b301b760dc7037903718082c89264243089a04d5c138608028b964320031fc0bf00bef14ae010590d988d9b46cd01b381b7e06de4d9f294a46cf838780e2c072102e10a540124c86e246e321b441b4ca34e0802842c057f215f9160e15965290193a0de20e6651a30cfa5018233ec185c810e172c8bba462f0a491526010a40667a5ca00e72873a473b236680d9c0d9f06e3839780dc0102c0493289a0322410050e62873446cd036980d980e5e06e301059124c890e024306448200a2e59418ea2a6114f8325d1b3e0926420b2399d1cec085e036884640199e870c02f305618200a2e59193ca8fb43388337c51e2092650e801059085c085e148002ee9180c0c9a4733a1b440de413860c000c9a45fb21cc51b341ca6172c8c9e465d2a3b90e6a8e6e42e9036681b3e0e5a31df0dc65465a369839a41005193c8cba439aa1cd91cdc8d9a03670367c1b7e0e5f06cf040b0418e892650710644836881c302b141b443864249d1b7e86e246e3236680da20da6039301bc80e680b96482a8817c193484e142fc8bba864f2337c84ec3ffc4fa4092746dfa1b810dc286e246cd01b381b3e06d103660371c0e4c073506d381ba01bde0708036d01c140de4070c02a52a28551028a2f03da228b8145e28a6464f22dbc197485311ebf04ac5392a1005172c883e2cf7040042e523ffc5120898604c381310098a0e7f03b501e300f2c8f2f079b020180ba01df01e770fff1440aa1fc5116a83c0f690fff51090b96464f2187009d489cf43329820943c07b487432113873d43ffc1fac85854d9505ca432721ad40d8c0d97092005d1864f23ffc1f9e07e9077d01f100fa02864427c827d81eb687a643b2a2998089c0469465d212b113cc066509d505ca464f23ffc508c8d864362233dc19f606b506bf018890c42a84e45cb8183840888fb643d3219a0114c0cba42dc84ac864f23ffc4da2908c065d843c47adc315c18b49b460c948649462d269c86c321b1119ee0cfb0346835382d2429fa1ffe0aff136503f3c0fd20751077d01f100fa0280f14052a0801f6c84004200a2e5918b6047903252361919ee0cf6140d02059177488470c6622a9820b43ffc0b040765446d211b108bc5bc20800840145cb21548158c85e8023c82059108e04164228884687ff813e413ec0f5b4da10765862d8100509288b9647ff819291b0c8d874362233dc0cf80cfb067b01a341a7606a103550356c0d6a06c606cb81a800d620d6706bb835381abc0d7e024ca9f5117760bba4c66215384fbe059245af012b1107e275242ab214900acc2d9a0800840147ff815500aa2041647db2211c0c1c08164266132e82e529e742e8c1251092a85ca47ff8239c08f404a9047b0253c4e120fcf03f481d441df4079603e201f401fac87b445178316c0c948d8646c3a1b1119ee067c067d833d80d1a0d26069d81a840d540d5b06af81ad40d8c0d97035001aa00d620d6706bb835381abc0d7e024ca9d0d15fe278302e8a9ccc4f2e8524091b27a10183e8acf0b25049442e5219391ffe05064f460140114ae0c6f053f214392d2404ae04af02f9c0be21682061f23368408c2c1a1776273305cb21939193c8fff13a9214e80a6805240653a1e990cd0276203b2a23690db086d9436d236680d9c0d9f039301cd40e100e5b039d0385c17748cba43190633122dc155a080085ca47ff8160816cc059042c922c590bc80a9f02de06d25102c97b80280212082594100108028fff02842141909980500440b21e9914ae0847053f210592d2417ea0ecb0fff139e29ccc0c4492cf082901838b9ac10014e6626d14311278c03d2e8c1e1020a20ec2a843ffc09f209f6029c83d6d0f4c87654284213243c188d9f4e1f064a48b98591826484de8517028bc1ebe902c46cf88f4915ec12510c9c851e051f81ec118b67c06172c8c9e455fa15894dba8bcf02ab2139109ca8a66406f06da037c01c1408d289cf44f3054a8200a2e59193c85851360060a80b9290e642a5210590e448e4646cf89b28156c0d9a036701c241c2e0e4f039702499157e856246f381be80e020714039a81ce808580bcf136ea1559177486320272242c822dc32ea0c42a6a009b20d7b9008064e91e90cba85cb22afd0ac48bcf05dd242c80be89b3a0c0858d6193c8e470737043a45c7480a5091c331c5bb4122049341005090c042e027a8a6793638c9e87ef27b007b7436fd0dc2905c46cd0367c0ce407353b0f04954382a38391b3e0da6037081c94fdfc125509500957303b062e3e4704014493a249944d022ad5357010b027ac1005085c1222092a85c002c2817210e448e4746cd0367c0e2806e1057da25984934188519b497071af705b10cc50b964327232791ffe0c67051b887684b7a85d905db032dc1d4e0ba6032b01fa14c2a07bc51bf086e41fb68ca745ab819e84c902649424aa997d1b3e06e507238999c0942a6660493236fd0dc08dc646cd01b381b4c0e37072d81cd0192e8c66533501f8144e007dc45b39ff685bf01681164c2e3a149c3d3a092a8485025a01f810b90a270058787dc8200a12551b3c06e1039703998124e8926464ba8ab809500c66420b27f74121c04a143f02371d44e00d9a03ee21c88825498cc2a541005092a8e07438221c151b3406ce06cf81b301b8e0e5b037083998124e8926464ba8ab8082c89070250a23d8633417290a54262102e8a85e90d6a8d6e5138033dc19f607dc4352834780f6a901a4b4903b390b127ee20b948bdf0310a35ed1afe8cf7033f01a341a9e07b5480d25a492fbc12550b94850905ab0979d0c8a067a114c22f7c17cc062146bda33dc0d1a0d3712f92367c0dca070512fa815290a540530052f812850f5c84a20278a41b508b20ece45871fb8853f89521090897b60dc2072e0733040b1455e249e092a86e507238128512ae05850b930fdb52e18978d14fe970a092a85ca52dfa2f7c17cc0c6e0310a1f811af6890f067b824990d1a0d3706dfa1b851b340d9f06e381c140a94852a02980297c094287ae4251013c520da8459076721628813c15084b7e8c6e12a487e09091a28bc3dac93b50a840544128025b78493a955449341255193c8fff12d1a2d6c0b5c0fc65252019e81f9ca37e03dd2969518dc07de44878249940d0168242468a2f1ecf040145cb23ffc4b28898e026403cb90cf4100943cf21cd946fc06ce078ba37f8513417290c9ca52f12a9219e819de1009439aa1cd91cdc873846cd01b381b3e0da606df837b81bfc0e5f06cf037e81b9c092744932239c44d0255512ac01f891ef6875910dc889c018ee0ca747dda17450d6a8d6e467b833ec1a7e06a506bd834780c44860c032f019800f528f6f428b014210a0c84c902850275d14fc889f0b49076991bf0955118dc1ee64a6c125642468a2f4a110fff12a183f5946fc0f76520223ffc18dc0fbe4487824991b7e8d9a037e01bf89d0c32790cf00cee065d21cd51cdc8d9a06cf836fc1bbe0d9e0727894d4493489c481643ffc0f4c84014fe424154ff547fa0270c3ffc4a580b56495905ca432288df84a468bdf031a0188516ac0fff494b05ca432723ffc0ba2a123435aa1ad9145e0cf7033e035ec0d8406214334831ed0b3007b44677840250e6c8e6e43670367c1bfc0e5f06cf037e81ebe8401428083cfd3c789912026c0631c20b42e59193c8fff031401fa90cf40fde51bf03de949e68b4e03f0a92187b74933918dc07e14487824992d1a289e0b948b964327232791ffe24b042ee0313c0cb407ea45ab093300ba286b5467b835ec0c44862143348329d183c0fba4587893381fbc9fe2473327f811b3e0b6e072385c99091a28bc7b7492fc3fc40fde51bf031b81ef487e14487824991b7e8d9a071b82dec2d041005092a8731439a236681b4c06cc06e383718124e8926513401f8518ee23a31ef5249d47ff82d58495605ac1fad05ca47ff8901517be06340310a900cc92c3ffc1f8c8b4e05ab81f791f9ca4861ecf0495464f23ffc49068b5a05ad81e541f8c8b8e4723a367c0dc20e660493292140f74890f03ef23d9d490c0fce514c22f6d063c28bd09148df845663f3a08028b96432723ffc4852898e026401d001e5c8410122183c5d46fc21b903cf2329d1976246d049321b890da206f22e5b049552308919518ee0f274242812853e92371e42f4a27003c922c3cbd3c1255093404a203c52915042f485981138012210f248dbe45b702c3c878412510b948bdf063b818851e4e8d7b46bfa861019ee067e075d21a341a9e1692024ca295c80d41939193c85091215a243c1e4ea42d114c218e4194e8cbb1219828990a620cba4fa48735837f237fd1b340d9f06df88c68493c8489145e1e2a124c968d0a2905ca45cb219391ffe22bf120103f5946fc0f765204824991b7e86e246cd01b440d98072603790901517b60bdf031a02ee90c428ca746bda1af919ee067c069d81a800a008b221ffe090f07df231b81ffe2123451787b482e52193946fa05d1435aa35b91ade8cf7067d819f81a7e06a506bd834781a7c06214613819a40c9c8c9e51e8024991b7e86e146cd0367c1b8e06fc037f01cd41cee21b511c188a61194ea123465d828bc19748f5f424aa8f540a6204a142e0a204864f28f4845aa32ea16de058521cd0495432728e79476aa37e03ac885e9194ea270065d83eed161e1df811de8128512ce04b40f2aa42d02e44125109441fa1024ca1da51ede84b8028b2174832728a610a000ca75091a32ec145e23a111d32371d0dca8d9a06cf8377c1c9e8e360802849547afa1210090c89961b3c8d9f118d0f5f8493a36fd0dc286e246cd0367c0da206cc06e381c980e6a0e7710da81bc847062298428002e590c9c8ca75091a8b20145e0bba43010138509b23d7e46fc075903b4a87910a2c3dbe145c859e0802849542e522e590c9c8c9e45ed82f7c0c428d7b435f233dc0cf80d3b035008ca90c740c7706378329d0fc48cbb11a6a1214121c233a10d80249d19748dbf437021b850b7c0d9a03670367c0d980dc703930369c1c8e04164250a2ee9171c899f02aa8255842341005172c8c9e4493236fd0dc48d9a036881b301c6e0726039a81bc817748cba430208b2809c4899f082d0401424aa3279090a090e118a886c0082c8cba4366236790b7c0d9a06cf81c880dca8b6e0a00064e518283ded4626092744932243c090807e2431c8329d1976231a46cf88c54816432790dca0705073708b6865d4100545e8125608028b9646dfa1b891b3406d1036601c980de40bba43020138909c2899f20250b964327231b80c680ca7465d88b5145f822d2124d0401424aa8ba845e207b9424301210082c8420023d04528f064100544d0890e0372a10591b3e04203c190495464f21b311b3c8d9a06cf8381c0e4406e50737032e945b407b942df012142eb62e3a092a84840298812850950152a0a624e86172c892746dfa1b891b3406d1036601c980de422c8177505be02ae05a28200a181009c484e142648267c359a0416426c0f5f8322a28d882a84e1864f21c141c8e0e6e02a5243b85c741b613f188d9a03931055915820c78493a89a04934180464d4325d11ee319a080284954250a122108f406de4fba841685cb236fd1b8c8d9a06d301c980e688312172c86cc4369236681b4c0731039420c482e5219390ba286b5435b233dc0cf80d7b0361018850cd231ea0802849547ff886cd43a00d9f036d01b940e0a0e47073701cf043fc092744932886c0ea2226403b2a6c890b100fb6513403ef944e0225607bb21059090886860b94864e50dc831dc194e85d1460f05a5035ac1005092a890e434721a1082d04004200a125544342253112b01059105c047a040b2128540608967025a220487ff8121844363dda08008401424aa17290c9c8c9e47ff886e4194e8cbb065d288e40ba28bdf063b880c0102c882e020b2241c121c04a147df212a4095010ef171d04004200a1251092a8c9e47ff81ad51adc86b8467b833ec19fe06a5068f033f82d240816441701059120e04a14251012a40950049942a52295c0ce4101a05c707b482c2a1d28200a1255108e0416423d012850908048504b3812d00b94a2040310a35ed19ee06b502e8a2f6c440aa1b9031c87b990db864e832723279184e06690673042c0653c371943da8da6030001cd064d41255193c89274493223dc08f404a144b3812d00a948b8e46670b7685cb236fd1b8c8d9a06d301c980e680bba46030c9a835aa35b919ee0cfb0352835ec1a3c06224310a309d0e4417290d8c8d8f467b833ec1af60d6e0c938621824aa5f0906ac2e590d9886d246cd036980e6207280ba28c9a824a212550c9c8c9e4653a5a4819760660065d229f90a540a570673212650b825dfe18ec063a42f50ca7465da1a082c5103482c41a2087330831d0c00326a08028495439aa39b90e708d9a06cf836981b7e0d9e06e70249d124c84164242811e8250c2e59193c860510c9832690c988cee065d239b91b3e0e4f0f06217b05dd410050e628e67439a236680da20da6036601c980de40dc6020b27f210840249e2f8c1372092a8c9e42c505bd13ee820124fd0832e9090a05be3cc105ca43272174542d686b543349e26824a214902034862e02850295c0a0c84780933045815cd05ca42e8a18f126a01ada18de848e092a86cc46cf236681b3e0dbf03728249d124c88f6024284a18225056a8200212511ffe046e046f0237c08e00ed6077b83be91dfc0782049702d5842848515051d028d80f0887715091a31bc40ae12cb0c93064e47ff884810cf4100943c221cd50e708d9a06d3036fc1b9c092650248848d4052a127064f878c50c928cf7100581ac80d680b7a02c281669041431bc18dc07714487877a902a064e8637018d502241729416a062146bda35f919ee0cfb035081ac80d6806b5036301b100ba28bdb10690161441f4a0914200a17290c9c8b3642cd22ab817ce0b7703360172120b80a1e0723a249d0ee28d9f070b840b108422afe0c9c8fff0653a80f80f08976f0bd9083bc16f420c102cd077a907602cd841c21dea155c0aaf03bd210052f6417c2055fa2499124e842104870416901f01e112f6417c2106ca24990b3c06050ac504955063a5f081b3e09274873212a488cc172918ce05f202c28824518dc059943c222ddc418e90ec0b910b9647278399817748c9a45e70c9785cb2156416f60abf42b121721179e072245dd2366839342ad820b425d8467417294156062246bda33dc0d6406b502e8a17c017be827e0b94a07c104d882751b1c8d8f433e033ec1acc0d6e02e8a17c0166c05854123064e50478ca782e5219390c280cd602e8a1ad90b0a067c06b3016680ef48b7b40cd0c1e03bc22c3c40e285ca4358233dc0d6406b502e8a17c0166c1df81032877a8200a154411ee0abf442f041682e52193917be066902e8a1ad51adc8cf7067d81ac01b1e816a40b2193a172c86f107278399840be105505dd2190064d438dd1b3436fe3cbe049545bd85a15121c04850df704a185cb27f2120aa05ec193710ec171d0ca7465f819782c8419390a2a205210222327d0244193940529e30032f019291b0e867c03500141876fc28bc76fc80a02e5428bc3d8c3078653c28bc7b34806d012c363c653c7bbc2e4c19390cbc0cbf0b250c56191d0cf6467d233dc19f60d7b0bd40622865d218c88b741251094a09460b250b0e0f7785c8867b233e919ee0cfb06bd8363c2e12188624587de20ba29f340f1306b582e521939194e9e31467b81ad43cde05d14325245d4829417290d8c8d8f467b833ec1af60d8606b7047f43114409d2252249a0c2a0c2e10018ca782e8a1850653c36190d888cf7067d81ad40d8c0d7e0ff8062182e521b191b1e8cf7067d835ec1adc447a172c8c9e43050305c0f5c88c609ed05c0171d05d1430a06218200a36dc1bbe7f9e0b94864e461701854194e90520ba304e14267010b820b41389084011f21b3e06f12e5b085e15f50b964feb8c9e824aa1cc53faa446e08028d9e037082499124e89072097062606270c97824aa39990e688d9f06d30391c1b8c05c8425a0926864ba3269179c319a3f34329e20aa138a092a8a4e0fdf013a91bde86ce037003918207a249e092a894f04ab0249d0b9290ec0dc3049545cb21768176c0fdb433d02d5c204e8d9f06cf01b84124c89274d9127e840db08db646cd01b441b8e07240c6684a184b304a1824aa253cf62c100508d8981e256f0d9a036c1b22860f0622824aa5bd1124c84a80fc99b22820f047c864f236d921fe86d10667116783660371c80741005172c86d8436d236681b3e06cc039301bc409c284e244cf01338177484da082d0d9e03788138509c489ae3aa11f340c430722480e1f4283670d9b839aa1ce11b340da6036c01c881b9c4092193c8a6603370337809e885c8485a06fa82002149018ae064a432422ff817f60638028006b350a0c841c133505ca4faa819290c928c5a22e905ca45fd817f02e8c1cd51cdc873846cd0367c1b4c06d806cf03738da1436681bbe5cb6080092de448ba789111dc5c160e44872446cd01b441b8e0db63685055105b3856e839105c985230a7e82b90b06836d06f11113c236a0b94864e4f948329d0d8c8d8f467b833ec1b0c0d6e0c93864982e5219390c28066902e8a7af8324c2d7c331419391a6e06c60653a30bc14b613c2133c2eea0b9285c842da111a832721ad40d8c7986092885ca43272361919ee0d06034c834dc0d6a06c606cb81745194e8a5b031a03369138c12e24b42012c445bc1929368e141a0c9c8fff062d019291b0c86c4467b833ec0d8c0d5e06bf0329d20a08c2f05832183861f41c913dca86d1022f036d823641bc53d788d9f045f81b6823641c890e488d9a0368836d808d888da445f96f085ab170182002193918b6064a46c32361d19ee067c067b01a641a6e0d3b036301a800a0005054d66828390a680ca7423c82718185e7af6095219e711b50401444d82278b78c28bc324c5c50327445c835ac5a1040b412551bbe86f146cd0367c0d980dc7036d066a4250c12550e6a8e6e439c236681b3e0da6036c036781b9c046c4cd4900f864f2118008d886d846cd039780e6a0e7706438402419748a66369704944327228fc2804297cf4b4315c2844118009ac09ee437d237d91b3406ce036c0366c3c8211b20928895b247d05ca43462477519fe0bdf0362864987ff815a05b3417290c9c8689468b21a3119ee0cfb067f81ad41afc06c50f2e8649839205c88344a1a3119ee0cff0f37a1b14f21417290c9c86b503631e4a831b1e5282e521b191b1e8cf7067d836181adc064a4f2206498f248ca78250a17212168371e0cd2063408fe0c3e82e5219390cbc062a0c938c3e864f21cd41cee77e60b94864e468f21a4119f60cff06b701b24232e17460b94864a4324a31680c68174618b40c6f0ba306360c9310cf08030c9e4382839b83baa152a1bf40dff3c5b064e4346a1a4119ee0cff06bd836180d9212190c431db70c9d064e4330032f896641404513478a8200c1358513411b111b488bb2cdd06c6496f862182fa8bba824a2361925bc8cf7023a976585cb2371d0dc886e546cd01b381b3e0ddf06fb037f81bf40e4f026f21404133c04e6051322ee917de13d2172c86f10727967b8200a11b1303c08bb082d064e4346a1a4119ee0cff06c301b240c9491ef0c930a7e4324a19a852f4339865d4371d1b9c8d9a06d301c880e7077c60c6a329e2df6327a3b661dbc0ddf0776c3b808aff0ecea766d092a8c9e42c101e4516ac1ddd0250a371d1b9c8d9a06d316fd8c9c81700b42c125509f004f90787a1e193ba871ea149e32ea1b8e86e546cd0367c1b6e0dbf06ef836780f129b4f0ee4071c449341005169c0f264c86a71e436ce0f164de404168b9b06cf1378a9c6a390504954ed3236791b3e06e538f50d7b06c3018890cbc192a092a849a0251076710a881009439aa39b91b340d9f06df836783b468401443d010e020b4100538ba091f4e2481059313a1e1a38b46cf22e6c766613fc1d721af6188a3ad60f0f427c86cf116ac0401464f2761915fe087b021c810591b3c9d2949c02367c0ce40e6e0b4a90e68200a1255193c887a043f010e00eb884164366236791b340d9f06f70381c0e4406f50737013943ae0054a44ab814a0b94c12510a540a7f0d018665c24cc10053a501d460ea787334124c8dbf437021b851b3406ce06cf81b301bde06da0e79072e513ec078643ae22938089c046942a522798117609cf4267041685a703c9938c21c5d048fa1b851b3e07050e7a854a8e8882d5808029d31043d010e0082c86cc46cda36790da08d9a03670367c0da20e07039101ce41bfc0e6e06fd9cac8200a2bfc10f60439020b25f503a529c611e4d1d1c092b0401424aa23e838921cf6448f074443a1e8aff0e8a821ec082c86cc46cf236681b3e0e0708732255c2a54100538c20f264bea109b84fb021f83ae41005193c887a020b21b311b368d9e46cd01b381b3e0e07039101b781bec06f50737073f114cc10b0398f0495464f2152912ae052805271cd485ab1cf4852707868e66873c515fe715a39d089f603c321d71149c054a4e3083c99161c6fba092a8c9e43c4a6d3c398e054a42540255c0a500a4e0493a36fd0dc28d9a06cf836ec1bce06fa039a8391c09c80cba4e4382e390ce00488426b04f48703a1c151b340d9f036601b84e28419390a540a5f078b27231142c8cf70351235ec1b0c067c0310a19251b1c4862124c8dbf437021b851b3406ce06cf81bf00dfc0735039d01c141c8e0495464f21e250a021b4f0e4e229fc12ae05280e4382e3919748f26466f071e4144e3c5a193c854a42950299814be0cba478b22dbc39188cf706bd836180c44864a4306018a4667c19390d4206c6050ba18d8653c1255193c8957029405bf85c74125534de07894e38824991b7e8d9a06e38715c250c19390c7018f846c3233dc0d4206c60bd98a17824aa23e8327004a146e3a36681b7e6dfe169c05c40d3781e25321a9b4f04ad070113892717a0a540a5f0c988f168da79bd4847381e25145e6d2a387a9c4805ab1c5684ad190d8e2a06ef8e25c1255093417640e2081005124c89274e24811e820b41e25145e6f06090c6ebe168c1c450ddf1ba9824aa12682ec81c2d4370a367c21cc903435410495464f26f1509341c2845a305d90385a8dbf4370a36681b3e073503828439920126fc2080289264493a11e83712105a08029c174804a1cd51cdc8d9a06cf836fc1b3c1c1845ab0249d08f4041643c4a28bcdd842d5849341255193c8789451786d3c380e9bb00e02024991b7e86e146cd0367c0e6a07050df810e68df706f8437fc9b7d4382a316c1b3e1b49437090478200a1255193c97640493210591b7e86e1423d036681b3e181d439a81c1412ae0b6f22010401464f22d382fa80416423d0249d303a8dbf482e22dbc1b3405be2e310401424aa6f502ec80416423d0249d303a8dbf44ab8366830180dbb091104014dbea381d0e0a8d9a06cf81b301b7606f1020b212210f0c84d6026704de823104308ddf1bb2824aa1b680dca5c1222328d9f03709b7f824aa40250e6a873846cd036981b7e0dce0250a2568321a8b4632fd1b9c0dd4990d84871bac878b22438145c0f26447d01218c9ac1005172c8b46088ca367c1b3c06e1070b8393c124c89274dc48606c20b4125512b404a146e3a1b910dca8d9a03670367c1b7e0e07038501c880dbc0d9e0dc1a2d18124c9b884487197c8200a1059168e0f264487981783c4a28bc369e1b7d0493a239cda541939169c0f26462d864ac0c94862146c32361d19ee067c035081b180d400ca74282a335c0cd20a46050b8152914be3c5a080288170dac216a408f80c5b048fa192911f4048606c323c5919ee0a5703508a168493240b011f4090e078b23c9914ae18f848b88a16862b86b35368e192a090c105a16fe339a18b6064a45072361d0cf81a820802842e021609ee8200a125508d888da445d822f8b7643c3d35088aff0d86240250e6a8e6e439c236681b3e0da6036c036fc1b3c0dce05ab02499124e88e70d9101d71363a868d4d55a33dc1a7e6b3a0802846c446d210b0083c105a09289b104251012650f128a5a022c828bc18b604ee4507234dd19ee34fe092a84a144ad065f4c86c1255193c9abe44ad0296816ac17640d65233dc1a7e1ace0d778128522328dc746e72367c1b340da6037081b600e44073802e4a172135e08582089807918d08075c8d7401d712de888e703c4a28bc18b6283a092a864e42c1011640f2284ee45b701a710b92981d4873219f00e448725423d012a01b3e0d8e06cd0369820580ca74380838380cd00a670a95078945178315c0a4814160c9c8d370363069b820308ca7422b011641976075c4cee043fc23642d580928864e4d5186aac093284a2088ca367c0dc20927447386ab8194e9a6e4d568d378363233dc1a7e694e0c9c868e4348219f019fe069c0364869b8653c1939193e1a9d0f13075c45b7016083c8c1251145e0c570292014151a7e86a0467b819f00d1a06a103608361c0932864a4647a128822328d9f03708249911f41a85452b0a1685a38c7b824a21939331019c20d0f869b51af686be467b819f00d1a0d37036301a8009329a6e0653a149434de0789462b850585178789861790a1824a212550c9c86224828068e119ee0d3f0d108692409428dc746e7236681b4c0dbf039101ce0124e88e70d280329d0d928cff0348012650f128a2f05238504864f232ec183c0cba43c8a2dfc0b0817220928864e4251012650d208cff03648329d0cc0065e060f01e450b080b6e0c0ea239c141e1e26092884954327232790d1a06c6024ca329d09440cbb060f012850f228dc746e7216101b340da6039101ce019748b7f02e422d18c86c227c46d41251092a8496052d0680c0eb899f20250a371d0dca8d9a06cf81b601b7e0d9e0200a2c3811b4846c422b0117809dc8416469ba107819ee092746c319e5832721164097004ee469ba1a7119ee067c034101a101af60d8e04672188920a00ca7460f0897824aa1d7133b88cf706c302c3833ca17640b7a266a509520db64b3c05c985a302d381e4c98f8078b267740c948c5b2dd50a2f2dd5064e464f234dc0d8c101844ef21158184e0c2f0653a2c381976046c436c236d91b3406d1038701c500e6a0724065d22dfc15f68b8f45b70565824a212550a881009439aa39b91cde873846cd0367c0da20da6036c037b81b3c06f606e701394094284a20ccb8126514b419a303ae21005161c046c446d211780898105a2d2404590277234dd19ee068406bd823390c4484480306013a83c3419390d1a8690467b833fc1af606c90311241400c180ca7460f01e190f2288a609d5049544ad01268321a8b460cbda40250e6a8d9a06df82499090a0b471e4d04944327264fd32c28d7b435f235fd19ee067c033f01a341a6e06c603500353c0932969203c4a28bc148e05054cb22315c8bbc193914fc97c813bd06224828017000f128a2f0ca9a33dc1a7e05850c7724170148c092744738504824a219390d1a06c6024ca5a48194e8a47062b830780a0a87914350216100cf8168543530121014fc8a561e2d075c445f81700161c046c4b8105c8847d0121409080f26478b263e10c7011710a1b18f8431c05d686c34172918b6191a141d0d7e4c92a33ec0c6a5bd617be17460bd02eea0c9c8d7b46bf233dc19f606c60362147f84cd0508820b2241c08c225ba178c266a092a88fa04b30143909a227ba0be2135209a2137a172c84840513a14490bf2190a0800849442e522618098a076a03c601e25145e0c5b0325236191b0e8cf7033e01a340d400499423c0a0e86c324654362428b80c70192608d884f6486e86d88c0f222680db2909c09d50c6621c70495488ca367c0dc20926425a0259c0b90854a4392a36987074125118b6064a46c32361d0d888cf7033e033ec0d1a0d3b035003538093296920523811e0242629fa172c8ac64c66017985dd412d02e442e59157e85f6158d04590933180f0803189d201304954267062b90a880a4e07b7212851b8e86e446cd01b381b7e070a039101cc40dbc0926464b8605d1fbc890f051781f85168e61fa080284954c51012851b8e86e646cd01b441b7e0dee037b05fd0493c114008f4092746dfa4844370412550e6a873846cd036981b7e0dcf06e70128508a0047a025622e1c493c12510c9c8d864362233dc19f6068d034c834dc0d8c0d4e0b4901265138c101a022c8329d185e13c2092a84ce0c3781285149c04500c0685f85136c8ddb4377236680d9c0dee037a10dc8200a371d0dc886e646cd01b380da20dbf06ef81c280e4406ee037b0137909ca09b64c0122d58148c183e44932249d0b9285c847b72183011f4090f021082d7816ee07e1455fa316c155c064a4a79236190c6a0cf703590b3785cb232790c120c1707a7227ec08820b560200a1255305404164267060c409428dc746cd036fc1bdc0927420f04e985270114008f409d64493a37bd0d9c1b82092a86cc46cf236681b3e0dbf039101b94124e975b0b930bd6184d09b609bd089a11b50927489490e6821082b19157e85f62cf3040145ab0249d124c85c842108122116742afe083c0420139f18022fc30c9e423d0249d1b7e86e146cd0367c0e6a07050b4e10e68200a1255099c17f30250a371d0dc886e646cd01b380da20dee0bf721bd8083c437208f404500bf721b380de8483a0dc00704048fa287c2a5412550d988d9e46cd0367c0db006e5046d21138250c1255099c04de46efa1bc11b3406ce06e38379c1bde04a14272811404e7c1255193c8d9e49c02367c0b7c06e50737043992d2a12860d320d37219b0c2f02928ca78200221980868205a2e6e5cee1b7e86e146e3236681b3e0da6039301cd41c8e07342e950400424a233d80d1a1734102d052c194f070a470ba1c311b340d9f036881c980e6a0e470733974a86c79709830297a486d301ca082ac1005172c84c604c7013810b540ddf4378a1bc91b340d9f036881cd41c8e10e6473397598bc80174521180bde13bd05ca432721778177e0620461781860194e85640330903e83422343919ee067e03630353c2e1229fa0944128619ec8cfa467f233dc19f60cff06bd8363c0d701709223d05ca434225ccd19ee060e23030b96436925d611b4c0c06030001ca05dd419f0351433d919ee1a020d1a1266092a86cc46cf236681b3e0dbf037284399124e84a909431170142f16fa0b9106cc46cf24e011b340d9f0398839b82df4439a1b341c2a2e980ebb44fb875e84fd013f879f42e590b5405c942e425be90c000c06177504dc420021729134c109a02e8a59fc40b427ec75dc172917f45c8219fe06b80ba30cff0d7109fb0f0d0b660b2508ae093306844687a33dc19fe06c60360171a8200a2e59098c098e09bd111a171d0c9e4366236791b340d9f039c839b8a5042c5c59f417f82e8c367cb8ac33dc0cf806c6035f05c243114367c73741cd465d439b819748e472bff0d3703630405c653c1255193c84a1425a8170408d48cba42db04558327219d0846c33dc6cbc13584f3c23ec40b41285117c11b22cf036da20688abf46cf8e1782df0cba839101ce022621722193c8c9b464d2331c19bc32ea0d881926124e912920690da60e51168b082d0401424aa1b301b8e0416422604a18b6a2121808bc5b8e092a86e506eb0447c250c27f809b0046c436c236680da806fc037f03978086085010289214510abc05310c850401424aa2e590f6a09fe0b5ba5ae0082c86cc46cf25a2d1b340d9f04a78113809540dbf06eb8377c1c0e0e6e048fa40240a948a1f026f213850bd0134211343cfe08028495446d21b610db28db646cd01b380da206cc06e381ba80e6a06e8038301c90082c90090b50812850a60048425090495464f211e82d32895705b7815290a6232ea193c84ac45c7a14a088d42dbc65d44b7c3114366838a41251097404b8093310f208d90a3721b70dbf46cd06fe824aa1b311b3c8d9a06cf81b60808c417049341001256013c215ce8580158f062c0b2309971375118917750e4f1775055a177504e248c4818105dd41b4439242db88b5c10050e6a8e6e46cd0367c0db00d9e046d2226c20b42d9ca69c1001092885ca4327257cd12ec0a6e029d012e412de15fd0b1a21020110e04440753059452cae8b9702f0818349b34193925c48cf706c3019290cbc4ba223ea16480971233dc1af60d86061f2192918ac4b9a0b94864e45cb8481d0c3012b1467b81b18194e91fb0325253c90d888cfb06af035f80c448fff05af8b0683010bba82e52474d0d1a868e468f2347d0d208cf7033e033ec0cfc0cff0344834b81af60d86068381a200d2c069c06b7034d80d9206494325258650b984826080085ca432725811181c065e0653a18d00c6c063502e8a201c080c0906048b2271825d684d544dd2281c80442df8250c17290c9c92af061f2303c8f042dfc2e44366839ac10010b9489870262039fc080a128148e9a186021781a3a080085ca4a73017290c9c95c40ae8857702b7a8c0f030401730173c0c3e4abd235ed1afc8cf7067d83458122e848c423a154b820021251110e0444075301008080813e60a8aa185822ec49b60800849442e521939181c15bd4443811100804040409f3054550c2c49ce080085ca454b8201c080c0b9b05cf949082002477c122e848c4ad6211d027cc157a430b04924102c8429042784fa519ee0d37094a09df8327256592b4415a40a4b84abc194e8c562a89129e095289c68327256610cc009c6434ca33dc1a8c0d860293228183254525c252a563e2ade95890a4b8563d19ee154b43069579832721a941b0c0a7e43252296c8e6410010b94864e4330055e519ee0d8603252178425cc08ef0abd2492424da884f102d153928fb049442e5219390d1a06c60aa5a1265194e8b9704af920d8200212510b94955749488126511f6095f023f023f823ea155d467b833d82a96881645cb820e89bc419391b0c123b0324a1929197c4d520c9c949709578329d2a88862a0aa5a33dc0d4a123b053f22968977c12510d1a0d37035a8126521180a5a2447064a46c32361d0d888cf7033e033ec0d1a0d9606a7049e053f410010b94864e4202810182a4c8c0e060781944187c8d7b46bf233dc19f606c1068b01b10122e92b50c93040042e52174523be06b5435b2245d19ee067c02148120011fe084f06c301a700d8410172569040042e5253a5152e150a0a3ea261c09880f2f0a64a5340a81410010b94880f07530174523be06b54965048c82002172928fa8987026203cbc299294d1452d8193908ec12de0246219290d128cf724f3064e4325236191b0e8cf7033e01b181b2c0662194f040042e525241130e04c4073f83cbc299294d00a68a296c29b28cf703448123108ea1e260c9c86c60653a31580c94847625bd05a802a893488a278a7e824a219390a680947029281231294a1a26092894bb0325236190d8a8cf7067f81a341a6e068c024ca245d14b4095f09dd04944327252ac09188689468b233dc19f6068d069b81b181a9c0499452d02779250e29fa0c9c8c560a4fa14d0140c14a1467b834dc0d8c11a813bd0d460a4d0ccf1975064e4a4b8329d14b60c2f053f2277923e01a96092886c64364a33dc19fe06a50348144b8200212510b94864e4a3f21020110e0444075301745241a06b546b7233dc19f60d8606c784780325451cc080085ca43272205919ec91b9467b83038181e0d7b187d0400424a217290c9c854c03e90502928988c5609f4a33dc0d2a0699069b81b18194e8a5b06178513c14fc8947052384b78091889c60324a1a291a2e89de431b019f00cfc04d5434a01a60133626ea1a9c8cfb068b11ba862b1449824ca296853f412510c9c943c0653a1b190d928cf7067f81a241b0c0690048ba4fb4324c296c185e1421096f012310c9286894345234591a2e8636067b819f019f6067e034a81a641a6e0d4706a701a6014fc89c604ef21355137485020a4d141d467b835180d4a4faa0928868d034c834dc093284944a08829f91a9c8cfb068b0478448bc1251140c09c602782257c122e92150d1504944327219291b0c8d87436221b1525bc8cf7033e033ec19fe068d034c834dc0d8c06b106a701a30122e8476024ca296812be0a7e49f70329d185e43ce2524193a0932847e047f135489410a7e834491ba8200242bc40b41729172e05cc05cd02e6c0b9c12d808e5846e4122e848c49d004f050800849442020120011fe138344a384f1c0c948d8646c3a1b1119ee067c067d81b181b2c0d4e238505ca431501784266812af09aa0649820021251102c934f44430221c088804450232048340c58064e47ff819291b0c8d874362233dc0cf80cfb035a81b181ab40d5e06bf04261194e860d061f21860160c8b5f15af0501144f0400424a217291ffe0bc702f104b3d0c948d8646c3a1b1119ee067c067d81b181b2c068606a7035781afc11c2061f218602706081644430221c08ca0a9e160d04004202023ec977c1b311b3c8d9a06cf81c881cdc415a0a0a8534219b0400424a217290c9c91cb048ba123108e8041c0977a296812be047e047f04d8d0bc2060d097881929241a48be245a329e269c862a099a0192526a88c2f061f235ed1afc8cf7067d81a541a6e0d2f04dd120b83272329d18f68d8e433e06c28982133b820021929265c86c5420e033fc976c4d0820c610e646cf838bc1c6c4cf21b8e86e546cd0367c0e320e2f02c60b2e820024ca81d7e11cb08f7046e423a64c721b0c86c4467b833ec0d8c0d7e2413064a42f2a361d0cf81ae6080084944327225d82634851e051f029f90d4a8d4e467b833ec19ec0d16040b223bc24641001092891cb08dc8245d09188816441b011d025de895f0232a1a110d0c8d0f467b833ec19fe06c6036201b002412192a0800849444430221c08880498073d225d808ca86844343233dc19f606c60362047ec32543ffc0b141d4625261c520b9485e12539049448f704998346048c855d85a28277227790c3022de25cc126d240f064e4617842312174329e1a6e06b5084604f0867b8d7b86c321b1519ee0cff034681a309684100109288409023702378125e077e03c0924188e9848c82e522f1c0bc4064a48ba8622867b836180b1c192a080290e646cf83678082c889b046d21b611b6c8d9a036881cd40e4843921b3686ce0dbd0d9f1c6d045e082d0d9e082d08ff25670c7b0c93048018f7062c0bcb0d862317042813bd0a5b0617830f91af68d7f467b819f80d1a0d4f08e98a7e832721a651a6c8cf7033f035ec0d9046a60c9c8cbe0325227191b0c8cf70d3304a142a5243b46e3c33dc0d32271a1b341b620cc22c7a0c9c868d4348233dc19fe0d7b06c301b24187c864a4617832f8653c197860fc1700117e25ba140c149a14dc096f08e9a1a390cf80d07034e022dc80c41b188f04125114b40534024ca1290331449b51b0c8cf7069b8277d134c49820b94864e4324a192917cc063404efa34dd0d388cf7033e048ed1b1c47320c9c8d8646c3a1b1119ee067c067d834dc1a7606c6034a01a801afc04f0461f2296c0a680a560653a14000cbc099a028287468327233d919f48cf7067d8361824768d8f239f11df122d0ca7431a0cda82580a7e840b223ec24cc17291af60d86061f22f7c324c17290c9c922c061f22f7c0c2806494653a361919ee1b1a0c9c8d7b46bf233dc19f606c603620329d0c68192612be13c20c9c8cf6467d233dc19f60d7b06c30363c187c864943348ca78653a33fc364c19f01a8e149a14ac05000a0d0d9a03670379c1bde437214b60c2f240f1013431b04d582e5246ac3274172909e08d37434e233dc0cf80d7b06c301ad8187c864a42f085d182e5219390bc2062a08fa8ca7844f04a1852d830bc187c84f046bda33dc69bc18d48f0417290c9c868d468f21a4119ee0cfb067f835ec1b0c0d6e036491ad831605d184af90f3862b0ca788e5a18580c9c8689468b21a3119ee0cfb067f81b181afc06c523a10494425c825bc24cc30f90c92864a431a01978653c17290d12917942e521a31234e8cff02f081b14325412510c9c89470252029f914b60ca743151101823b048c82e52193919ec8cfa467f233dc19f60cff06bd836181b1e06b80325217450bc2062a061f230bc653c17290c9c8689468b21a3119ee0cfb067f81ad40d8c0d7e036281745187c864a4617818a8653c33ec6b7433dc19f606b50363035f885042e590bd4462a08008432043388168316064a85eb8ccf85cb2138917dc137a09f209f60ebd0c9e42db019982b8c1ad42e8c1a111a1e8cf7067f81ad40d8c06c0214105d1467b86b5852d8ca7861f24470362431b82e8c45bc6c3c33dc6c34361919ee1a860cf81ac60c24333e154c055a157f0db6487fa1b440b6c07240b93040148a922db821cc85c946cf839190e488d9e037081b380da206e806db012b108f40416421b011a90858249a0802849548a4210d810ec041646cf244a01b3e06e509430495489d841700b908926439121c911b3406d106e3836d80942896608d50495464f244bc09428dc746e7236681b4c0722039c017250b6c446a092a84b5025a011a9124c86da46cf86e1864f21b311b3c8d9a06cf81c881cdc10eb21cd085708d905c012dd05d143070622867d8d7e882284a185bf8cba824aa32790dca07050723839b821cc84a142e4212d80b82054a46670cba824aa440c11b486d846db236680da20dc7039210e88200a215886741834331443c42a541255193c86d846db236680da20dc7039a81c9009428cba42e085c884e304f086cf86da85330cba86cf90e68339054a83390cba86cd0e0786cf8e4782e4216d80b8232ea094284b50b910e470737040242e4c2e591c9e0e6605dd2325d0bea326e1b341bea09ca273e08028b96426301d080ed80f1e03ca827f810fc1034426f2367c378c21b810ee105a138c40620800849444430221c23344264388c12510c9c8ca7436321b2519ee0cff06bb01a40183e88960933067c034e09de86b7233ec6c7c1524201285c6439aa366839141b3838d42dfc0c3415fa197632ea0b94864e467b2429c844c17290c9c868d483f233dc181c0c0f20370b9642f3017a464dc296c4ef4414084c41001200a125220aa326a0d9c37be10f4105a09a413720d9c391a0b94864e48492303c21189052194f05ca4327230fd0c428c0e033a8ca782e521939181e41ba0b94864e467b233e919fc8cf7067d833fc1af60d8f035c107382e5219390d1a8d1e4348233dc19f60cff06bd835b80d9210500653a19d420a40621430b05d1824a21f1824cc12511ffe07c409330b7b0b9105c842e4a170016dc1286092a897a04bf04a1825c01164467c12e8089211a21b7e86e146cd0367c0e6a0e47080485c885cb2301c0c022eea0cea060d0c4506740617862184932249d121c08f7082d0b6702c205c982430239c48fc27184ef436686e3c1005172c84da05f7010590840138a0c1c15a6095217260c0413861b340d9f036601b84082c890e124d0d9f073704024813c10050dc206f108162249d0840137a08028d9e037081059090c249a0db406e507238236908d8849542e421725096a095609430dbf46cd06cc86bd8c3f82920145853f413e42774296c809c13e409dc853420190c2f09e304d8082d06e50236222fc250c12851174105a14ac05350280050488020c9e8200212510f641002102d0cef033c8cba867d233ec1a3c1266

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17507 21602 == pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17507 21602 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103)) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 72, 85, 90, 113, 153, 169, 180, 193, 201, 207] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b36 b42 b45 b56 b76 b84 b90 b96 b100 b103

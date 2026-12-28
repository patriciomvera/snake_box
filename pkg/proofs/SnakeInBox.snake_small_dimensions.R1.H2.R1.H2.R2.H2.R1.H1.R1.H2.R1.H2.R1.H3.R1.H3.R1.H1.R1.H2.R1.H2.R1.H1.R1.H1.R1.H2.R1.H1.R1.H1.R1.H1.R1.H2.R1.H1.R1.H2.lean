import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 8247209713667)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44532435656719) (leaf 44532435656713))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 88520417992841))) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 31338833174565) (.fork (leaf 31338833174537) (leaf 31338833158153)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933703852103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 48933703852101)) (.fork (leaf 44535120437257) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 130305886871749) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232238784527)) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48933972287513) (leaf 103972048137830297584173080))) (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 61030211084387))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227361) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506033)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17dd0fff823f460321f1d0bc885f943e65301985e4831a414d21f3297f4c5bec3c3137e98f5a8db824fd30cc50671876d257d3080105e4824442a220cb096f4c20042fba1fff0f5885ac43c220a910ba8823443da230f1163485e643f32084f0fa782b3c3d9e09cf05e7874f43a9e25691e3487bcc11b6236904ad82fcc3d961db891b4c315410a62b4114b08218a4ad31ec3064e8f1a43de60c6b0bba8243418ba16b51ca487e342dba226994708271a78d30acb0edc4b1a610020bc90fff8d7c4466227f110048b9843ce209710ab88585c3f6e1777057b85fdc181e160f0f078780410521df711148c8a44d5220a9048649aa62fba177d0eda85e443f56086b0ee187bcc2be608db0f2d8ad04618120a98bee85dd42e0609231c948596c3de60a2b046d85e4418aa1dc30abc8d2c272530c5515a087e8c46c238b10f2a8336c2af215f30b158781264530c5d14e4488a61216150b0f79857cc3a3608db0b658796c56822ce09fe4c5c6c17e60ada9be4c5f2418a61e7b0b7d87d9c43a123c98f0a878242d3a1f6904ee8a3843ef529c98fee8314c2d460c9d1ca485b742e4e1f27045385f6c10760a3b0be385a9c18ce09c70eb38b924121a09750bba85b341406157d0551831d418e61f8d0f7e82ff42b26088e9ca4c78d46c021edd10a4c7d9c7c9317db0b934b9262dba17270bed879ec2f8e16a71a908f62418aa1fdd15a08218c2f460b7305118c3042d9a08db04fa87bcc2afa1fab0ebe876d27b130c550bee87f743ffe165b0f2d8256c3de615f305f98546c3eb608db0eed821ac2f160c1b042e876d43ada083d0ebe829242afa17a504fa8744c7611270984598308a76130c550fee8314c628217270bed85f1c2d4e1f670abe8882454120a330b198c3043ae63a09854a821ca54131e5d0f9185b324413085306298288c3a4616cd0b69879742c660a329004c5f7410a616f311f8891824fe317dd04298212c4b4223f18f7982d0c2e8621809af8c5f743a1e0a3d049e8200479e21d810b79827cc3de615f30fd5829ac3b6a36e09e78c20042d8223a104868312c5a8217749878c20042fba1fcd193887804120216c111d08243410960c4b05258792c3de615f305f98302c2cb60a6b0b8d87b6c56821775049e8bd8264e31fdd0fff8b54465a226d10f388585c3f6e1777057b85fdc181e1e0f044782bcc2aca0c5d0acc898c43bba1727045385f6c147608270a9385a9c3ace17cd1158855f413ea0893043648ac63fba1efd05fe87e4a696330c11258c2a543c0938b1862a8ad043f4623610f2a8336c2db615f30ff9858ac2f9626409198c31ac14d61ef30af98596c16360cdb1898cad045ec121318bee832f42eea2d41058d498c62d461ddd0b9387c9c2fb6083b0f3d85bec2f8e08270a938319c3ece09c70be6897443f1a16b50486825d42d9a086d044985c4c154525d18be48314c133a1e9d10e8c76a414662ed18ac487e543c3126d184008d00417912ad185f9877ca65a30bc9062a8214c2f6e1ecf05e7832a410961e4b0f798302c1216165b0f6d8ad042da60b7304318770c2f212d5185e485f243fba0c530fff820a4175209911a488fa4417321517043b8213c2c9e1f4f05678273c185e0a8f13888566415e60c5d041187f0c3bba17270bed879ec2d4e1f6705f3876a42afa0a33058987c8c3f2a09729f48c200418aa1d810b7987bcc1596165b043185e8c2eaa2ee09a48c20042fba085305a187b0c4e221d811ff0828f448c127118be487ffc17321517043b8213c3e9e0acf04e7830bc151e15990579831743bba17270f9385f6c10761e7b0b7d8201c3c0e1da9053c856243c320cd50b6a857e27fc308010bee8214c3b0216f304f9891843de615f3049e8594c12960b9b053589b846dc121e18400879845c812ee1850282ee26dc31775048649b8618aa0c2d041682f0c13220be50b344b386100217dd13108bd8271c3083905dc4a38610761f269870c20ec2b0d20e18bed82f6c16812f618bee8214c46c2174318b08dd042da52361862a85f7410a617a30fd182d0c52c30b730b694c5862fba08530ba18e2825cc3080105e48315447421d810468879842d6229210b8c832a248c30c550bee8214c2de61df3040587bcc17e60c0b0b2d82b6c113622a091d0c2f242ec23e211490832a24b430c550bee8214c10960a4b0f2587bcc17e60c0b0b2d85c6c3db622a195a085b4c16e637410fd18e28612460cbc9450c2f243ffe1f9f0fdf832a25e43095d0ed44dc862f1209c89390c7ac4158217b89590c31743bb933218eee82f747a43095d1690c26743b5135218be482a643d321da89490c31543a320ad10b584f88618aa17190b4887ac24c4317990fcc85b843b7132218fdd831ec2fb60a3b0fb38229c704336010eee4a0863bc6157c9810c200417920c550bee8214c6d821d810468879842d621d190b8c87d5410c61fa30ea18248c197a17530fa9832a26d83080105e4831542fba09110a8887d5c2dae0ab1065e87d5412461fa29860c2f2410a60b290b9485b4a6e830c5505b98270c10c52b41862a875cc3a461fa29ea0c7d5410c52d418af9829aa6a8315c90ee48e506171229418a8482d0262830c9d05ee485062ec215b505864b9062ec21d809b20c57cc3cb526418fdc87812748317db0f3d4a906197a1d81044d8302c10152c418ab482f7268830b411220c2e242b91384186738d8044f0130418600830ec18f60b410ec4857224f0309bb0abd8229c67031671053885f243bba0bdd050c82da43b5129818aca876a2630317db05ed486062cb617a29f40c31543bca1da5046a49a0618020c3b063d857243b921d891640c242416813481862a876142c09388195808315251030c55042982e14460209e50b6987de410f22b01854a8748c16092301862a8770c2fca0af89a80c55ec14e239018418876a252031da90ee882d02420315c3057c4f80618aa0b850fbc4d80660020c529300c3004187616870ec382d043a8a09090be24d0063b020ca90ef982fcc149530018fb9833cc1465) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa651bcc89a02516b17db0be34c2d64c6a0a3b145c4fcd617922e35062a4dcd6180217c90fb38339c2dce17db051d854ec3f760c3b05bd82d043b52090904c4827225c6b17190e8c832a24c6b17c91340828ec2af608a70673876a46c02243584ae87772706b1fbb141ac5f6c2f0d30358be482f6c187617db051d85aec6a013bd58f4e828ca57ab32210ae44cf56100217dd0429828ac3a360cbd18b087d0c43ca0d0490eac5f7410a60b430ba182e8a4dab0cd90bdc4eb5617e61eca956acc6e410c532d58ec58792245ab1e3b06534f3563ffe095b0ead82fcc1816096b0f758c55241ab099d1c824fd562e0639a497aac30043ece0ce70bed828ec2d760c3b0b388b55618a20b409aaac2f7442920a329caac777452ab165d0ed44c5562a1a1dcc90aac79743bb93e558be48314c2b2a1d950ed4828cc16f6153b0b734f1562fb61f66962ac214c3b9608db0fdc8a1563b8616d2982ac2be417463f959b20820aa5f2b17210ec04de563e6616d293cac9f943c913b958ad9828ca572b0ca9064a82352472b0c55042985ccc3bca0a2d06044e656100220090ec04c6562a8a16a490cac2f6c187617db051d85c9c19ce3820954ac7ee46901329585f988a563d9617b89e4ac7ab45bca16271d208d482712b0c0b0ead4a2563de631e4984ac2c34437208629f8ac7b34454a21b9058649c562bea1e6c9d8ac58143c0a0b2304e848c5610a61d2318b08ff242da5251585158746c62c20d04988ac7bcc542921158f798596a7c2b0bc9042985d9411ca1e049d0acfc943c912a15856582ee2642b0c01134c828ec18760b410628859c42d7615bb0bed878ec3ece0ca7154c49f963f161ff304e585ee267cb0a710b38820c455492de5934c87ab4147609269cf2c30ec168129e58f7982b2a63cb0acb0bdc487963e421e049f72c228413a12ee5862a82a543a460ba30b2d8556c3de61ff3042585eac7e4a08d49c72c25e43f720bc30ee587bcc17352f658ed4824d47f321e7a9db2c7ffc2fd61e1b11b2c22742c593d658b28826743ed21f8d067d878ec3b8d3165862a8214c3e960cdb0b6985f943bca1ed89532c30042f9227a50bed85aec2ce20a710628820c42fa21da905a0855ec6f4b0a3b061d49e96474a17c89dd2c75ac181615cb0bdc48e963cf616fb0ed48d69612ba08310f0c4e696179209050f02857a413a13ea584f4823525d4b1d810644832a24d4b1ef3046d4ea96169a1d8c9552c59443b5132a58f79828aa454b0b230f6687e8a594b09790fdc4d296100216f104f8876043b6a0aa10a864fc9617920c55058c8546419513b2584008558411c21d809192c748c2da53d2585f985c6a5a4b178b05f982eaa4a4b1fdd150487c8c5e0931258fee85ff441893e25862187afa5c4b153f05bf8775c17fe0c2f0baf857fc111e1ebf05db8de142add3825860087f743f6a17b505a0855f43dea0c610b4182232578b0c010fee87ed42f6a0b410abe87e8410c2088d044187a14130a0845063c4db163fba0c531da287754108a0c791fa2855f4648a0a330f4e85f0c3f1a20c58ffe856ca7e8b1fdd045185b342b0609849da2c7f74126a3545045185b342b061e849aa2c30043fba0c530abe8c91414662785048a859d418f20b410fd082212648b0ca30b6687eb412e52c458fe18276413f1244584fa831b2708b08010ef987b2c71c21d809fc2c2ce413492f858bc2831526f0b15cd18c249e1618a61e9d0f5987e32670b15cd11c2c310c63093d858fee87ed4191a1f0d1c4282a0c2af9318592d0891845cc22e85844587a2c3de60c0b0e8d8236c3ab631309e42c2a2c7d721d0c9a42c32f4490b1ef30e8d4e2163fba0c8d0f8687bf43a9a0b8c9782c260c12e537059d8282b2a4e0b0bf305454ec163de60caa9582c314c2d4627089182c208c2b653d058fda823d43e19350585f9894163d960bb89c82c56ec70721e3b0f4e8f816194e0bdc9702c300457f2099d134c82f7414761f270653830ec18f6083b0f1d87dec2b761f69050482d042bc2087105d08572257f30c010be4887e42bc217e105a0830ec42f20a3b0abd876a243f317c91c7c8c8843bba15c90b938329c2fb61e3b0f3d856ec3b5217e904384e3e62f920c531ebc876a43cf60b7b0bed854ec2e4e16e719bcc2f743d3a3d389ebcc5f241432081904388572413763179851d831ea42f30c5305ed830ec2fb60a3b0b938339c4f322698913cc7f741906088304b94d1e618a61e7b05bd85f6c2a7609470b9385b9c126a0bdd0eee87a7478b133b98be48586458b209350f4e85d1c17ba153b05534c6e63a1a21b984ad8fae617e6096a975cc25743c3136b98bdc8218c3d960bf304ad4cae645b21f670b7385f6c2a7616bb05bd89c625173099d134c4c2e62e4e20b99d20876a27e731da90f3d82dec2fb6153b0b9385b9c3bba3d398f2e828ca5a731e510f574d4e62f920c530abd8751c114e0ce7134c876a43bba16190aae824d4647309b30519488e62bf20bdd161cca3843c0d3439851d890e63a8e09349c1cc5f2418a616bb0add85f6c3c761e7b0fb38329c3b520a330aae877727bb31d0d05dc875ac181615ca9cecc7ee41a0929d9994c828ec4d3121d9860087f743e6a0cb504ce82f7444d21d8c996cc20ec138d22d9860082bcc2faa36010e9f87d9c19ce099d0bed828ec2d76177b061d859c418e21f690f5082f0416812d598be48314c5f320bdd0eee87a7458b21da90f3d82dec2fb6153b04a385b9c126a3c598f39828ca58b317c90629855742c320a33049a87d9c7f3317db04a34be66473217c89bccc28ec114d27998eee8ee663d3a2b998aae828ca67330c9d104c48e662e4e0ca7055385f6c3c76153b0f3d856ec2e8e1da90638830641269269984538339c5533360105ee4ca663fba09a70eb3855f469330b93064187e4a71330c850b0385f6c2e0d209985798ec627e3317c904dd855ec4e33390106384ec6618021fdd05ee85c9c3e4e08a70bed820ec147616a70f138759c3f260b930641855f43e6a0ab505564c86618aa) (ReplayFast.packedGroup 6 0x16f3058c8d40a7b870bb914f28d70e12560cab0f228789253871da9052e8c6d243871ef30ff54fb0e2b6e0c450f374db0e3d6e0c4505374eb0e10020b1b0f8d8226c2be61ff3060582aac3a56080b1bc14c30e63fa08009061c200417920c550bee85e643f320859062c87c04106e09b9062282b2c3d1e1ef30b8a82c2c14560cab0b028ec543dd21e249521cca94159532439b8282492448729fd0bdc4f10e10020c550fec85c5470870bb9056587bcc2de6092b06558de0e3b021e450b4487892570717c9062987eec644217db0f3d87d9c7b9a1da894c1c760414720bb890c1c5f244d320bdd051d85c9c3e4e16870bed820ec3a8a1e7b0fbd8d3d43b520b090fb44c20e2f9239fd0ed4879ec16f617db0a9d85c9c12ce16e71f014f40e3b162485197e4d40e3de609f1196a4e40e3de60991131e4c40e3f5217909081c5a843b013e0386768d80a5c070c931fc24d80e18a61ddd052e828cc2bc62203854982e4a78071fdd0ef682f743bba37f51401c290c2c86157c9001c2f8c2af93ffd8f4e8f3325ffb17ed0484877224ffb0c010fee8314c14b2165904ac87f14154a15e312364e7f619da203c94fec5d64197931fd8b798cf543b013efd84258292c3de60bf30565877cc71f932fd8ec587e2c3de61ff30b798272c71fb0bb9147ec20042fba0c391c70832f44daa1d8093bec58b4125a0933044e4cdf62b860cbc91bec5f742f06209c96bec20042fba09610fb087604732a080b0bc18210c1816267d844d832f274fb0c0b044d4a9f610a61d1b0b8d87bcc17e6165b056d8ad0450aa2368983ec2d643b01207d849a8251c168e17db0f1d8ebd42b76167099dec20043ffe16c10660822743a5925bd8bbe8780c197929bd84da87602637b31851b9e8aaf27d7b16b10f588a48411a21e9113684aaf62fba1f8305c1832f2797b1f5106544b2f611161e8b0f798302c11b61d5b158e482f62bc615b29f9ec7bcc10952f3d8b6885ac26e7b1d1b0b8d8226c3de60bf306058222c1496080b1730494f614660a5d04ee4a4f63d9627050f58484f6177216d3135282b2a6c7b1ef3131ec222c3d613a3d851d8269a547b0c5305ed830ec2fb60a3b0f738339c7729383d8f34877e2507b17cd04364c0f618ba09dc901ecc4b418020c550fee8a3b46e3a15350f9a822d4196a1f97057b8593c193e15df061f878fc137a17bd0b9b87e1469ba15cd066f826743e1a374d134c4d3764eba099d134c82f7414761f270eb3820ec673a28cc93aec85743ace0b67051d878ec3a8e16c7049a87c34108a0cdf11c282eba42bb0c531d4e886742fb61f6719ce828cc3e261793182e87c34158e0a3b04538a17614ba1ddc982ec5a8c19be094318c282e9c175e0a3b0422890e2673b16a30af1856743f262699051d82b1c174e1f0d04a148676128e0cc7049a87c34108a3f1c9d4ec314c3b060c430bc987e4c19be1f130af185c3414663c5506634827610860cbc9f8ec337c630a0bae9b8ece8743e26099d198e4ac76739a0862998ec7f744d320bdd051d85c9c134e1d670bed82e4c2f260be705f1855f414ba22789d0ec314c5dda3bed134c82f7475da0a3b0b9387c9c17c61d670bed820ec45621f6704f38ee5277db1fdd06298567414661f67067385f6c1476098704b38269c2afa0be310364bbb63fba0abd04ce8ebb618a6269905ee828ec2e4e32990bed8578c71db1f6705194a3b618020c5314168dab4133a269905ee828ec2e4e0c3b194c85f6c168215e30fb38b9b41465296d8b0487724635a30e1043d4b9b616121f910fb487dec10761f270f2e8577278db0ce705198229c42a9246d8f89828ca70db0a2b046d8e2042da5206d860085f243fba0c530ace855a4184a15d90efe82d043b260c3b0f89828ec19ce0a3298d6c30043fba0a5904ac85f126d5b0c010fee82f8c565a17db05ed8ebd416820b090aec830942b0e0b87041d878ec2ace0b3b0fc98ecb62bfa09209596c5f243fba09870b938259c17ba1f930ab4877f41849312d860085f243fba0a590b2c8256415260aa50bc38211c2fb60a3b04c389a642ad217c49416c30043fba1fff0f9a825f42d3e17df051f824fc3f0209bd1a264f7362b3a3d3896e6c5f2418a625cd9dcc876a2739b0c550429875cc52c121cd846d82b6c3de60bf305658e11416b217b89966c5f6c2f8e08cc9e66c5f247e720c529a66c31743e9924cd8eba87602719b22d50add4a3362d4609c704338dbd27e9b38410f868dd3614760ac693a6c59442ce13b4d8618829c2569b094705a385d1c2fb61e3b0a9d879ec2b760aa719c04c53618a61e7b05bd85f6c2a7609470b9385b9c126a1ddd0b0a8b13614ba0a329a26cc8342daa1dd5052288232609b17c90bf68fa34711a16a30fdd831ec14f6167b191085f6c14761e3b0a9d87d9c4d3217a70bb3892327d1b16a30f3d82dec2fb6153b0b938769c12ce16e70eee82f74491b09431bfa4e2363b9215c90b04886d2411b1789148685b243f76087b0bed820ec2bf61587043387764184a2b051eb289e92521b1609057685f242b922bd50fdd85f6c3cf629549506ccde43bb9320d98fa85e2447e93c0d9406824d47caa1f250af182e4a501b0c530b0a8771414661f1305c94dfd618a61f930bc9832cc14e60a3291faca7d42fb61fbb0576857224beb09350f628329253eb3f750be44c7d62c120aed1f7ac772462f238409b7ac308c2b1926f5981a82d0275eb0c010be482f6c3cf63cf585a087e443b5134f5860087f6c2b0e0b410610820842f893f758f3d8a6044f4937758f9c877d418c13b75840985f0c2b6533758be4855ec13f62d75975c876a26aeb0c010be4859c42d761ebb0add85f6c10761e3b05ed879ec2df61f670fbd82d1c194e0b411b008fed43b52159504c48d6927f6b17c90629828247b6a17690ace8ced6126a1d9505194f6d618a61f690aee854547a7139b58aec859d4124131b58ace828ca436b09890ed44fad6142a0934975ac2fcc185536b5844c823524d6b17c9062987874123a1ddf0f0f85bbc3dba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d47067389fac12692d9b8b438211c2a8a0aa49ccdc28cc3f2a093498cdc82e4128d219b858a823527d370a9d05ee4ba6e2f9234790ed482e546772278a994dcae2c3bb9229b8af487ecc74552c9b85d987e8a6937085305158236c5355289b846d85b4a613721150fd14826e10c63f95047c4bc6e14e21671060085f445aa92b1b8600829c461e60bd105a04b46e172a1fd1049a8f62c14e1291b84b9828ca62371e7b05bd85f6c2a7617270b738e86e541a0c52950dc315410a62c730adc82b2c2d961ef30af9828ac11b6082b18d585b4c2fca243293f5c245414653beb85ca824c466e933eb867388fae636a26989ef5c5f2417b60c3b0bed828ec128e269910f5c5da412693eeb84a38751c2fb60a3b05ed831ec49d532eb8be48314c2ed21515129e4d3ae1476157a9275c30042b921dc905048f9aa41d70c01062982bb472e60b4105048772441e61fbb1910856742fb60a5d1c764e5ae3bea17390f188318242d71fd10ed44f9ae17120b409735c7f7418a616850542833542f2a17390519855f43d3a3b749235c57cc2d95386b8af985caa50d70c010fd082e843d093fab85d5823525f570c010be4829c42ce20bd10fe88f3d247570c010538859c41742082105a04e6ae2b121da894d5c5b4c63570c550e91892c27d5715bb116a82f726d570c010538859c42fa21f9105a048aae10a63f350568858141456162b0f79857cc1116165b066d82ac410c62b41054887b0c2da615f90ee182a3a6a570c5504298235440e61e049895c30042b921dc90f448b2026c57165d0ac48af5274570bc9062a8214c3b8616d3046d87b6c3de60c0b0fe58792c1952099105f287de26f970bc90b2d8796c3de615f30425820ac195209911f004972e1002165b04ad8756c3de60bf3060585bcc1096096b0f458c32a659716d31165cff2419793ccb8f9085ac259973f350b584d32e168224cb8f44828c43c3128cb84988786261971d8110f08fcd45e971d0d045085ac24e970c01053885aec2fb60bdb0b7d82d043d121e1892a5c2bb447162e4b0aea8a62a429722b105098ca625c973f0b1e85829e46fe6165d0ac48c8843d913c4b85558b08c2be609f313d94e12e2f923539051d831ec2b9208190ff489e2e3bba093515c5c2a9c2a76174691c5c5f5455153d8b85a3878ec2b75358b8ff4824d24b170c550fd282fba5317353918c5c28ec18f63e8b8ac4857225d171fdd06468902c3dfa157c9545c30d46c021f67057385f6c3c761fbb0b038281c3b920a791bf94fc2e3c0e083b0f93890d24e1717c90fdd85c9c3d92230b840c877727a170c010be48314c100e0a070bed878ec3f76172705738777417ba08190aae87b2414660a21041085acc17f1240b8fee87c3415060c8c9805c2f24109628730568832a26fe72f73060049fce6c0217c90fb385b9c2fb6153b0fdd85dec16f61da904a8828243ed20add0ee44bbce2f920bdb061d85f6c14761fbb0b93855ec3b9234f39eb182f7249e70c530f39826742bb930f38428859c241e71dc918bc89a625ee70821051085be24ee717c905ed830ec2fb60a3b0b5d855ec2ce20a510ed44e5ce2f920c53061d8865414760a5d0abd8339c4d3231b50ed44c9ce62c20ba29139c200419c234129639c20dc148a0a8e9239c205c148a0b169439c772c14562a949039c748c3fca16d297d9c54dc148a1e2e93d9c20042cc20b610ec04cece61062c1291d9ce9f446f93db38fdd831ec2cf617db051d854ec2d4e1f67045385d9c780536b3840082f242de6084b1959cf2f43b0122b384008222c15161ef305f985bcc3d9629829859c968c177120b38bee88df42f722cbd0fd182ee456671f7d1999c240c19792333844a85b4a7a670cc7056385b1c2fb60a3b0f1d85a9c3ece08a705b38f00a6c670c430486498ce2b9a08de9d19c212c14961ef305f982b2c2e36237d0bdc490ce3b8608f89c19c20043b0226d11c8185bca7fa715d10fd4822c26fa7080105e48f8843f521d810b44829227ba72c23156987bcc15960bb904d188df41636171b0af982fcc2c560bcb13204ab4e3b960a2b049587d6c3f721e450f028249412461d2304894834e3d6209911f5e4bd4e15b639cc9ba9c222c2d161ef30ff98236c2f5639cd046a4b54e17922653062a4954e17920c5504858222c3b5608b1046a831a42f212653863487ea411aa2d2505244894e12061fa29e29c5f742de61df3040587bcc17e60c0b05658596c15b6089b0bdc8e734197a1f7d043148e4e100217dd042982cf4168617430bd18596c12b61d5b0f7982fcc181616f30f6587a2c452727210ec04f24e2e8617a29649c2d643d22293d0bdc4e24e3fba093b1b31854ec2c860a431b89c569c2af9271385e482ee47b860acb054487bcc55c52d1384028d44e2eb208f89289c200418aa17dd0f9e85b5c3a1e0b1f1f61876042e2a1fd904f98cb8c782715f305554b04e482631e29a09c75843b012413860085f243fba0c53052c825642fda296d0ed4879ec16f617db0a9d8261c2e4e16e70fe2877742bc62c4c98f1c30046b4628e29f71c20042de635c305908760275c733a319714ab8e10960ca89971c5f7410a616630f318249269c70c010bc78a38a71c720c316b14a38e168217ed0be482f6c187617db051d87eec2af626990ee48f58e2ad21da896b1c31542fba08530b8a87f6468c60bb90b318798c6485366385ed830ec432a17db051d8259c19ce37f5134c4d18e414608009231c31542fba08530b8a87f64474616630f3182afc124a0c4319d1cc454195523a39e218e28c188608be9ad1c33b45c4525a3840085f74147216390ec085bcc10161ef3060582b2c1136237d112148a8e69460a370422858da69470c450522858ba714708011d6188df4708520a39c2282ee47b860bf30565878ac3de616f30495832ac3eb61d810f2285c84124a388105828248c12252e2390c1826747ff9262384008760413e615f30b85858ac76292c23865582aac3de615f3056582c6c46fa0bb89fe1c200418aa16890544876044da2) (ReplayFast.packedGroup 6 0x15490600831543bba17270f9385f6c107616fb05dd8781c3c321f090ba885d0410420a2112e588acc17f216b10f618f5026c9f0c010ac48a13c2a12095d0eee886542e4e0b410bed828c45fd1284f862989c2c3d9217db063d8c8843ece0a3b0aae89a64153a0a329ec7c327414ea16ac9ac7c5f243fba200f1147820bc2b7a1fbd05178d4e414760c7b0ae48fa347355228f9b8785ffc6a720a3b0bdd831ec2b921dc90ac485f24741e1da89b87c3004501e3539051d830ec2f760c7b0ae48772472820c010be48e83c3b52312b1c2587c24104237f69d07c79ec2fb6172705ee8903c68f12c0f865985eb41725240f860a8fb5c6fed280f8fee8b5dc18a5200f8be48259c4aee20b89bfbc5f243fba0c53066a82454182a3af70ed4879ec16f617db0a9d85c9c12ce16e7137b8b5dc743526f78bff8e86a75ef1fdd0629895dc76ee30f7051d8d4e412c6156305c985ffa61ef0c01061d831ec2b921dc90f448a50276ef33770bff8a62a66ef1fdd06298e9dc5aef09630ab182e4a4aef17c90eb385d9c1476153b0453859ec3bba08190ae44e9de180217c90fee8314c6a720a3b0bdd831ec3ff61e670eb38852c2b921dc90f4482064131217e90f8487774144217270f9385f6c107608070b8387d9c3c0e0a3304fc829e4796e2ab785c985e4c13fa0a129e5bc314c16260c73065c87a12716f0c010be487f7418a60c7d053e8230c2d8616bd0ede877fc195e1565057985fb460ae26d7060a8bf5c2fb60bdb0f3d876a412ba1ddd0f938229c10760a3b0f03831ec2b921dc90f4482d0410420a2104fc4bf5e180217c90edd87eec2c0e17270ae48772417ba1ddd040c8bbcc7dae09f905108f9aa7daf0c010410832743e1126d7860085a8c74ae15f90f7c8308466ae17db0edd87eec2e4e1da704b38772417ba0c9d0f8482f1412861f9299abc30042f920bdb0f3d82d043b521e890ae4831ec14761d470453824d42c321ddc9d2bc5f242c0e1e070bed820ec3cf6087b0aa3876a46b1615c8982bc5f243c2a23970afc8781c1076087b0f938ce5e58821dc891cbc5f243cd20b690ee482f746f320c7a94cbc58843b1931978fee8314c692e3e1704b18558c2ffe0af30bf689e0417260a3b0eb34d25e2f921fdd063e829f43bfe0af30bf689e0414760c3b063d857243b9223ab1c9385aec2b7617db0f1d879ec194e230b0ed44f85e2f920c5312d38b19c63ce1d3f0b6f82bcc2fda38411f3d8fbd414761e09063d8759c40b615c9053885fa43b521e7b0bed85c9c17ba1ddd1af3c2a74115a0a33053982e4a63cf38e705798d8042f7e1f670673827b42fb60a3b1f7a85aec3f760c3b1273c8eac2b9138e791b387abc2f7e09ed1c208fbd414763927061d831ec620e334691b3c5fb470820a3b061d831ec6cce0b2f1f7a857243c12205b11d54d99e64ce0cd5048a87854780d32679e338899e724e3ef49e33c5fb4668d2c678be487f742b7a1fbd051782d3c15e609ed1c208fbd414761e09063d8816c7d1a15c905388d69e2fd21da892d3c30043f9a27871a5385e04145e0af30bf68e1047dea0a3b1c9385eec3e12384b12094d29e2f921fdd1893826f42f7a1d3f057985fb470822b4d1f7a828ec126a0c7b0ae487fa4724e3e8d0ed44e49e2f921e691f1d4c49e2f9227c70f5782bcc2fda384115a68fbd414760935061d831ec2b9223ab0ff485aec2b7617db0f1d879ec194e34f293e3c30042f923ac71b0087d9c19ce16e70bed828ec2a7616bb061d82dec14e2167118798294452013ac79da3829442ce216bb0add85f6c3c761f6705a38329c126a37470ace82bb417b937478629893cc14653b4799a385fb46c8d33478be48e1047dea384b051d876a44ee60c7b0f3d857247c8f17db0b5d88eaa6c8f17c906298b4e42ce22f9911ed85aec2b7617db0f1d879ec168e1da9049a8fe1e12ba1f951dea857724f0f17d5066a8b21c145e1eaf0e9f824543c2a17c90629879442ce216bb0bed879ec3ece1da90519855744776083112a589d2a590f0ced1c208916c147617bb063d8f41c180217c91f7a8c41c12d21f810a97830543e113d07860085e042d1e1e15060a87c247de931078be48fbd42b92096911d58314c2b7638390f1d826cc7c093c07860085f243fba0c530f2888f6c606a2a651f8c859c414660a3b0b5d87aec2b761e5d04d38759c2fb6083b0f1d879ec100e17070be382f9c3c0e09c704f382d1c3b52083112928db142afa0a79147d4e3ee3f86157c947dcb1143f860b4104fc821843bfa08030b66831cc3b25337b85ed879ec52013d7b968d824d440fa0b4705e8878ec5675317b8fee85a0c19713e7b8fb385b9c2fb6153b0b5d85c9c16f63380913dc314c2f2a0c730539832143bba287b9f2485c1a60f71f67067385b9c2fb60a3b0a9d85aec18760b7b17d548eee18620a710b5d85f6c3ece21ba9cddc79442ca21d1498ddc7564178521bb8629828cc194626da9b5dc5454773526bb85e6828b275772273046c85ee265771f590ec048aee18aa085305158236c2da61d23054a8341261770bdd0eee82a747a712f3b86538f4ec3c7617d1159dc56ec14e1333b862e85db43bb93d3b8b938329c2fb61e3b0add829c42ce208311d7a4f8ee2ad23eab0b384d8ee2f921e090ed4879ec2fb63ccd0b938fa6a587716711aba85aec3b1217d10bed85cec6ee93fdb851d87f9a5fb716a70bed8769a4fb70c010628859444de933db9c368214a47b717c90fb38339c2dce17db051d854ec2d760c3b05bd829c46d563900936dc30c418a60a71062e85aec2b7617db0f1d85f1c3ece0be7065385b346c020a330eee826b42f2a097295adc2f2410a61f6504a24f56e17920c5506748fa924ab71fff044e4e56e2d2e0c65064b4c56e3eea1f0c90adc777417ba2e5b8b2e8a70a6cb71e4d0b914996e3b523a5b8eee8a96e7c921e7a992dc31542f0a15b89e2dc314c3ece0be7148d4916e72e6165d10ca4a16e4f0237a5158d4816e2b7638390f1d82a747c09279b8b4a832a27737159d0ad94ae6e18a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0a9d8209c2a4e16a70fb3874ec3ef61d470bb3824d42aa21f693110832cc146616730f398f5fc2f260a83043682cb42f9962218fee87e4cc382157d0efe8ecb298430b251e098336aa843080104318e67c12b622730ec082fcc16b22294a810c28ec60816021840085f744f661d8133e089b543bde09ef065e59f06100227b30ec087d642f716bc18f7188ac42b6573c18fee8324c2f2616830f525f7062bc60c24aee0c267459fd6dc184f196d029b830c55044582b2c2f721f591368874645e7969c19f9a8d7fc4f660a3911c95870669321fdca0e0cf92417b57ec18ace8c0f2bd8308010bee823643eb22a40ab60cfcd43d6166c18b538269c2b4e17db051d854ec3f76157b049d8c9fa85836f411158856cc547a1ee704f385f6c10761e7b043d8c9fab1835b811779824d4d0826f80a860c214c3be62c9f05f98548c4abd6f4186008259c2ece17db0a9d82f6c2cf63440ada0c300418a60a330fb38339c2fb60a3b0fdd830ec68816d418f7982fcc3a3608db04ad8bd828a830a8304365e5062e0a0a78aca0c967c10c569418bce87da292830b9d0fb45c5063ffe15cd13a685ada828316fd0b6287a6c3fe608aaa720c5f2412d21e150ee4831e43f7617db04035a9063c86154f3920c7dd4111952419c2593602c4830c530f3d82dec2fb6153b0b9385b9c3bba0bdd0f2e8c8e2f08309430bc9561062f2a1530b420c314c3f760c7b191085f6c14761e730fb388faadf0317c90ee4855a417ba17270bed879ec64fd5b818be48751c2e8e0a3b0a9d831ec154e3396bec0c5f2412d217691079536062f9234790ed45560610021fa3164f8256c3b0227b305f9828e44a09518186298751c19ce399abf40c5f2412ba1ddd0b938229c2fb60a3b0be3831ec159a17e90ae452a06180217c90ac482e243b521e7b0abd85f6c14761fbb061d8bff4168144818b938c502f1030c010be48251c2a8e1d470bed820ec14760bdb0f3d8599c18f61d670ee48572417262b7f05a087a243b5216090f048284ac60315c90fdd85f6c150e178718ca534062f922681050a828ec2af61da904c4857243f76167b0bed854ec2f0e17670b528271417254e018ee4928042b9156018ae48b37c14d946018579828baf4037c011b0056806625616090ed452806b00217c8b900c314c11e6177305199f0063ece0ce70b7385f6c1476153b0fdd830ec16f6327eac00cf1fc60816801857985ffa900317890ae48e0d42d496001940785ffa800309670bb385f6c2a760bdb0f3d859ec64fd33ff850a8a5b247ff268112c54f7fe13121d891c3f4d7fe10020c55125f89ecc3f4a1eb10edc85ac4158236b304c887b6255ff1789049b4cbfe50ba0a32917fc28ec187623aa967fc314c3a8e08a70673824d478b209dc907fc200419c20b0d04e085ee24eff0a570b708afa256ff150904848284a46ff21e1108f4f5fe3fba1fbb0b3d85f6c2a7616a70bb38e0fa42ff1fdd05ed824ec2fb6153b04b38569c707d327f8ee48b1fc2b913c7f84c48d2fa58ff0c010be482e24797d387f9a5f82d0250ff167b1bdf854ec148617670bc94defe3fba1fbb0b3d85f6c2a7616a70bb3855f42c86179292dfc7f7417b6093b0bed854ec12ce15a7140185e4a4d7f1d67161f8290c2f2532bf862a85c5416093cbf85a085624697f0a090ed4492fe4f660bb89c5fc5f2418a63ef51f3d8b47c724e0a330ac4829744cb52b3f9e9f85f22667f0cd1046885c8a7a7f0bdb061d85f6c14761fbb0abd8c4fe3b9215c90f048e6aa5c7f0801062a85b0413820bc304f287de2447f156504474f0fe55be0c54961fc7f74134e1d671c1fc55f42f2609fd05c9480fe3fba1f75062e87c34111a1ddd0afe85c9c2afa17db0b534b77e19ea0b409aefc317449bd25df8429874cc3c661e2c98efc584c43bf17e30e8482e4c3b9217670a9d859ea55bf1725052a8749245bf1e6d0ae48b37e2a4e17db0fdd4937e74b628de9c6fcc46c51bf17c9062e8af54171215891075876a24ebf0c5d1e4f4ed7e3ffe089d0f16876d246bf08a706738f47c1465355f8f10879d24abf0adb0b694e57e100217dd1f8f8b27c3f460b0d0e868596c3aea1ef30ec08746c2b6a0cbc962fc20047e6a25cb0b6087ac250bf0c15182fc79445c09205f85f9877cc44e52f9f85e485f743ffe170319ed877a410b9239f979d82f727b3f08530f19874cc3a59259f9c8f87e8a733f16f30ef987bcc17e6165b194f4ba7e43c217610ef98972c17e6329f97a98218a453f33bd0bc84f27e5e761ddc964fc5bcc713e1df2924fc2bb47435389f8f7982fcc2cb60adb198f4fc7e2cd6096b0f7982fcc11b6095b198fce7343f45231f8e90876027a3f0a9d181e4b47e4f0231790ae44947e643223009c8fc5f74161a25bd0e864847e10020b0d1c0f85b046c7a1d1a9d0fc7a443d62088b054587bcc17e61d1b04b58e07e100217dd058687434428216c1065e87ac43c061e8b1c4a87e8a47df3d6f0fd14f7be1262088496f7c30044fe636010fb38339c2fb60a3b0fdd830ec16822441056e8337415da39489177c5f2446de0af3061a85ffc6c021f670b7385f6c2a761fbb05bd876a415da3e8a95b7c32f42c461fa291b7c2bb442dd3d6f8bee8214c2a461e230b698dd041979316f8b1c832f242df17c9145785abc3d5e156510078d4e414760c7b0ae48c1bc3bba17270bed879ec7355306f8be48314c10321da90f3d82dec2fb6153b06238251c2e4e16e705ee8c6bc3ce62c0f05194c6be18a6093504d98c5343a2936af8be48c3dc3b521e7b05bd85f6c2a7617270b7382f746c5e1ddc9457c30042f921fdd1317822d4196a093f04de85ef43a7e15651a9c828ec18f615c91f46876a4103217e91f17c77745c5f32cd0b934d8be6bce0c529317c5f2418aa358f0ad282b542baa0a650f328559418861f1f05178223c2ebe153f05bf8775c185e17ff05db85e142dc215cd171288b3c3b521e7b05bd85f6c2a7617270b7382f743bba0c531967c297477a922cf9b2782574644238cf0ac487b22719f) (ReplayFast.packedGroup 6 0x1e790f02504263afa4e08bf04c5f249fa20c52b704d2244e0a14e09862a9f024bbe21fa505d2825dc3aee088f3104827dc97e26eb0b104dd6c4616a2680be04d9024111e54091c6f530262fb6178704d25502614c27808b204c31542eaa5df0bc04c3154bbe21fa505d2825dc3aee4bf104fb91fc4161a30950f358270c2be63b653df851fc63d6a7bf18efb832742fc63b18a5f8c7f74e262093b12df854ec19263712aef8d65c43bee6cf10acc96dc414760c3b063d8759c447e71f0a4f8c7bd4168171f1844785f74dae209f727b882984eb626af1065e8746c3de61fab0b35876d416196af18ebe8ca642ec617e304bb82364158a4e910bdc5b3c61406159926b896dc414760c3b063d8759c447e088f36b8827dcf0e21ef305658596caee24f718ee4878246d5d57718bee82984eb624470bdb8d9d443f255b718be48314c2af608a7067389a643bba0a9d0b4e9df42dae371313758535c6739a088f066d855942be60aab3d38565c62fba50b10acc9a9c4739a088f066d82b6c2aca15f305f982aac2e360cbd05019e9c62f92487106295a9c62fba7eb10530888fcff620a0331d89d6c4111e78710f7982b2c2cb64471912982ee2f0e317c90629832ac90e350712a588b0faa0e3161305499da443aed7fb18bee832f43a361ef3056587eac2cd60beb0b0d82e6c2cb60b5b0bdc9f6c4c76309f721d8c916ce2617db1bad88218c161a25df2f585d6c6180217c90ae685f5c2fc215e1188d82d0418762179051d8a2e43b517eb1911f8d77abd6348b11daf5bac62f923db31e99990c43b9215c9051d855ec114e26990eee855a410321da8a158c3234111a0af50b7a855f410ea0b40aa58c28ec2af608a7067389a645cb61ddca458cc6ec15c570b185498b0faa1631d7d0acc8916ca26247d1044799cc414c257318ab28d77ace6317dd0ab294f442fd615f30b658796c2f7208d90fbe85d6412ee0863053b83054986209f71ed99c4c43b9215c90b0492a02e2635c310600544c63fba16b50f5a827dcf062157d057a918c42e1a0a430447518c62f920cc7056385f6c14761e7b045389a6484631ddd04ce8a552b8630be1040882d02986315cd182f85f5aa8630a3b3218c269c3ace60d0bc18c5f2418a616a704d385f6c147617270abd8339c4d321ddd27e8c26744b9977d195cc876a2afa317590ae185bf28fa339cd04478236c2aca1ef305f594f462c5a092d058e85d8c53b15dd19f23879eadba30ae30e96537462afa087516ef5574614721d80b2e8c3004712679d18ef090b42b3a308010b798232c11b61d811ce6877c43c92279505c585e2c3f163d030af982fcc3fe617eb0bcd8256c13960bb90ef89f34285a31fe105a05f346100217dd050089b5413820b590a9c8240c17463d9f05e15a3463eb208d93868c7604a1a31e39065e583463fba6751135f87e4c111a0c8d04c187ff42af96751940187f728ea3080104b087d843b016b518fee8314c19261f1331a8c55f43dc60a32bea8c5f246a720a3b063d85724b2a2158922a8c5f24c4821da8aca8c24d47096319aa4a8c30042f927c011b15876a43cf6157b0bed828ec3f760c4704a385c9c18761dc90ae482e24168209093e288335468f17c51849a9514418a61d1504d98c0f2a8a30c53048a8cbfa88a3350504ad5e1466a820c00ac28c79ec2fb64480a428c23043b0170519a9c8b47c7dea3905117f5fe462f9238411f7a8b47c14760c3b063d88eac620e16bb1c25882e29723333f0b585ce46100224bf13d9828e445257d918f7982fcc15961df30b8d93242ab2309390f815964618aa0ba50f8f5e6462f92098904ca8bd92932308010bee85e643f320c590ac78c96c3e8a4e919c3585b2aed2316391e1f55a4610a608d3287051a46fb026841049a56a4643c22f3cb548c2f6417f14a91840085f7475762273065e82ee42f721e39195d532462fba67c1125f89ecc3c7217b9046c832f2d1237d812c60522462f920c533bf08335412d217690f0a854543ad24e410ee487eec10f60c7b053d85f6c10760a3b0f1d82f6c17f617070b5387d9c17ce09c704dd8229c2d8e0a332708830043fba70e10fda85ed41682157d067a9b04411194e11862a87ffc65d61f7f067f82d5c181e0acf0fcf82f7c3f7e1f2f0f9f82e14e2824c10b608c757444f14c118fff87574a0220c6f06518f16c2d0a0c850b4987a4cffc150118fff8c6142ce216b6bff0c78c419715fe18ffe857f43f254fe1955b87f72efc35a613e008fbace7c20934bdf0c7facda820c1ab5f0c7dd410d94be1963f87722e7c30c532af087b4c81c20a090ee4831ec14765dc139705578618a61fff051997b8414121dc9063d828ec114e7ec10b7f50786132a0cb9054257b8618a642e10ae487eec18f617db051d87d9c114e0a333f609cb863ffe16fea970cc4943fc61eaca170c30042f921fff05c482d0417b617db0fdd85c9c3b921569181e85bfa91c30af50abe5c3865d161f8ca870c7adcd382151ea070c314c2ce60c01062990d842b921fbb063d85f6c14760bdb0a938751c168209350f3989c5286c30c010be487ffc17120b4105ed8acfc2fb661610fdd85c9c175a1dc90ab4827742dfd616186008314ca34217db0fdd8251c2b92093505c4879ccc0c20b40ad30c30043fba0c53299097284cd826f412bd087b4c2e26179305c9827f42afa78810541824d43ce6606105a082e2445bd60618fed858ec567e083b0f1d8749c144e283cabd0c7f74b68276a1235085e4c172609fd0abe85f243fba0c5330e085e4cdb8208b30541946842fb61fbb0fa387b1c3b921e750f3487e32a3430c0105ed8209c2a4e0b410be682e242cd976a18fee8224cf942157ca350c300450fe25bf1a205aa861656172b0f79857cc2de616cb33e05f2863dc642c0ae50c30042f9215690ee487eec18f6167b0bed828ec2a760bdb0a9387d9c3a8e176705a0824d418a60b89339085e74146567218fee8314c2ce61e731ebf85e4c15061e6ca990c7f7418a60a090ee487eec10f60c7b0b3d85f6c1076)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d81058f8548418ba245b191082d0412123720bc5cc200410c61fa305bc9dce43b0216f30ef987bcc17e6088b052595b02ee7308010f90832c411161ef305b587dac10b60a8d313454ce610020acb0f658572c3de60bf3060585bcc10960c6b05b587dac3a36085b05458256c3ad61fa305ff82a3412ca64390ec085484180245d9122d82d0412127c390b918317449be2e610bf0856daf87322a50f268ccfc2b6e3ec30bf08fbd2c87308010600828042e826bd90e9891f64177e09b5122d824342eea0b4111528578417123ec3168f51f662fc60c9d0e849cf62d7b315b71f9a99c62e7b32099063a8f252c7b31d0d058685ad48bb209b505df85f8c193a1d0916f25176610020c010ec0854843aea1723062e8937c6042245b0adb9bb662fc20b40a76cc31543ab209e50bdc93a4411897ad9840082ee42f720a39183e5cb66f9b252d98bee8596cc6d23484be6cc2f242fba0853043187e8c14467559049199264120616030bb287d942b5e2c23049285fbc132a0a6506008d77c18ba245b0bc48c8843bba09c90b9382f042fb60b41040385c1c3c621d39063c82612eab308010bee832f43a360b1b0b8d8226c3de615f305f98302c11160acb04758316c2ed6080b05dc85ee4151a1d5905ac82de43b0225a30a9087c84c4d20cb10ed99be64180260590f1b824dc55fe5049062e8916c6442705985a082f041391605986008916c168217e128845be66af321f1f063282fbaaf33166504b2875ba8f33080105e48214c2ae21d7105948743c2e0276990e8d82c6c2e362a7d0f79857cc17e60acb0b2d8332c15560adb05dc8218c3f4664990ee1854e461820bb32c445da662fba0cbd0501992642cb6095b0f7982fcc19561ecb05dc85ee42c721d590ebb825dc18ca7a710447592662fba0853043187e8c3b8609030b11884f2a13361c10b41902662fc62d9abf8cc5f74197a6369043187e8c3b864918b38cc200414020b59164985ee42a6e15b7056587b2ca8421ef305f98770c3a36095b248c87e8aca331d810481875e4c4d21fb3046a5246617920c550bee8214c197a1623048182ee415961ecb0f7982fcc11b60bab0b6982d942eca08d4b90cc2f242fba08530fff820742c3a0ad30f2b8555c17ee1ff7046785e7c2bbe1fbf063f879fc12fe15290f298754cf2d267a9065e87ebc14066369043187e8c3d860a2304818788c3c060bb9056585b2c3d9615cb0f79857cc17e60c0b0b7982c2c3b96082b0bcd82a2c3ad60879048685ad42b32311b3c188ac842e4e1f27045385f6c10760a3b05ed8201c2e0e1f6704e38279c18f264e905bf855949ed22c3eb274c200418020a010ba08b8fc2d8215d105a082bbc19621e31065b831145cd54f6984008300418a61d810a9082d0451be17130ee0828cc3d3a1f8cb1b4c20042cb6095b0f7982fcc2de61ecb05dc85ee43c72307cbcb4c20042fba1d1b058d8226c3de615f3060582b2c1736165b04758316c10160bb90bdc8218c3f46090331348760416b20bc2b134c20043e4216a1041c8d96ad8d31ecb136a8e112e8d367a92a34c570c2eb236b8a234c218c3f4615c318b05a1a610021d1b044d87bcc18160acb0b358202c17724fa98e86883fc420557a9bc189f6a2cf5317dd18b0832f43f460c39222852ea62f921ddd0f2e82574875367c90ed45f6a618ba1ddd0b938229c2fb60a3b0fb38759cf35317932cd4d9aa43f2569a998a096dc42e4e0a3b0bed8759c3ece1793355487e4a9d530a3b04538339c743566a98fee8314c2e26089331a85aaa63fba0c530ef18278c2afa0b1305195f2a613c62304ae54c7f74134e1d670bc987e4c11262820a254c314cb6e2333b051d85c9c3ace17db0bc987e4c3ece171304f1828ca9e531e8d05665dca62cb6095b0f7982fcc3a361ecb25485aca617920c550e8d85c6c3de60bf30ed58292c7e4a2b94a694d64a4126a55298be48314c2a2a17691aaa564a618a609470ba385f6c2a761f670553828cc2b3a0bdcb714c3154f452178505c793524132a1e8ebd14c200418aa17dd0bcc87e6418b217853ea4508a618a6169d05ee85c9c3e4e17db041d87d9c13ce0a330a8a8278cd7823298b814c746c11361ef306058222c1596080b30a453f2618ba09f5043655f264c660b36b3e4ccfac18a547c98be48314c85927d812dc0830dc126a46910ae6877242a9e15690f0482f744d3217270f93828ec2fb6083b05638309c164e16470be387d9c13ce17cd042a828cc18ba1f75043687c34111a09931b5d85a343e9a1f05046650b2618a62b4d1f3d828cc2b3a151505ee824d42e4e0ca70bed878ec2c8e15bb1da682152c19317c90abd8221c3b520b950fe885a12ee93177f3d0055d262d0e1d870ea287f12f69317dd23a89ad261772534918b75cd261126157ca9a4c2004177226d52ae85f52618aa0ba52aa48c96a9a932b41108a9d622aa930853056587b2c3de60bf306558256c59360924a8a4d61243b9161499f9a9ce428293095d04188af5464421e890ee4830043bba2195065382d043c7608210add821c2a4930b591859589262fba165b04ad87bcc17e616f30e8d87b2c44e60cbd0b1c82ee2b0935a010be45a1262f9230f70f04876a2a0930c531340898d42c120a3b10798339c636977898400892fc4f663ccb0a9c5ee26132a7991049a8572462f21d46a9c4d6dc414760c7b0eb393dc2bb13768904005b6262f321f990adc5d626100217dd0fcc821646935798986298bcec47b63d7b191c82f72a31317dd04258292c3de60bf30b2d85c6c56dd76898f818fb9467b56689862985bec3df617db041d8251c2e4e08e7049a8c8e413b97c89840082f2418aa16550b4a832a41222151105585e2263e320a48ac44c3154112a1524a444c8d7c18a570898ae482a4c7afd60898be48314c2af608a70673876a4636a09dcab84c5f6c12cd6709860085f242f120a931ebf885fc587e09c9051d858241212157b04fd876a4168215950b2e914263d421e18bc84c5f2457aa26990b2e856743b515109bd008e37ac213) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd0e8d87bcc2cb61fa30511830c43d0a17070f8385f6c107616bb0fed9e74450b540d5b2e88f4cca8622780b7aac222c15161e8b0f7982fcc18161d1b0f658756c41654b55b3d487c5cc2aa0c310f288e86c719a0c70b6aac91cc188a1f17153e99ea2caab17dd056587b2c3de60bf30e8d8256cc9320cbcb0aac300419ce307b051d87f843bc239e4bb2acb564133a0bdd0b9387c9c194e0aa70bed820ec3c76153b04038781c2b7617470b7c831c4f2820934b22ac5f7413861f7d0bdc82b2c3d961ef305f988aec15161f1715f482114102e1d990f28830c43bae0c7105799ae562b7639050f1d826747c0963958bee82fd4d62a083d2a3482c5cfe2a096d3d4a85df43efa17b9056587b2c2b961ef305f98302c18d61d1b046d8256c3ad61fa304868f5bc2ee97a9584318b2f412b6277f05f98205c48e61ecb0ecc85ee411b21e51064b830543cca2e051b0087d9c19ce17db051d85aec18767ab90b385fc562fba671504318c25412b60afd194a59c562fba177d0fbe8ee9416196b15b1b282c5cbb4a4e14a98ac5f74ba2a1e0304818f762ba2b17dd0fd18fc7c12b61d0d05f985c0c4a0979158bee8218c55aa165b04ad87bcc17e61d1b0f65832f42e060bb8a70ac31542fba085329b29cb94c3ca1fa31f8f8596c3cb6095b0aad8756c3de615f305f987fcc1816092b0ad58746c11b6158b0fa585cac10d61ecb0bd587a2ccf520bb90bdc89dfc3e2e17030b1c87b64102e247304868743456b616970ecc8265414ca69e50ed985b4c62ca1e9513f482354185a0c4904045a7965736798938f2c28ec18767ab8b0f2c5f7412060bb90f6582fcc1516277f040b876643bae7ae5922d831742aca7ab9126f5cb962fba0cbd0e8d87bcc11160acb0b2d89dfc2f720863040b891cc2ab21ec30ecc9ed942baa50e58f2882fe42c0e1e070bed820ec3cf61f670f9399d9617ba4765bf0487772f6cb1e51170287854e0a27365922d9eae2a6cb0af30eeb58d962cf25da52c32827542c6a3601047382b9c10761e3b0f838281c18f272650b2d8256c3ab61ef305f98302c3a361ecb0f4599ea41772277f0f8b85f64102e0c3104425c9962fba08630fd1992643b860a23118a832f43e2e1d1b064287bcc2fb22a14ac32c5f7410a66da537d29419610c61fa3324c8770c2f6632cab7d2c5f743ffe165b04ad87bcc17e61f6b0a8d8746c3d960cbd05dc85c0c1206094d042e5769619da1dd6b6d2dc864b04a79a50acb8235c3dae61c4bcd2dd9e4d54a56a537529ea94a5b208630fd18770c14467ca4b752c318c3abe09ff2dc255a962eee1e0f058792a12f54b17dd296c9b612d54b1fff0eb28765c189e0c9f225287e7af94b6d052c52992643aca1d9706278327c894b0a5f0aaf976e2b14b0801062a85f7410a60cbd0e8d82c6c2e36089b0f79857cc17e60c0b0565876ac11d60c5b0bb58202c177217b93d6c82a342fb20b590ebc87604107262690fd98235412326225271296e143a3e166f0eff82a4c2f120c5d04ca990929c4b1fdd062982d8c2e3e096f0bff8a03c2f12099504b38a0d4194962258be48314c15ca1fef0faf82a4c2f120c5d3212c26943bba3e490bc356096100217c90bee8314c3ffe1e1d048e8747412ae17f705cf821fc2afe52d9043187e8cc9321ec30ee188c54197a3c530e8d82c6c3de615f30565859ac19960bb93d6c854e42d42090d0b5a85b7444d2158cb0e2c200417920c550bee8214c3ffe5b850640858443e520a17048b87e5c16ae16d70580830a43c526c4534a28218c3f4664990ee188c54197a1d1b058d85c6c3e361ef30af982fcc3fe6088b05a582b2c3b56166b066582aac14d60adb0e9589dfc177217b90b69854e43ab21d790a9182ecc3f661e45046a85494113208490bba87432d28b17dd0b2d8256c3ab61ef305f98302c3a361ecb0f45832f4177217b913bf8280c2c721d59040b85a5c192e1d992122cc46c3bae6709146f5b1162fba40450b2d8256c3de60bf30e8d87b2c197a0bb90bdc858e43ab2395aa022c5f74c9320cbd0e8d87bcc159617b90eac8325c12ca1dd6adc2c5f743ffe767925429d61419fe1f9f296c97214db0b64993742832f2eb0b798504eb87f3c3c7e5db8bcc2c5f74a5b25c85041a9ba14197a64990ecb8313c193e72d8b742c746c11361ef3060582b2c101617b93d6c87564df314a858fff8585c3f6e0af70607856648f315c858400831542fba0853296c8218c3f461ec30ee18288cda0a6405048c87664923267190e8d82c6c2e36089b0f79857cc17e60c0b0565876ac11d60c5b0bb58202c177217b9054699462da0b08010bee87ffc3f3e6499118a8f14c197a0c6f0e8d82c6c3de615f3044582b2c19960bb90bdc9eb642fb20b79048f854e4132a1f21065885adc18620c450b7f87a141526178904438269414760846b202c2004180217c90bee967e42e221f110448832443b2e6499118a8f14c197a08970e8d82c6c3de615f30565859ac19960bb93d6c85f643d2e153904ca85a84130a090d0b8385ad48bf317db0f6382e32b3f308010be485f7410a670f92edc8313cc93223151e29832f4131e1d1b058d85c6c3de615f305f98222c15960ccb056d82ee42f727ad90b6982de42f1e15390ed9826543e420cb1188d945e4186d70f9840085f242fba0853064f99264462a3c53065e82ebc3a360b1b0b8d87bcc2be60bf3044582b2c19960adb05dc85ee4f5b216d305bc8307c2a721db304ca87c841962311b0b9b945e618620c452694831742f121da9334487862ecf30c010be4831542fba08530f3885dc43ee208f10fbb85c3ca5b208630fd1992643b8623151e29832f43cee1d1b0b8d87bcc17e60acb0ed582b6c177217b93d6c85b4c2fb21d590ebc82ddc3f66157706328265411aa0ca5048c85e1c2fb61fbb04e4576e62fba08530acc91e64e5b20a630f3187d4c127a1553276c877bca6720bb90bdc82d649d72096505ff53ae6d57278b90adb99ae648b635df3d5cc30042bc26ed8b55cc20041802165b0f7985bccf5b2) (ReplayFast.packedGroup 6 0x40ed85e48a48411a2476d11be8fbf4aedb39951f10832a28edb080105e485c6c11360bf306058292c10160ca91f1087602badb1e911c195b5b63a36171b044d87bcc17e60c0b0ec58292c10164a0ca4b6c7ac42d6209910f488daca82db17c90abd8229c17ba1ddd04ce876a4401e08190fc9857241426087b041d8599aa4db45cd3fd6589b6100273ad0bee5f1b6185e153f11be5b1b617da1ebea636df22411a9746d8f338759ce359646d8be4855ec114e423105ee5a1b6158e6430a436c3274176a0bdd06468dd34114d7fadbc18941348d5a0a3b0563922b2af5b17c90629829742cba0a330ed48278c6d7573ad8e9a82cd42e6a0d010440854f4b6596dad85ed830ec1276217f0bed828ec2a76096706738569cb35171ad850987e4aa35b0c53047985dcc14657ead8fc69dab43d8e3c551b005dab617ba22690fc659ab613ca08d4a356c30ec432a0a3b0abd8339cfc122698a956d92b42f9a5cad0fee5f2b614ca4e00ae56c7dd418ba170d043685ed4e69164ad85da87dd42e1978ad8f3294522b15b0bb518ad5a2b63ab208f8a456c30043fba0c8d044685ed43f6a49f10abe5bcb62f927131061d8865414761e5d04ae9b632b65b7d2d1f9a8212c3de6166b22e68d8cc11bd7d2d862a9173411be582d0baa9413414760c27059387e24188636330fd2859ac3cd6096b0ab5875ac7e3e153f0fb787bcc2be60bf30ff98302c8fb20b0b04258542c2b1617eb05458256c143615cb056f87ac42d6208632ca695d32b05b6dcd06218d8cc2cd61e6b04b5875ac7e3e1ef30af982fcc18160b0b04258232c2a161f4b0b9582a2c1756095b0ae587ac42d6265cd04315b736739a08db0f79859ac6c6565cdb9a69e9328b9b7131061d828eca09969cd862a8237c121a166b0f35825ac2ad61d6b1f8f87bcc2be60bf30ff98302c1616084b04658236c2a16158b0fa585cac2fd60a8b05d58256c143615cb1ce687ac42d6208632826828ec184e0b272ca69cd34f49a1fa50fb791f6415be574dada685e443fe21dc31db256d3617920a690fd4858b2e69b0bc9062a8214c454a16d12dc6832a43fca1e330ee187ea4c91a784d05dc5653610a6514d2dc6878cc8499514d862a9e934174a1fa5040f87dbc8fb217cd062e82a4c2f120a6cbd26c2f24177217b9050282de42ba21fc90bc850936179208530fff85b44b71a0ca90e9987ea42a5a1d6cbc26c23542f7215390b12833143db1504d8abd8229c19ce4765134c57e363ece16e70bed854ec2e4e0b7b1caa51e3644ce7f90bdc6c7f6416495b8d84298310c6c66166b1f8f87bcc2a46289abec6de74418015d8d9e368314adb1b157b21d4536362e260a32bac6d9f246a71558d8acc9963671266d70a2c6c5c9c114e17db051d879ec18f66e0ca8c6c55ecac19618da34685ee2831b475105dc90a342f716e8d85828581462c217590fdc59a363eb255d0a346c20042fba1eb139c893244ef120ac1041e87b62851b08010b248792419421ec10ec05d23610026d890bee5923618aa0ba50fd2854e4de19688d8f7485742911b7ab93846c2f6c187617db051d85c9c2af64ba8b786c7b643b714f0d8fdd82decdc19570d8f0995642ce1b08010bee85bcc3a36540cb586c5aec137617db051d879ec18f64c74be86c5f6c14761e3b05ed831ec2b7624e70ee451436180217c90b38829c43ba20ba10ed4879a42d91410d8bed828ec17b6760cb706c27b498e94e0d9e2a85aeaec1b0c7b3c2855836114e4ba8b306c317418d9460d8be48314c19ca0ae5049a528362c921e49040082f243de215f1175257036153a09e30f56530362e260a5d043655036197a0b750ec051036ffea1f4cbc06c5f2418a60ce5057287d7c126a600d862e833b465357ff59f2485f1abfeb08a10ec05bfd697ea3f3504258292c3de60bf30b358596c2e365940a5fad85d42d6173f58400831542fba0ba5337a913d43de60acb0b2d87e8c454a1e23065e82c6c113615f306058332c101622730586874343aea1d810a9c827043b7166f5bd7a889cc99e97af5a8608270c733d6af58b35825ac7e3e1ef305f98746c11b6095b1eb75b3d63ec616fca67ac2004161a1d0d0ada8933289eb17dd0fb58746cc4ea0cbca47adfc542fba53153434832f281eb489124a85fdd62aea0cbcafbac200417920c550fff83204150216810b08854443a220b110f948285c122e15970fcb8255c16ae08d70f6b8580416020c290f1485e14d4e969758f28969d292eb0a5d0bca85c4c12e56175844582a2c3d162cbd0f7982fcc18161d1b04b58756c4b3d7a758b5d969d618620c70b53ada1d414c215992a3a9f1d2c4eb1e230aba82532f8eb6c752c3a8d77ad8eb0c353d00531d6d0921dc8ba3ac5594dd6154758bf68775ac8eb23db1b00511d63de608db1ce6561d62aca1dd6b43ac31542fba4f350ad285d5414aa095505d287e942d2e0c970eeb82bcc2b3217ed30da820f4db6a2be9040b9f6d450be0b16bedac570c2eb2209ab6dac5f7411160a8b165e87bcc17e61f7d04e18232c3d961db9115d854e2c36b17dd04299e2d4102e2be904458322c15161e8b165e87bcc2be60bf306058746c11b61f4b0f658756c197a1fa30b118240c2da61db90ee187b62f16b1d313f9a891cc188a1f17153e8945462c2309abf9ac916c2f127ab9168f53cd618aa17dd301a855cc16e639cd0eeb8236c15b61ef305f98222c1596166b05cd8596c2e362be905dc85ee4102e15590ecc9f0d4197a0a03061c8240c2e0616390f8b85e8c2d2e0c450b32908d414ae1d0d04b6988d4162e1d5921228325ac46b167905e1508d63bda40d4be1ac5f742eb20afd046c82c5c48e60c97060a825943ca2765504b6877b4161a0a56b01ad8e5414ae6f5515f48205c3b3275d52a3482c5c48e608ed29b29915410c6095b05f987b2c2f7208d9064b8775c12ca40d4baeadb554a6ca61d50565995543de60b170eeb8746c3bda4b54b0eac30042fba0bb90bdc85f643bae1ded206a82b5412ca1665064b85a5c3ab21fd90b1c82c5c3e2e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x422306578211460ae20b917eb5088ea2fa0852be11c3004168a7fc3055882a44a13a0b410f18833d4199a17c70fe385f6c10761fbb04bd9e2b2ff870bc9062a8214c166215d10fe4857a4e78608d5059985b4cdd3a0814b9e1c315412aa0ba50f5c8747c3ef2268104ca832bc14760845060a890e2f38717c93aa193b0ce26271c385ed830ec2fb60a3b0b93855ec66416ec39e90877729d870c553d61857bca5861fa52b6e5eb0e8e8652c30b5890b0cda06166ea961c315416aa7bbca161c5d442f920c553dde82e9416aa1d1f0f5889a04132a0a91051d942742af608870ae3962742d0a178d042282674195e1da90474975b28e870c550ec1921b4f77a0b550f5885ac4cd3a0a912f7e832bc2cde08453e8e5d50e11161e8b0f798302c10961d1b046d8756c7e6a39cd2b6e88df418aa2e850b379780c195e084505d287e9484861d1f0af782f84182a7d1d11cb9ee2284870c01062a82e943f4a1d1f0af782654182a7d1d049a8754441c20946a421c3004179217c9062a87f74880615350f9a822d4196a097d0fcb8315c3dee0c9f0aef830fc3c7e15990ab294134dcba0a3b063d82b1c3e1a170d05308760cf77a0b550baa82954174a1fa5060f823bcda060baf20418222c3d161ef306058212c3a961d5b0fd18288c62365883066687d342ea209310fce876a41752160906548272411120be8ac41c5f1c3f8e17db041d85c9c11ce3a1aa041c7ac42d620a910ba888764ea065b03063c83054f6070845174d56c0e100e0a070bed878ec3d8e17270ebd82b9c8eca1d8cb681cba14bdfa16b0ba81c2654dc06088b0f4587bcc18161d1b0ead87e8c144616850422854bcbc076e9d343e5b80e10a61eb10b5882a4443b27c030422854bc92da5f1d280e87bcc2cb6517d04315f00e5d361685060a8288c2a5e1fa3108a925b2880715990600831543fba40bd3d3e859643cb20959048b8745c189e1e4f04678573c3f9e084128269b9742aca0a3b0ec38211ca1fa7bbd05aa85d54174a1fa50bc78763cd5fa16b10ba897bf4131e0995044291bf4194a1dd504c48c20abdfb0bc91490823448eda237d13f895db28dfb09950442923f419496afd844587a2c3de60c0b0e8d8236c3ab6237d0fd18c4c41446098f04ca8c46c190a0ca53f3e923f63baa094918d6543f62f92085313d982d842de61df3040587bcc17e60c0b04858222c2cb60a4b056d8226c7e6a39cd11be88024733e2c9f04c78288c6236617d0ba8824c415621da905d485e44a2fb6e9d142a585f6150a16d504c25f9f62f920c5505d287e942f1e1d8f04c48cffc3b517a7db3de858443b2e08570aab8335c13ae1565263e829848a796c7d9eb78b27a98fb0c553dde82e943f4a1e97054b93aa480f9687d84298222c597a1ef30ee18a26a80fb1fdd04d38759c4d7e675106498800c3f2567bdbc1899d44a4d97bbd862a85f74997a1f551f9a8212c18960a4b0f258e8cc3de615f305f98302c1596165b062d877cc2e361edb11be8fbf4497e08630fd187df47ade090328c485c8aad7b17c9062987874123a1d5704078333c3bbe167f0ebf855942dba172724768229a997b1599205e9acf42c2209170acb87e5c11ae1ed72fba917343b067faca05ec30042f9209410aa085dc43ee216a90a8787c3c2aca3db304e45acf6180217c9381e859043c8217110f8882244192209a9056b8575c2aca793ca29ed3aa4d0d9793db50e9e874f1da1717044b82114dc7a08230f4e8245444716e3d8fee97634147609a70eb389afccea21f93261e855f43ffa08030fe1827e4171a0b070a9d82f1a987b1fdd062982c4c3d0608f505198333411ce083b0fe35c0f6180217c90fee95774116a0cb50b4f828fc127e1565350e9e874f1da152f0f5885ac4175e0a910ba88211443b22e9b3120876a412ba3e2eaaeec7f7418a656dd0f3e85f4cd3bb156514078259c3ace17db051d82f6c114e7131276ec2f74133a200eab6edf374149e1e5f0ab2963b48c1a52dd350e824baa5bb08450ed79e874f1d97cdd8ab294d72b9bb08010bee9a874f43a78ed0f5885ac4e23a16d1066891db446fa675d0f118f5bc197a3c5304ad8760417e61ecb136a59d7610021fa3164f8256c3b020bf3056088a52a6bb0c010fee9697414b216590f2c8773cd43a7a1d3c7685a3c3d6216b104c782a442ea20845372e8221419aa1795348e5b9762e0e1f070bed820ec2e4e097b047399d92b4bb1fdd06299963411860cc3056185b0c3b7a605d389882f843fb6083b350e9e874f1da17fb0f83832bc2d62639d0b375817618025d9d05c087ed4ef3a6a1d06575de763aa20b8d0f639e874f1da17db0b58859bc17f6170731cec5d44108a41e10b4257676f43a1eb10b5882a442ea26a1d06579e3b42cde0845182b9f4745fae17db0b838cd5c19aa1684b74ec5f743f4608630b118cdf2cd3b1eb10b5882a442ea2429d0fda94274191a374d20b650a761802589d2eb6823a45de60b41067a82234199a28b50663562761802152105a09fa045de5509d97fe87ed410f632d905c657c7615b61edb05f98302c3be61e4b3a7651c7617920c55042987e8c10c615790bbc82de4453608d4be8ec30542bf216070f0385f6c10760bdb0f3d821ece26278acb48eda7b45d35491d8ab299632e23b08db066d82b6c3de615f305f985d2c15960ccb0ef985c6c46fa618cbd0ec222c88ea6f54b50ed1074739a08db056d87b6c3de60bf306058222c3be61e4b2a0ec7ac4e9da16b0a20edbd543d6216b1280e88df4a8d27f18a80ec5c6c11360bf306058292c101674eca7f6c5f2410a672ed1ce685b4cdeaa1db30f5885ac481da311b054897bb42ea2098f0b4782114d3da1da904ae82e543bba287b04425a7b6133a552905ee8b0e42df161edb9c882ee42c723c52af76c315413ca496d04c8875643de63a330ed5931b2b5db080105dc87c84cf8172ed846d82b6c3de60bf30565877cc2e36237d26485d3b610020bc904c887a44656578eda07685ac2b1db09470ea3923b62fb60a3b05ed9c4c4d0d9) (ReplayFast.packedGroup 6 0xc7305515822e186208850638833542ca22e9aa785c5f2417ba311b376159c2e2f920bdd190a85c9c194e17db0f1d879ec2b76430b8538859c43ba22aa4b685c314c15e61f730679828bc2ffe23db05195642efc166c0b062a8555416323f2535948fbf2fc174d73062a82c647e4a084b052587bcc17e60beb0b0d857aca4154a0b860091ccc3fb9520b842987ffc3be209b505e689df2d81708012b7991fcc3b160b8b0fc587bcc2be61ff30b798746c3e9609cb0ab5876042f720bb9254885a843db21eb50a8651fce10020bc9062a879242c920bf104f88ff0c81e659d10ec089b443de617f304f48262c2e960acb0f55876ac17d61ff3046a85ee43bd608150f6c82f343ec61eb511ca55bce10020bc9062a99dcc3c92164904f88ff0c81e659d10ec089b443de6080b04f482b2c3b56165b0605823542f72089b0ebc85f942eb2491905d1503ce10020bc906508322417720ca91f9e82b2acee708010bee8762c3f161ef30ff985bcc3a3609cb0ec085ee4177217592868535ce10020bc9062a85f7410a60a010ef8826d43c923f150ec582e2c2f161f8b0f79857cc17e61ff305858212c3b960a2b0635827ac3a3608db0b058542c105609ab0bf58786c2eb60bab04ad855ac2a1a63b30fdc9cecc197a67b3065482e44192a15c1046a833f42db208150b99874b2cf670bc90fe4827444576171d0fb1874b2e76717dd0f018fd52c7670bc90bee8214c3ffe177505e69c6cc3c06092d0b168274417461e330fe482272e3670bc90bee8214c2eea0bcd041e8780c2e06092d0b1682e8c3c66255b0571829a415b22880b959c26743d3a1da9051982e54648a27a4b659c7b343aea1d0cba59c200419f20ac1047c512ce3ca20c150b7c562ce2ce20a712459c5f444fb570b38bed85c9cbe6560b38e8682934fe6715751caf57cce19da2b20b799c5f2418a60ced10ad55cce16823181045d51cce14b216590f2c8263c2d1e1e512199924cc3cf543338be49a5d42d761ebb0bed820ec2e0e1e070b7c833543c2a216b0442524ce2fb67a74b899c7eec3b9151338b4e8bc82c26717153dc6504ce84660c54bf19d10cc8f195e338bee85bcc10161ef3060582b2c113617b905dc8236462dd4a3385bd8c46c2a7616e71b00508ce13ca1d590b62570ce18aa17150fec8d4ac60155433947e892fac8673f2520c6510ce186a36011f7a857247c8e1f66b819c5f2418a6157b04538d4843c3a091d0b6e53f4e18020c8d044687ed45bbd47d386298572457aa1fbb063d829742fb60a3b0519879ecf2115dd3860090ac43fb94dd38bed85c9c564155d38be6880fc18021fdd120582a0c19061fb51f35859b2c3a76cd32ca95074e17720a3933e057b4e5afa52d2b769c7c342f6a76d38abe8320ccaa566d38ae48772462362c7ead69cdb0c7e6a69c13bc45cb4e7e6a441ca969ca9f4c9a562d38600857245c0a0b8916aa5b34e5d0a27f13cb1903b4599564d390e68e734e8d178d3860085f243f760c7b0bed828ec3cf609bb0b38829c42ca20c5114805dd4e1476157b04538cc828ea70a710bd082d02b6a7099d0f3485e3296a70a3b063d94d4e2b921dc9060082e2458fe0b410f3d87ed4104245f8b2a9c3174d7c145538e8d8236c7add59538be49624c4f66166105b0857fc2de609f30ef98202c3de615f305f98302c1216088b0565876ac1736165b0b858292c15b6089b1f9a8e73446fa1fa304318288c7ade42230bbf828bc3bfe1f5f0bff855bc3d5e7e1323b19ed8c8d5a0845051d831ec3ff60ac704d396a4c186a0ad5053287994dcba311b2c4187c7c17de4193055885e4417521da904ae824c42d9a1e85047a833d41971419385e485f742ea215d10f42857a42fb23e81192d87df417855a9386008d77c2b9209d50bea8d8043ece08e70bed820ec2c0e1f07143582d043f6a1d5131715624e145e1f5f0bff9824ae1270ac10f9087602c1271dff35895024e10960a4b0f2587bcc17e60c0b05658596c3be6171b0f6d9444ad627661304258292c3c961ef305f98302c1596165b0ef985c6c3db67e132c89857fc46f959138bee8214ca226711385a18f24aa22739cd0fd19384c10c57e138bbf9604c14764762a709c5f7474662b33125f5984e7e6a15ff0bbf855bc8ec646ad3db1828ec3b061f3b063d87fec158e09a72c099a874f43a711d1ce69204ab02715a511ff9964290270c010f5885ac41522175136f187abc108a5de30ad2830d415aa0a65372e87c7cf5c60b410ba08f414ab020cb9051187a12bbc759e30ae45b78e92da5f1d280e9d3b43de6399f0b2d9088ab3c708451aef827542faa36010fb38239c15ce17db041d878ec2c0e1f0705038af14c5c57ae38a90833d4ceba1f0d05118a1ac704962e38fee8902c5d16157d3671c77f417f14ce38aff874fc2efe0bd70647828bc3bfe1f5f0bff91ab4e2627b633cb18760c4fe23f35368153d8e1476776384538339c6c023a1aa3b1c339c8ac57b63bfd691ab46c021f67067385f6c14760cc704d3922b2bac71f0d066382b1c2fb60a3b0fb39158e6c02504cbcb1c9ecc101623b310045258e2cb61d5b0f798302c10961e8b1f9a925b2dcc717c9062982bccad7a46a30eb28339415ca159705cb823dc149e0a9f0b4f85e7c2cbe1e5f0eaf82d7c2b3215652c76824d4d74627b30b79877cc10161ef305f98302c2cb60adb044d8e73446fa31310431876bc844659a2b5d1c3154f77a0b550baa9a68c11161e8b0f798302c3a361d5b11be8ba14bc061daf2cd1c2114125d69a38f5885ac4bdfa1daf0422824bc92da501d2f8e87bcc46fa165b3351d088c10c546a38fee98a8c2cfa1e7d0aeb87c3c2b3269dcb151c7f7418a64843063e829f42a8608c3066182b0c2d8608d7056b8543c14be083f063f827fc2d7a09d30acc85594f3860a612d918222c3de616f313d956c8e2f9227b30b3082d842de609f30ef98202c3de615f305f98302c3f961eab0ed58596c2e160a4b05e582b6c11363f351ce688df4732a399f164f859bc10f23d6f3f408bbccf846)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c90fee8314c3e6a08b5065a85a7c147e093f04de828cc3ece08e70b7385f6c1076153b0f6387e9c3f8e0b7b2b5d8267411ba1da9041882332ad7716a30ec69c22c2b197abb8be48314c3ebe17ff0517877fce3160a3306288cae2b97768bb046785e7c2bbe0c7f04bf82bb48d5a4b5b2f955a2eec6b60a610576968ec2eee0a4f0b4f8797c16be663b0eb0889cc2de609f30ef98202c3de615f305f98302c15960c9b0b2d85c2c2c560adb044d8e7343ebe15652f5583114148a1daf049788024141a563b0ebe95f44a996176319cc8767aac7742cb0bee598ee3d9a6af53d1ddc8ec2fb95a3b860087f74fcb6623ab91dc89cccdea543ab11dc7f7418a675db053e8230c15861e0f2c1d550ee10162c9f221dc302c3c46267cac1dc5f743ac222730b79827cc3be6080b2d5587bcc2be60bf30605876fc15960c9b0b2d85c2c2c560adb044d8e734dc966f2b0622829142cde72cb06575d76e180217dd0fee85a8ca6b6675b0b2c87964105e15bd0fde91d8cdcba0a3b05d38759c44e609430b79827cc10161ef30af98302c1936159b044d828bc9e164a330ab28329c3f2617930f1d85d8c2c2615bb3f959306c148a098f0b4788024101a0a0d2be8832f462c20c390f8159d6ed6b66f2b0fea95facc0016b5bb79592d6e3baa1fd539f554d6e3f6e45aab1add356c3f6e1777057b96b2c8b554d5ba6f59a56aeab717dd05918802472be4cf511658e732d2b7084d0576830043fba541b3b2d9f96e116a0cb5051f824fcb755765b860087f742d46741b052c859643cb21dcf041785e042b7a1fbd05179b9748ec64f0b0ab2828ec2e4e1f27065382a9c118e0ba70eb385f6c10761e3b0a9d8250c3ece1e070add85d1c3f2617930b099306c131e4a1b1ce690a6c148a168f233582b2c3d9615cb0f7982fcc181616f30585828ac1956151b0e8d8776c12b61d6b29358200418aa0c533eb587604107217130549828cc2f1e16330b8a8cf6c2e420b24a14dc200417920853062987ffc9c360acb0b6587b2c2b961ef30af982fcc181616f305858772c1456151b0e8d8776c1056095b0eb59786c126a0b150b39828cc2c660cb304598278c2bc616d3287282d3c3cea1d8f0e9185a3cfad676ad0eac821cc3b020a91042e877a410722880af0dc314c15664d8ca70dc2ee42f7238e1061c93d2cbd82168f22598763a943708db056d87bcc17e60acb0b3585c6ce9163844a60dc3114c115741bb20d97caaa83771c30be45906e3baa1fd52bf598004e7d61dff380dd7cccc8da1727051d85f6c18760c7b0f3d9dfaef572327eabf5c259c3ace17db051d82f6c114e7ab9276e5cfae2f9246ad25198b814f572165120a4876a29bd70a4f0b4f87d7c2fda15652f5583114148a1daf049788734739a48f50f66905ac3b3e466b040083004159616cb0f658572c3de615f305f98302c2de60b0b05158546c3a361ddb0b958256c3ad67d6b0ec08548410725f330b938229c194e17db051d878ec17b60c7b0add9eae416821dc906288242415e208710bb7904cc2ea20ce319ed5f5ae10020c550bee82804136a56cb0a86832f462c273b3068182e8c3b862c5517cf8e82282d731410b938229c2fb60a3b05ed831ecf5727850a335c2ee42f7238e1061c93d2a94d71d0d267a9fdd2a4d744a905a7589ae18021fdd0fe097f843ce96c6b8fee8214c18a61e9d3f04828cc3b6625250b69855f43b861d7d1939581ae45622b05194c5feae2fba08530ae182be45dca0cfd1bca59eae3c2a16f8a3d5c59c441aa670aadd5dee2c2f924a332c41876a41062095d04665f6ae2e120a750f565b6ae2e4e0ca70bed878ec2b76714aa2d5c2004179209710ab8875c416e21e0f0587906ae3c0208292ef857aae8c1a56ab04a39daae63027ab8ab55d1834128e1d473e8682d1ab5570c9d05ee85c9c3e4e08a7065385f6c10760a3b0f1d82f6c3cf609c7063d856ecf572158d0bc69b83414ea16510fea9f92c14e17f2b99f285f22be577ab93795c5f24473e58b31e4f826742d76095d105c56cae180217c90fee8314ce79658b3179d88f6c2d761ebb0add85f6c10761e3b05ed85cec3cf608070b2385f1c2d4e0be70e9d87dec3c0e0a4704e38279c168e634b2c1585774d1961e5d04ae855f414661da90a8a85944a3961d490564828245876093505a08e5ac10a9582b8be487f7418a61f5d0f4e8267496960a330ed4829e43f2a27a5129289d2c3e921d490abe83144d5960934b9e5c5f24f5720cc90ba482f6c187617db051d85aec2ef617270abd8339c8396083104d8876a4a397099d252587da2839717c90629831c42ca21da91fc38cdd2ad9717592a6585ee448d60a9aad65c5fb4111d6acb96228e6d43a2972cb923082834a99642cb865e8c58418720ba31cd2879e464b554cb84298570cafa20ba30fb188c92d19717c90629857743cba095d0519876a42ca24a4b2d2553d2e100217dd05ac85d645481474b86228a86c3d1d5b4b8f8982692d69716153ee052d2e2f920c530fae9cacac6970c010be4820c42fa248b30ed482d04133a4a4b0fb485884754a15dcb4a5c7b64107a1538b8a5c29c42ce20c510b289f92e1802337b0be45b92e3d9a6c7ca725c26541549764b862987a743d66158ca325c7974194616ccad25cc4942f861f8ca525c5f24133a09691eda5892e2c6a36012706831c2b8970c5d2f9987dd48819744b862e8b8bcbe65644bb425831528897084b0bc587b2cc865684b8faa8e73411b60adb0f7982fcc3b160acb0ef9906329f171f7504665de2ecea248acabc5c7fa43b51678bbec699d44f6c57b8b8b2888762b7171e430b865ae2e7a063efd1d0a5ce2e3a36171b0f7982fcc3b160a4b1d0a5b62e158e58aca6c5c5f8c1049758b8566823343bea0aa2a2c5c7f7418a616a304419422c587d718b860085f2418a60a2f0bff9b42c14661f6704738339c2dce17db041d828ec2a7616bb0f7d830ec16f60b410be88268418e2165116ba5d22e100217dd136a85ee417720cbd04e085c0c2a19708b8f288308aa117) (ReplayFast.packedGroup 6 0x5a4aa5abc20042f9208530fff879442ca21f2f3d5c830ec1476157b0ed4823a42b2a5181048f858cc3fb216d305dc8748c15961ecb0f7982fcc1616099b19ed8256c13a20ba30500822842b86570d18615895e3fba16a3055e87b8c2f860aa327948a8f2a8af15a521cb833543daa17c9062a8314c3ffe7ab905ed830ec3f4a0ba50bed828ec3dde091f0bbd855ec19ce15950eca876a4146616510b049a502872f0c550fff9fa5c3b6209b10fd285bfc3dde7ab905ed830ec2fb60a3b04a38339c7e3251ad1f5a5fa5e2f920c55062987ffc3f4a0ba50b7f87bbc123e09993d5c82f6c3fb60c3b0bed820ec147616bb04a387bec2af60ce70638946b42ca209350ed48585413120a330bae87862812f0c3104cc9bc5abe2f1d5d04b95bc5e2f927ab90af082f6c3fb60c3b0bed820ec147616bb0f7d85fec3e0e157b0603831c43ca21651063c876a4c1920b9504518221419720989360b5c45e2d7615bb0bed878ec3ece0b47370bd46b412694e178be48314ca35a09350f0a824543b520a330bae8328c3c3209730f428a1ac114a3cb6b60bc2d743c314c178be48314c17b60c3b0bed828ec2d76160704a3855ec19ce1fb10fe8876a43c2a09350bca85c14146608230afc51f9e3b325ee6bdf3de8ecfd0e1d0d0b269fccae7cf30bb062954f9e2f921f670b7385f6c2a76172705bd87774a2660bdcb2f3c5f242fda4891168f8fbd470827d51051d87fa418765dd10ed457b9e180217c92c4385694eece09410aa085dc43ee208f10b5487aa42a1e1f0f062a8314c174a0c8f05bb82bcc2fda09c90fdd831ec2cf617db051d854ec2f0e1f67134c85d9ce7821e9d12368f5faeecf5e6705cb8293c2d3e53670faf82bccf57270b305ed54d9e3ebe0af3062a87e94174a176f0ff785fb44d026567851d8229cbe6579678f669abd498cd69679139833843ac21eb90b5c891843d9a7026af33c5f2418aa1fdd06299619c18fa0a7d0fe982b5ca8ce1dff057987e94174a15ef0e8f85fb4eea62680a633dd56c2aea1d0caa33c77fc15e617ed2a0d9eae2b0cf1fdd06299de9c2cfa1e7d05e98575c2ffe0af30bf695fac501d77a7b2d382bcc3ee60cf30e9f830042f920c530bbf828cc19ce0a3b061d9d69c2e221f1131255d69ede0e0a2f3d5c5969e2f920c533d5387874123a1d5706678777c2bba17270bed82f6c18aa7ab90fd282e942efe17ed135a5ea9e18aa1fa505d2830042f9267270b20879042e221f11064887a5c152e0bd70bf69281c18a60a45060a831c42d761ebb0add85f6c10761e3b0fb38271c168e43fb19da59c9ed04e1fdd369390c9c2b7a1fbd0ec7828bc609a178ea193c2bb4dc125d278eea9cfaada4f15e10bf087f7418a616a32d13856f43f7a1d8f051785e3c2fda4763051d82e9c3ace09430fc985e4c2bc61f1305199561c3ecd5a27860082d0417b60c3b235685f6c14761749066485dec2e4e0ce739e585b54176217b128e58cdd2d04f1d3f0bf691a1ae04f085311398e6542de609f30ef98202c141a1ef30af982fcc1816098b05f58586c1936165b05ad85c2c2c560bcb056d8226cf38e1d2318b087a8cd9ea16d2bce3c2f243ffe0ba305828781413a21fb90fe49532c3b86089d0ff89b742ed8f0a9b0b4d857cc17e616cb06159161ad58f08010bee9f51cfe8e150d0b35879ac3ad63f1f0f79857cc18163cd50b798236c153615cb0ec09532c16b20cbd061c876e2fe8f08010bee87ad4136a0cbd0ec0830e42de609f30f79857cc1596165b0b15876e4c2120ba2bea3c20043a36089b0f798302c2cd6080b14de85432f28f08012d2387ad42b860ba3182a8596c3cb61ef30af985bcc15361d812be88564419821f6331c35691e100217dd065e8746c3e36089b153e87bcc3fe60c0b0bfa8282c17d6161b0b2d82d6c3bd6080b05d1876043b860ae337c385fc42b2215c0b7c3c7ffc113a26babbc3c248c462a316127a58746c3de60acb0fe5876e43ff22432b1c3c20041746165b0f7985bcc3b0209b52cc35561e2fb6172727855161e3b721ff91a895661e1746165b0f2d87bcc2be609eb05e68ed92fd0f7a3b30599cfd2dd0f0c0104d08568413495687854993f24e1614687860087f74116a0cb52dd552a1e2c220a17048b8565c3f2e0957046b87b5ca6ca44870eea951d4e7d54487ad9591ab4be555887bb8385844142e09170acb87e5c12ae08d70f6b94deade0f16353bdd8d802ee0f0c010be49a41cbbf617710fb885aa43d52150f0f879741c191d43078b3b87944ca0d5d078bf69dd8c14760c7b2a83c55941391650786189141eb80e0c70bc83c27249ec60c7ab483c30042f9216410f2085c443e220c9104d4856a415ae15d731259efec3faa0a4505eb833b4940f7763051d8231c3ace440704389701e2d7615bb0bed878ec3ece0ca71d0d5101edff6083b0f938e86c62821f67313585f6c3d8e1fa7303582e32dff709c70433981ac2f1a0b8d064e989aaf7f70c710b5d856ec2fb61e3b0fb38329c493d43fb8f4e8208c2f195dfb862a85e1493f54dfb8bed820ec2f8e16a704e382b342f1a08a31c7d527ee2f920c5323bd87874123a1d1d06678777c2cfe15d30ee997dec2bba7afb8b9387c9c2fb6083b05ed85f1c18ce09c70433933ecf572607aa67dc7f742d460c450522923ec3b1a178d0bfe8308a91f70c010b51831442b62758b05a05fdee7b1e0b40afbdc58d4eef6607b2bbd5ddeecef6577b857687b72cef776ab0b9351deedcf61d6506278327c14be155f29bdd95ecd2f5637b85c982ce481317d7b8fee829742e26086d0bc982a0c587d657bbd5c82bb48d59797b85dc8a90c7c29697ba0bd858d43baa1fd505769cfaa82f76dab3bdd8d804493d6e7bae5d827542c6a0af30fb9833cca0f57a7b8be487d9c2dce2f550bed854ec2d760b7b21855f1ee3ece16e717aa85f6c2a7616bb0fdd82dec8a19787b8bed828ec2d760c3b3d5c962caa0f76bbb3d5d581ee2e4e0ca70bed878ec17b615bb178d5deee3ece16e70bed854ec2d760b7b3f955aeee1802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf30565859ac3be620ff365987602f43f0a9331bd9c2c2d43f1e5123d55287e3fb23ae2b90fc31542fba08530fff9edbc2a860b430ba187d0c3eae0cd70b078243c2b9e165f061f829fc3dfe0c3d0f1e87dfc3b3217852cf78db0c14de44871b008339c14760c3b3d5c8c1eae7df08010f328299413de151f263b85ee2dbdf165b04ad87bcc17e616f32225517be2fda79efa4469979ab3df0c553977855cc3caa17550aff9ebbc9dde17ed3777d749c890d4eef8b328547c3fb20bb9152187812f5df0a610ab285fb4ba4e65e6b977c87542cb61e5b04ad87bcc2be60bf30b79820ac3d9622733fb7822bc148a15ff057985fb42aca40eeb077c83fc708940efa4468c65afedf0c553bb78e11414aa30c2bbb7c315416b274b304aa85ee2f6df1fff23f3823fc15fe0b570bab8303c141e16cf0fcf8217c2fbe1fbf043f8be14e4ee0a350b1a85b543baa1fd506228291418de1f2f32e79273c14c27ab90af09e59c17b61fdb061d824ec2fb6083b051d854ec12ce1ee70bfd87e1c2fce0ce70ad385bfc17920c550bee8214c8c5e41af10e687bb4a5b259af05dc82b2c3d961ef305f982c2c3a36099b0eed82eac62c20cbd05d18280c3b86217f0b698d26c2c260a951c72821ccbb1216e9046a566be2fba0c39041c832f49e9628950e8d506be18aa17dd04298314c3ffe0a5505d287e94123e1eef3997942bc18720839065e8746c2e361ef305f98596c15b60ba30f618770c2da61db30519882f43b3a4f4f0adf542be825e1db905ac94cbc2cb61ef304cd8c30cce1a0a030f81822e42c2609a50ba4885fae65f694f062954cbe100217dd05d187e8c829e162b0f15857cc17e609f3058d8766c3b020cbd05ba8280c3e0616132dab504be2fba0acb0f798746c197a0a030f7682a4c42fd462f862a87f743ffe1d7d0ae185d642afa7fcf04aa82e943f4a091f0f778324cc05e1db9056587bcc11b6784f0adf857b42fc661c0b017c5f642f1209a4bfe7c214c439a17b9363487bb42d960bf330e0857cc3a160c2b048d8256c2bb61763054d82e8c2dfa1d230ada87ad44a3e16d2b2e7c31542eaa39cd056d8817c943549cf862a87ffcc3ee4d8f052a82554f76e0ba50fd285bfc123e1eef36c7856fcd2ce70cf046d8336c15b61ef30af982fcc15961fcb0b2d858ac2e36738f0ae185d646a260ba30ffc876e2e19f784f3b279cd3cee9e0c39041c9de1c9e9f213135635dd3e2fba1db9056587bcc3a360cbd050187bb49c9d734f855c87bb418a62681051d8339c3fce7e4f058d8a9f42be6162b20a782e8cd29f0a23118a858cc14661f132f8b5053e3d466108bf27c5f74197a0a032727c5e24e111764f8bee8596c12b61ef305f98746c13361ecb18b0832f414060c390edc82d64ce1a1f030b0987bb42f123d7f0ae45e13e2fba083d0ae185d643d6a309535c78796c12b63cd50af982fcc10561ecb1a89876e43ff208393ca35ae3ea99676c705d15ce3e2fba3161065e82e8c187261090edc5b63e2bda608ea6c7c214ce91e22730eb085bcc13e61df30405891843de615f305f98302c3d9a0a0d056587f2c1936165b0b85858ac15b6089b2b1d8570c2eb257d105d18c96c3a461ff90b69854cc11f1748f90e69e59c3ffe16ff0f769b83c3dde5b0f048f9023cc11f0a9310ef5023e2f120a930ae48f5fc3f7609f50bed8209c2a4e17cd0b3656c3e18aa1fff0b8a8e38c3fb20bb9161182b2c3d9615cb0f7982fcc18160b0b0515824ac2a361d1b0eed8256c3ad61e453eb58249463be15beb707c200417920c550fff827943ab217b9056585b2c3d961ef30af982fcc1616092b0e8d8266c2a16082b0b9582eac12b675f7048f85c543fb208d523fb8770c46020ba30bd48c5843b2215b5047183304828147f7840082f242fba08531a4d8cf6c2da60ae904e88301411420ba32b868cdf2ebef0a2515ad93b643e8a17630578877242cf6153b0bb38880ac3ef0c550fff821943dc25c3739708f40c94360af12adb9642c2b7e64f70f77827942be21d590f788e114746628a105f98fc94192a3faab27bc2f2418aa1fff05a285f8c8cee091f054982e4c12ce15670bed820ec2f0e15870612855642f723a33056585b2c3d9615cb1f9287bcc2be60bf30605859242de6082b04358276c17561d6b0444826942fb25e7705f285f9451421ee919ed579de17923d5b06548d29410d21fa93fd5519de18aa24630b8a87f642de22712b93bc7ffcf36e74770b7f509de114616830f42571de3e822100b63bc782492814c77b34682ee2e8ef57b70ab282664b0ee7a7b28d6561deb16616bb04dd9c45c2fb60a3b0f3d831ec3dda17c90ae492244af1557b78aea82f542faa6bb6bddbc7b34d5ea7be6b5dbc5f24b16616bb04dd85f6c14761e7b063d87bb49b6f48911cd585722ab6f1fff2c8587db42b7d79b78fff82984812e0c6f3cb39515cb46e1fff04cc9eae417b61fdb061d824ec2fb6083b051d854ec128e1ec704b387bec2fce157b06738569c8c6e54b70ab285bfaa96f17c90fee8314c3ffe09350b7f9f8dc3dda66a9044985c4c3f26157d0519857f4456209b30a8a87e343b5209b105ae92cde2b121e18b99bc79443c2a3f18b19bc5f243fba0c5310bf85e4c17260abd0559828cc44f2175d0ed4859443c2a176906388ac14169a178cbf1bc314c3dda217f0bc982e4c15666c110519518de3ffe51ad0b7f568de162a0cd5056a87b5413aa4a1b1ce692d5cd86d5c37b9c59ae2ad86f17c90fff9eae417b61fdb061d858ec127617db041d828ec3c76153b0b5d85dec3d8e09670f7387e1c3c8e0ce71f8c87a1c2b4e0c71055482ea42ea216ff0fee8314c9eae157d05019475c146608550bce87da41992160904a485514e78151d7840082f2418aa17dd042987ffc3b661d950b698247c3fb20bb9056585b2c3d961ef30af982fcc10961dcb05158746c50e6150b041582a6c17560ca93746832f43b8617e511808f56c3b2216c11ae18238c2df94f578fee8314c157a6b570519859ccb6af1eed10bf5ad5e2f3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f305f982ffc1596166b0b2d8316c3f46b081308f983bc2e45ca41d4209a1a417fe9441056585b2c3d9615cb0f79857cc17e60c0b04258216c2f360a8b04ad875acc7b2496d05e185e8b288308010bdc82ee5b0820a8b05f9825ac9f51d841840087ac4e12616b0d420c2afcdcc60bfec420c2004179216f304f9877cc3de615f305f98222c2e960acb066582aac149617b905dc8fcd417fef0810f5885ac415821f210f6c8834cbada15390f74857a42a49eb81840082d149db289810b79827cc3be61ef30af982fcc1216088b056582cac2cb60c5b052585ee417723f350fac82ffde1021eb10b5887c85f302c98106627e60618aa1d550af287e8c9b820a050b917260662060bc8c4c0c2f2418aa0bff7840bea043aaa1f555840b1a04159616cb0f6587bcc2be60bf30b9582a2c118a0cc50f5885ac43eb21fa91b5971a06cf829c8104007ea0795023f35042587bcc1736165b7e4072a07610268695e40980842d961ecb0af982fcc2f36095b7e40c2f0c10c5bc8184008280519019c8185dc96bb42d423c850b586320610021d8112e587e8c10c60bc305cd85e6c3de615f3042d8322c97219881860082d0460821d890ad083293e10315cd5840d9634157dd081b3a894ab321037fad3c1899d4341036b510fc97020694d617dcc040c5bcc10161ef30605859ac2cb6089b2ca073c0610162c9f3d7a910eb6e036b9f12df75c067e6a084b05258792c3de60bf306058596c2e361edb11f77ac063c321da8d580d154c3f45cb018baf9912cb9b9f30184d38759cf6e1d301851da4c062af608a706739bccb860317dd065e99c342e063114ee80c5f742c060b03222887e8b9a032c230492634063a8e08a7134c877742f920c533ac68d4e43ce621eafc80c5b04bfe9b9018be699833b203084b052587bcc17e60acb4480c5c6cff3df10185e4832a42d223e210458827342ba1c10184e5986330203171d0b697f8068efe080105e4831542fba085358008762c1716178b0fc587bcc2be60bf30ff985bcc161608cb0e8d8216c2a161f4b0bcd82a2c175609cb3da485ee4177269ff4a0082804158226d505ac854e4116209030ae882e8c2bd20bc3059982353280308010bee8214ccee61d810f6c878e43e421f7d045882e8c2f2217230fd98b54b600308010bee879242c9243ff0b79827cc3be61ef30af982fcc2e960acb06658292c2f720bb93f7f87b0419423fc32b799a52a87ff080120c682b2c3d961ef305f98212c15167eff267f877c4c8fd69ff840082f2419421d8105609a23411617eff840082f243c9216493c7f87bcc2de664330b6587b2c2be60bf30ac582a2c99fe0ca9060487ba4198208b0a67fc200417921fa90b788be54116178ff840082f241116098b0565990cc2f720bb904f987b04194215f3060485c2c3f923fd2a3bfc200417926d6d293f915fc3c9216490f78857c481e61d81136885bcc3dd209e90f798954a8aff1d8b0fc587bcc3fe616f304e593242a2ff165b0ead87bcc18161e8b24b65b9fe139a1ed1174285ac2acff0c010fee87cd4116a1f0d066f5a9fe191a679f04465c9fe108a168ea93fc75642f7227951d1982b2c2be21ef333b985bcc9419647fa0798760288ff0ca306425e1fe9e1647630b93828ec2fb61d87042387d9c4ff97fbf860087f743a625a9f28af875042cb209590fdb8313c119e15cf0fe785e04108215bd0fde8553cad7e15a5062a83044174a1fa5051785e3c3b1e33ff100797afc2daa1dd5266f9d57abd7f2b4d1f3d8fbd4781a2d1eab5fc31542f0a1f890608902fc70820a3b0bdd82b1c174e16a3365f85594e2bd6cbf9f7a8b47c724e44bf245f87c22897f17c91b1d8816c2fd20a70a45fdd37c145e38bf305fc5854482540bf8400831542daa1dd50fea83114148a098f0b479157ca9be6e3f0f2a8e73411b60cdb056d85b6c439a1ef30af982fcc3fe60acb0595858ac3be6152b0b8d85f2cf6be1fd9192d82d64463e6e8cb71fc200418aa17dd2e6f8756413ca76df223494f7c2f1e4cdf221f87bcc3c160acb0fe58c96c2f720839061c9ef7c13c1443f840085f742de6092b15ad96f7c2e561f2b0af982fcc2d960c2b192d85ee410720c390ec09ef7eb8ee0cbcadefc7d1415e21dc915c1883caa7bf0c550bee85c543fb2325b056587b2c3de60bf305158776c2dd64edf059182e8c657e1e050ae18b154189a0cbd0f09821ca9dbf1fff0ee65db7e3a361f1b044d87bcc3fe60c0b056582cac3a56080b192d85ee43fb27b5eae6fc763ce9be33b2a66fc2624aabd74df98c591d8aa9bf0c550b2d8796c12b61ef30af982fcc2de6092b0e8d85cac3d9638fd3daf85c543fb2325b05ac875647dc57b5f8400831542f1e2b5b2aaf82624eabe1d5904f28c96c3e8a083924285d57e61061d8eaaafc5724706a0ca4a2afc5a8ca31a0a3b056382e9ce2bf1e4339205457e18021fdd322f87cd4116a6e5f866f85f2418221f0d1fa68331c158e16c70fea85f6c14761e3b0f3d87d9c114e2699053d877743b92156916e65917ecd721fd52dcf9e67ce0bd685f8e8d87b2cff3d705f9c20828ec18760ac727cf5fe7ed69217dcafcfc29943cca1d6ea7cfc30048f566e9f338559e7e18021fdd047a93742b73f15650f5f5ae7e11266daca5cfc584c587d739f8b2d8256c3de60bf30e8d87b2c71f96d9faa3494b629b3f0c3b051d9d6346a7217951ef55e67ee11a7d8caccfc33ace33e16eaa4cfd66bcf2f5719f8f7982fcc2de61d1b0f6597a7e8ea238fcb74fc2674131a0c511c8291d4c3e19469f8ab282ffaf53f245b3ec656a7e3ffe0bf5390f8318c13ae170f0fe78757c3c7e157f04ff833fc3b32609f0b1a87f5417fe0ced335c5227e5c0a4763062894082c13f4487061a8d80419ce0a3b061d9eae4f8f5571f8be4824d465d61da90b2e87862d63f1fdd05499c2c41726179305419cf042cda15450bf185f32ea3f15950eca9147aca3f17cd2b435147e2f9253e739f3908a46171491f8ed082d02e23f0c550b8a9287ac23f080104258292c3de6) (ReplayFast.packedGroup 6 0xc83101f632462b9abf11724887edc119eaf10f248e62457122af110aef9c4c4167db891857b9c4c413ed9891ab3fa82456122af1104fb9d1d4b025b091859f928cce8ea7cad32c8682470122a111059f602475e22160f22d56fc46189e0c9f0f4f9c4c54221af118600b044414c21f312b3fa44442b9e178104208553c94660a2f0be4855943b9215c913d982bc42de61df30bf987bcc17e61ff30ed582fac2c360a4b056d877ac739a58ad7a888763c2c1239aafa88c5f24168a1f090554b14442f1234e2e288c2f2418aa1fff05a787c2417520ca90fba87c54179a1f0d1f4085ad446c99111ab9887afd4223a5e127e97044618aab3e10faa82d547e6a084b052587bcc17e60acb0b2d877cc2e3621d56ff0b68455bc2d901264897e7da981da118ab285ee4177228fd6c80932442ab2b211860087f7418a6b811045a832d4188217bd2b3f8307c11de0baf2c41928cc9e1617270bed8319c3ecef56135a5828cc3cba0ca30fa66e046dae20a1f251993c2cf95ac8118b9387c9c154e17db041d854ec2df61f670fbd8219c13ce1747571077f8618021fdd0b2c8256494664f0b0b9385f6c3ece0a2f0ab282ee451fad90126488263c2f1e1d8f04caa1a85754227fd66909154367c39ae1056a857542acaade10517a278494664f0b0f93820ec3ef6c5e0d6f0c30043fba16a30f9a822d4137a17bd2dc58337b4bc358ad2ae97178729820c010be487b242b121da904ce87da42aa23e6ac4f0c23242a92567f7370830042f924a332785876a42e4e1f2704ae85f6c107616fb04e3878642c620b4104108f614b73de6e18600828243c120b410be687afc19ea660ccd70c30042f921fdd0b51ba5843e6a08b5065a825f4187e1f810620826f42f7a0cdf2b3f85c34b1064a33278585c9c3e4e1e430bed820ec18ce1f7b69b0a3d85f1c309497470876a43cd221d8f470c5f2418a616a304ae87d34119a0a230ba8824c418320baf045c82a8c18e609a5060f87f6417722a43195f63d862f9209c953b0876a412ba17e9046669d8610a60ba904ceab4842a5e1dd91466858ccd69608ef39768e735234216d2e9b0c5f2418aa0ba50fd28307c11def56104e4826243b52099d569087764d69628ccfab0c5f242d46160904a4876a412ba15950fa682334126208b92da582a8bd2c30c010feea348414b216590f2c825642b9e4a3327859b9742e4e1f270bed820ec3ece1f7b0f03ae9851cc317c9062a82e943f4a0a2f0bc78763d0d42baa16690876a374c317c90517bd28415e2caa11ce6bd6842f1e87a10ed4823a560c21d8f0e8482d3d50c29c61292485ee338c30bc9062a8214c159616cb0f6587bcc2be60bf304258552c17560ca905f28264411aa1669044aa040350c3168f60e083054f606098ed830c2f2418aa5e3320e9b6404159616cb0f65832a43de615f305f9857943b96082b05d582354162a171504c7821e41262e320c3d0c2f242f920c5504298314c175216090f34825a43b1e5e3320e9b64043d960ca905f987c5417563e81046a85b4c13ca1db30b47b46841465f5a18be48214c18a6baa10ec7a1a843b520ba90f34825a55d420aa50f89828cc2c6616d348d085a3da34308230efc6468617920c5504f2875642f723a330f65832a417e616951fd56ba8618aa0b150b6a99eac2d1e09e50eac823542f723ad505d561a861312159506526ea862f9216091406876a42b2a27fce550c5f2411b60adb3976bf3043de60bf30ec785e3c15961df30b8d85824501a54330ed489ff4172a098efa50c5f24139208896c508e734e5dafcc10ec785e3d9a4221b4ec50c315418a617890bc7bf305be421d8f18d69ad2c3baa0cd50519911fc131e17150fec8f70bbe430bc90be483154bc6641d36c8082b2c2d961ecb0f79857cc17e61dcb041582ead86421da9047485fa43fd20ca90af2823542e2a098f043cb8c86110accc1393f70c8617920c5505d4ab4841952168f0f8a99ab35a430b51446073486142a31acc690f5484117e71311aef7548618aad4c132c69b974b1064a33278585c9c3e4e0aa70bed820ec2a7616fb040387d9c17ce1f7b0f038271c10ce09e70ba38d77d5c420a1f05d2a50835c430c010be4be88417821dc10fe0be3041392606b04c48b484ed59fa21860087f7416821d890ad087a841392e2210aa2af084e78222b10abe788862f9216096a10876a42daa2eb8de10c314c2a8a98810f5287654ea3e6b5105198daec3e11d421d86085f2328431d45050fbf304739ac0210b79978cc3de60cef056585ee4177215590fec828e42c7217af27a5b93043a5dc0218400830042f92adc104e482684142217410ee087f043b020a3905dc82b2c3d961ef305f98746c12b6e3c10b3c981aced5a099d3f04876a42fd21fe91b629b1ac2f5de3c18be4874bd838217af0422a23043b520b950bf49385b5b830801060085f2418a60bc105a0854843d421da10ec0bdb043a5ec1c10bd79192c108a0a330f4e8208c122a6bc1105e8ba6c17b21e6905fc707063fb20bb9056587b2c3de60bf30ee5828ac17561fb92e197db0618aa08530629859e4f5b21e9105ac981ac2d961ecb0af982fcc10560bab118085b4c3b6608950519823543d3a1ee504f2882f419ddfcc1846d82b6c3de60bf30565877cd1201ccc1862a8214c13ca1d594860753066bbe94c1b89887afbc9830c150be2821142c122e9afc60c30042f921dc105e08272413121da94460c26743c2a1f68d860c5824530225f4c860c235448662332d060c31542fba085305318598c3cc60b530ba987d4c3a1e1fcf0f1f828f4127a16530aa9856dc3f0ae3410ad28315417fe0ba50fd282c7c3bde476323ec828ec184e0b27328f78d07ba820a61234f82ffc2dc26eb1055f775068d3e8940cea0c20043d62f9010b587350610021f0b05458292c3f360a5b04ad87ac42d622e613a7682f0c2f46333f0b9187604b522f100c4a0fae043bde88414f20946342b9a0a3b055f830ec18f6311b22e6945233c830c55652087d547e6a084b06258292c3de6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff54040a84c47e6a1eb136f1aefc35fe30c550f8c8315410ca6cd336f7b2c05fc01e7f18530874fc2dc2b5517df8c553cf801bbf18f5788bbc15522deef5f8c300418aa1fdd3fdf87e254182ae5174f8b75c42cb21e590fdb8313c119e15cf061b87e151be26e5d287e637c6dcbad9f11bc2b4dc4c2ea6ff540408263c2ea2a1316578985f3b3e3154f3731828bbd3e30c01062a87f743e6a08b5065a82bdc193e15df061f85cdc3f0a5883188d91d8c9e160a3b0b9387c9c158e17db041d87d9c138eb2f14378b73c419bd86f1e9b8985d4dfea80810ba8a84c4199acaf19f9a8288c7e3ec630d978c2984acfe21e1174f8b27d85e31ec3051185634fc121f4cee78db98c3a7d9cf1e78085f73d9e3ff714138b5c04100217dd373f85ac419a216d123b6b83c43de6165b0fd18f5bc3c460cdb0f6d832f42be60c0b3d7a85c2c3c969b70f078c20042de60b0b0425a6dc3fee30801062a82dcc3eaa39cd28609b9fc11b60cdb0f6d87bcc2be60c0b044585c2c3c9616b1066885b4536e3f1010ec07adc616aa0ba57f5872dc618aa17550faaa88c5a6e30c550faa8e73411b60adb0f7982fcc3be68bb0eeb8c31542fba2f857568829850da2e6710a9b85f5c196eb7310f9b9e0c48d5a4763051d85eec18f6168704238759ddce217551ce69a1a411b61ef30565859ac2f7220ff05868743415fac300f738c315491ea15a505d282edc126e4f0b2519b2043cce30c557f988569416aa175504aab8ac558e20ba576389e0c48d5a4763051d85eec18f6168704238759d70218271844587a2c3de60c0b0eadaac03d8e345cd0f5f6b1c701028bb10f79bd1c617920c55042982e943f4aa7b1060e828742c521e5305bf82bbc8fb209bf483882c343a1a237f0f5a99c3320e317dd0f35825ac2be60bf30ac585fac2f36175b04ad8218d6f62177d05be828b36f630bc305718e87c3fe21e2cd3d8c2f2410a6feb10472828a412a6175f05b7acec48fb2159ec5d8c222c2cd6c630d9d8c5f743a368db1054587a2c17e60c0b04b58756c161a1d0d11bf8218c2efa670cc6d8c5f743d62c6310f35825ac3ad615f305f98302c2a1617eb0f0d85e6c12b615cb043187e8d43620bc3065e82de412061db8d0d8c5f7416fa7db5114f7fac6100217dd36819bfd4c2eac6310b35879ac12d61d6b1f8f87bcc2be60bf306058232c3a361f4b04ad8572c10c6d2b1041e87df43b721f210a9c74ac62fba33331aff78ac610020bc9062a825c42ae21d7105b882ca42e521e010414904243f4a088f32c6827dcc2ea1eb1705887bcc12161fab0b3582fac2c36165b05ad85e44161a08630ee182b8c76bde0b18bee8746c197a0a033c387fcc61792ef31059485ca48b55ef3185e4be8c42c52d731059fadcc6e11a7130eb98c3154d0d27831235691d8c147617bb063d85a1c108e1d6705bf85595da621f5577a8b03443de616f34a2087b2c2b960bf3060582a2c3ad6c630f698dfc55010279152785928cc2e4e1f27055385f6c1076153b0b7d87d9c3ef6086704f385d1d5c42161f3fcf989242b961fa30605875ac723da131840085f7410960c4b052587bcc2be60bf30b358596c14d6171b0e86b02043f461e03045085dd38c630b0d4ea087433f4630c557c18875cc16e61f55791885d7c923aa230f918c214cf43a6cd30b699a874e239a231840082f2414521e9f3434bbd4581a21ef30b79a51054ea21ecb0ae582fcc18160a8b0eb587ac42d820b0cfc18c2f242fba08534b68a7b44cb1af3d10bb287d943d3e7831235691d8cd0d27f15051d832f42f760c7b0b438211c3acedd012785928cc2e4e1f27055385f6c1076153b0b7d87d9c3ef6086704f385d1d5c4217ef0b1cb3403e7a348f52049b8d44d9a63f350bd7874bc108a4d9f468093c2cb1064a333c189b974147617270f9382a9c197617bb063d877ec3ff616870ec38211c3ace17db041d854ed702216fb040387d9c17ce1f7b0f038271c10ce09e70ba38289528419ed18bafb8d44d9a6c6d10f57855bce262084526cf65b462aca45cd0bafb1b4691ea1ebec368c214c11a60cd36aa891734117dead18bee8214c6bbe15a50ab28299571a20b430ba18234c19a6160f061e87adc2a3e17a30b2d8796c12b61d5b0f79857cc17e60c0b0b798212c3e961ecb0f459a70371a30bb7040082f2416fe90d104b8855c43ae20b710594906ab21a3175f50a89874c3d7dc0d184858222c1596166b0f58883fc2f21ef519649a9d442de61ef30565859ac2f721d0d0bacb0c034ea308014a20876043d9615cb05f98302c15161d6b17a572d46193a6849152d82f7366a348913ea8833545d35e351c1a889ecc812672d2c1a8c5bcc3be6080b1ccf87bcc17e60c0b0b2d82b6c11364222daa8d338cb2a5d5518bee8214c168617430b0787adc2f46165b04ad8756c4b961ef305f98302c2ec2084b04b587a2c58be0b0cd0a8cc6142dc240931f9a923d4f43a6a1d388e8e7335ca3518d051d830ec197617bb063d877ec3ff616870ec38211c118e0ac706138249c164e09a705d38799c3ace2f85062aa32442a6e17d70b9b830dd79226e5d2c41928cc9e1617270f9382a9c2fb6083b0a9d82aec2df60807063387d9c17ce1f7b04e38219c13ce17477e488298540a215a505d282edd5c420936d028c30056b221e370f32b4e442f9af291060085f2418a609c904d082d042e821dc10be082edd5c426b4b049b8980414662d63066a828543cba16370ed4824c46d89d391860087424193a09c904d082d04fb561dc10be087f04182676ad0bc48ac14182a2600dac8c30042f920b4505db855954d220c9d34d4a8644178209490f0482d043b521da10f50825742d9a1e1905ca9162b43230c010be487f7418a6550739ec82684d55209e3161f828cc15061e5d1504889e42fd25840d348c30042f9217cd45489541c13420b410ee0b8a459523099d1cd562a461802f29185e082524168292918ed099833c523626b3b56981ac1046214afe48d5cc4176dbc91b8989d1d4176d9c918be69954cbba6) (ReplayFast.packedGroup 6 0x17c90f938229c10760a3b0fbd831edd352f728d834c30042f920bc104a4878243b52165d04ee85c9c3e4e17db041d82f6c2a4e09e705a0876843d420c6d54d48df243e5a2304c3d4c30042f92fda90b2e876a43c12aba9f4d485dec3ef608fb0bed820ec14760bdb043d8249de35209c8fed4c30042f9209dd0b9387c9c114e17db041d828ec17b616fb0fbd831edd3521da90ac482e5449967058ecd4de874111ec9a8f4d4c78255a41a9a98f0abbca39353872968d482edbe3530b890ad69fdeba3530c01062988e148126156f251987abc7e6a541b2c41941349e166e5d3c18821143d6216b1051d85c9c3e4e0aa7054885d443bf617db041d854ec2df608070fb382f9c3ef61e0704e38279c2e8e0c5d12e8a12a529520cd50bca8ba6c14661f6935ab8208c2c120bc13548652a62f9209351b6287855d60184a98be482b542baa08c905a487da45ae9a8a9860085f2416a21d511a65876a3a153ad210ed4642a6180217510f5085ac414222cbd0ee087f043d8676acf794c24546f91af29e394877fc145e488cfb94ce6ac1391b729a50587944e73e09f95394c7b0c10c5c7298517beca30e5383515c947eca63bfef148dd94c236c15b6fcc10f7982fcc135e0acb0ef985c6c71f9d3298fee8314c2d460c27059382e9c3ace179304fe8250c3b7a0a830b36879b42f9a0a5d04f182cb46aa9e529b400a14a44ebdc529959f9e1430a531fd5549498003725322736f24764a614760b2732a97a4a63c864fd2d494c5f243ace17671007828ec2a7608a70b3d8ce5b42531fff057f82d5c181e882959e48e7342dfe08db066d82b6de7921ef30af982fcc15960aab0ef985c6d70521f3f3436828ec2af60ce7411485725c45216b74de49cbb43ddde2298fff83115b8520c6ec114c7eec2fb60bdb7ee4770a61112ac297ee492f8358531fff05ed824ec4b7e17db0a9d8584c12ce15a7434499d454102091edc14c7ffc2b9a22730b5b8e3f4188a0c6ec414c5f2418aa1fff05d287e942dfe091f0f77bcf244d020a3b04dd855ec13f69bc90b5b8e2343f7617db04138549cdb1e17cd0bc482a4cac02c4c90ba6859b337931fff0ae687cfd1b92a9c93c567cf263ffee3c8d9e4c7ffc2dfe91c971e4c25b43fda1f3f0ae6b6323fb931fbb053d85f6c3c7616a70b6399d44d4fd8dc98fee82f6c127625bf0bed854ec198e15a733a883234111a17b504c1855f3d3930c7330be6a7263f760a7b0bed878ec2d4e16c73bc5647263ffe66c17b6487cfcd0da6751051dadc042af65dd30b63878ec14f6327efb64c5f7410a61fff0ae685adc188a5a9f0522831bc2c1a1ff5060687cbc8cd621cd056587b2c13961ef305f987fcc3a36099b04ad8286c3ada56cb065e966bc62c20ba30f818770c2da6349b0f09879e4ee9e091ee264c5f2410e21651360b876a3b1935a9f0b5b6632618020c3b063d82d042a121ec8f864c57d41681b0c9f064b4326d8ea223f1c6f78327ee926c7547a48e37b01930c550fff889cc2dc216f30f7982d2c3b5636b4c7a4c55942ebdf749cba49b1d48d3e38decba4c5f7410a68f8974a482d0c3e8608d3061e878f443aade890b2d8796c12b61d5b0f79857cc17e60c0b0b798212c11961f4b041587a2c44e673ef05dc85ee57292c5490f5b9b1d50a925ad33704715267e6ad840c2a4cb98573121eb6dca4c57343d6ec28937777a52712920b7f0579ade231293af8958a47c527c292275ed8a4fd9242b9aa14970a4c7f546bbda1499aef85594de560bb6ff24c7ffc3f9a1d6cef24c5f7410a6167936cf951a4a0ca6da4fb24e59243faa38deeb24ca9f488d19649fd2485fe471be156537958b893f493275f652485b842c6e0bb70ab2acd4394937a1d6fc4830043fba38df0aea855943cca0bb705f7b8d4481263f350f5885ac462364f0b3b9487abc1522175123b185c9c3e4e0863051d85f6c10761ec30efd8231c2df61f670f0382fe580920c5d12e89dab41806355ee024c3274ed5a0a75063a82f63bf13a1890bee67e266fd208a104866be26186a0af33ba463e26d8ea1ebf5bc4c559471bdd7899967877732f1309953d0f79e2619464974d3c4c315417720acb0f65b7a243de60bf304918772c1456099b0fad8236c17560ba30f81b76242a260a9518d58b29411a9dd89862a8214c3fb21715046ab96242da6349b0e918b2941745e589862a8fa042fca3dd2c2c4c28cc2f9a7d7adcc4dfdbc115e0a45350f7a626100217dd048185c0c3c722c9f1f8f8243413821d80d0c4c5bcc593e3c530f798240c5429de898bee82b2c3d961ef305f98746c12b621d5065e75a263fba17e3060a8ca643bfa5748c344d84cc18a9fa89860a8d0e480f9da898bdca4a241771ea898b2d85c6c3db666a2c544c24dc55fe0a653e0091f4b25130801346885f73451317450f2270a262c6a6474c144de22418a9fc89861a8d8043ece0ce70b7385f6c1476153b27867d227e112245b0fee831743bba1727045385f6c147608270a9385a9c158e9c90d444c92fdb08217b8c444e0225e113a0891b0087d9c2fb60cc72c5668226b6e20a3b36c5602263fba1f752eb191d8cf6c615fd051d8309c164e09a70be69db4bae13ebf10ab985f54186a16351b0082bcc3ece08e7067385b9c2fb6083b051d854ec2d761fbb06638769c3f8e0c3b05bdb8425ca1215cd6a84959fcf8021fdd0b51856f43f7a6a40ea84eb784145e94c0f284f68242f92f109061b96a7c2a9e0c110b38829c47dea15c90f348d69be2137c0105db96a7cfb1a1ebef084c2ffc111e0b7f062a8214d0c120cd30ae7830fd2c121d310fc2b5544117e71313e00658263d6e5a9f045f9f634fc65860997c2b4825d412da098b9b96a7d5bc1ea0985179f004e262b209390f82edb64137ab90f9b748263a62175f73f8b60254812aff16e04b67c52981dc09862a82fd4dfea808150988fcd517621ef30517b1b4412aaf470d204c30043fba08b5065aa1bc55bc1d809860087f75a0121f35045a832d4bac686f1066f74026145eb5510be4befc4c2ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa25905bf8559415e60c010be487f7418ba38df188d95ea5e472c639191082f043b821fc10f7e9541d95227eace31cc7f7418ba93013c18828ec2afa0c2705938224c13ea283cf91cc300471be93e94980857d413420a3b061382c9d7201bc39e61ca30e53873360106739c794d8e9cc398bf682dfb18737ae557947d0e6f57265e6da1cc20042fba16a10f1c8243415fa0cbcc21cc20055fb20bc8dc1cc333c3bbef038cc1cd45fccd465e030b5897c743d61f0398be487f7418a61e1d048e8747410de172f0b6e85c9c9bf61f26cfecd09dc3fb9efd98651825cb5fb30ca90bc887ba419828288dbecc5f242af6ebd8cbecdc0cc8ec5e7d98be482bcc172609670eb385f6c14761e7b75ecc229ce0663320e5ecc5a8c3f760a7b0bed878ec17b616c70bd3ba4a387b30c010fee87cd4116a1ddf051f9758c19bdadd98be4832642d321da8faeccdd4c18a9b5d9f678a73c44f6595d985fab696418867201062a87ffc2dc2ee593e00b496523b20ba5048f85e24152609957f2c6476618020bc90be4831543ffe40936fc4a1ca4f43a3f350f9787ac42d6208450ba892245e9b215c90ac482e242f121da9048f825ec2af67391041d828ec15961ecb0bfd87c1c18761ef305f98c5ec16820bab04ad85d043f4636b30511831a443361e84fa6cc5f243f760c7b0bed828ec3cf616fb05fd85c1c17ce1d470ed482e549c2da8d9862aa85450102eb70f86cc200418aa8d990b2d8796c12b61d5b0f79857cc17e60c0b0b798212c11961f4b0f6587a2c43c23f351aff85ac5b0821f210bdc82e942a71bb59862983175cf1209dd0519982242b3a3beaf9acc315411121789058f82e95ee921e550faa85494155616ab0af982fcc13e6cd40e6acc5f2418a651090f0e824743a3a0c010f6e85c9c3e4e08a70bed820ec14760bdb0be38271c18f615c90ee4a85641682082114cb6856618020ba1043082333fcb315c91ebf87eec506a2e02f72cc31543ae60b730baa87d55e461b659862987ffc17a60aff0bff82bcd5252280efd2cc54fc15e638deed2cc7ffc3efe0cff06078c6f418dd8a598fff833fc40120c6ee92cdf004cd8240013cd46896704b20c435374609662f920c5371cc8759419ca0ae50b7285ddc109e179f0b2f8757c3ebe0af30ab2ace6414c20c43062aade643a6e31850ed78c5042e4e08a7055385f6c1476153b05ed85e1c18f6fc990ba387fbc126a0ba57e6082114739a872904976de6618aa7ab905ed85f6c130e0947049a83114148a1daf04978a9f4c9a61fa50bb7874249b15b39998a085c9c821a08a6f1cce8fa52532fc8956cca76655e5216e105db676662aca458d18a06b66723329e995acc636662fba711304296d6662bfeaf29062185d7de3320c550ad282ffd61921d7305b987d54176e0b7f0447bc8c3e333c529063d828ecb6e19199840085f742f321f990fc785d3c3d9e0bcf774c67a662aca5388f74cc310c185e156522c69f0058a521fbb043d85f6c10761e7b04f3876e4193a0acb0f65827743de60bf32bd68236c12b61ec3158e64a6614c2c1196e4c8327505330c5d1ca47f2662f12d4994c4077266e6ca0c43064ea6ba5b132cf190ad2879955e31d4998a848272329330c01063d827241342178949f485f044c01d899864ebfba535d20c435d8c827742e4e1f27045385f6c10760a3b05ed8789c10ce0c7b678cb4e444b16af19ec8cae4639e3317dd042985cf41686174304698334c2c1e1eb704579258c2f45bb198600831542fba08532826828ec18760c7b0493bc4642a121d0905a08962c2a42d9195c8c85cf4168617430fa18234c19a6160f0f5b88e4c13de08af0bd1855543a321d591be56e466185ea918ec8cc5f7410a60a63588c6a466111e0b7f0bafb5ba3e233fe1906006c4662fba08530f31877bc9db20aaee08cc2bcc2acaee18ff0cc27242b5a09a11ec7a4fa3dc330c010be487f7418a6b01939b29222414760c3b063d8249c164e1d672e548317568320a33054e8278c13ba32990b9387c9c2bfa17db041d970343cf616fb04f3878242a122c7f35e0876a527d20cd522846d066180217c90fb385b9c2fb6153b0b9382dec13ba169d0ed485624aa0e15090b96a4a4527d1b019862987b4c2e260a5d39b2b4c04180217c90fee82c9c3ace5ca93ebd8b0fc17260883054187cb4165a1e6d04ee85624134217270f93a4fa42fb6083b0ee0879ec78b61f7b0ed4833543ed193e9860095ccc1421a3e98fee8314c11860cc3056185af43b7a1dff0579855942d460c9d062e8c504c8da17270f93828ec2fb6083b063d82e9c3ace17c704e38250c2f261f4d0ac687e4c3f5a0cad04e4687a68fce09b6e0f4d1f9c3a6d81e98530989b3fdd347635d74828ecce160c7b0feab2d443b918ee9ce7888785d9e1b6e9a3f3876dbadd30c55557482dcdb351a6e985e4822a43eae16d72fba6eba6f57241c105ee66ba784d2585169746aba618aad9a90eb987d55e4620bb6e974c30042f921fdd453485f6c17b616fb0a9387d9d11d21f35045a82ad5d1d2f8e90b568789c124e083b051d87c9c11f6f468fc74c5f2412921e0914aa831b3d1d3c8e90ab2874fb91d3313f0be4623a62f92ab693c2882b551ed209dd0f938229c10760a3b0fbdba6a43b5215890f0c858c531918f69860085f242cba1da90f04ba6a43d9208fb05c4856b414760b4104938f63bd6d3e5290edb6ada6e2627ab917c2bf9a43faa0ad50aea855943cca08c905a48f8943bfe17ff060085f2418a62e2570b48597414ba1da9051982d45d3520823047d833ec15f60a3b0f1d854ec3bf6092706838779c17f252e10be082f63c2d317c9545488f2451961da8ff34e1ea58cd2d4690aa18235c3c1e09cf052f820fc18fe09ff04db832fc670a166ee334c318c3dae0b0f0be78557c2c7e097f0f7fb49a412dd8a698be485dec2e4ef468e934dc4c4f57216bf19c2876db84d317c90fdd821ec18f617db041d828ec3cf61f7b0453bd1a7d352295504ee751a6180217c95834ae1a413ba165d55d4876a370d3) (ReplayFast.packedGroup 6 0xca850eb66f5175a8a51ad06739c794f4f5ad458fffb9a15208a15bf478285f243fba0c5305ed87f6c1876163b049d85f6c10760a3b0f1d854ec2d76160704a38259c3df61fc70e938299c180e0ce705138569cb16679a90be6a6914136216510ed48562416ba24451768878642afa0a33066a82e54c4ad9a458fee8314c3ffe0c711f8c85d4418620ba90637829e5188a1f2f399b857e4126a08230fe1828cc2afa1e73433c6311617920c55233588734159616cb0f6587bcc2be60bf30425828ac3a360a9b04ad832a4a9960c9518b0966bc160990458fffa8c15ad0a0bdb0fed830ec127617db041d828ec2a7616bb0bbd8311c128e1ec70fd38259c3dce1efb0bfd87c1c2fce0c070ad3962cc2bc2a1850637b3615260a3f190f9782e743c12466b0fb482b2c19aa1ef3319b8746c1336c984e6c2c5f243ffe1e510b2887cbc3b52466b056587bcc3a36099b64c282e4c13c617e31cdd94603930b16133554ba5e43afad18598b0b7a24b35e1f02d0c2c7f741862c68506389385c126a1651063c98cdcc19208850f41b54141971d685bd5c9ac35bff1e6858f3d9e1ec2af5c6858be48314c19aa0b950bca876a414660b9d688272a1618aa466b10e682b2c2d961ef30af98212c3a36082b054d85d6c7e4ab4850bf2827942dc657d12cd7a9e23690b0c55042982354152a16d30ee182e8c5a263160dc42c5f2418a6093505ca85e55f809c88584cca4214a35a0ce738f29f003210b1fff4482a1ca43e5e1e515782b7e2514b20a61260bbdc135e0b22737382a3c16f572f705d8029e34c2d763a413bf579c163ffe0bdb061d85f6c147616bb0b038301c18e273370618831bc14f2739f5394857e3260b3f19399b9b1db460b1f67067385b9c2fb60a3b0a9d87eec18760b7b3d5c931d31a0b7ab96dfc7d416123e0c6f6a82c2a4c2f1209956c829eae49122630126809ee23b20b1fdb10bf820ec3f0e2e02e482e0814573589058fff829150e521f2ee882c278cd782e978f082c7ffc2b9ada590b7f87ffd5bb21e7b04bd855ec16f617db041d828ec2a7616070f8385f9c134e16e70b70b8d44f43a1f2f0b5887ac42ea20a910fee8314d7a7282054902e7f641466157d04119b38b040b171373fc7f0163b520a3305ce9f2a3380b1fff0eb3972a52f12d689048f87bbcc29270290b65915fc2be637d30a85a10e3700b0c53062e85b74193a1e9d42c4720163ffea7f90b7f7c016747a6750d802c300414e216716ffc85f443cf60b410bed82084e265dff9860085f2414e21671041885f4479e9f7f9accf87734bda5d7f984259f6441495e7f98eaebbf634ff3e3f928d6aefe4106a9df8ddfcf57e5dbf1dbf9860085f2418aa1fff56ec9e2b42b921dc90f77876956bf1e3f98fb38339c2fb60a3b0663830ec134e778acefcc5595dbf38dc93436aa7241476157b193f6d7e67bfe091eeafcc78d4106a686d051d855ed5bb185f9866385b1c2fb61e3b0b5382d9cf351a9f9c0fc856643ebe0af30ab29959cd0d991f98eac94f7bc3f30c8d044685ed491c181f9c97ca9be4106a7033051d830ec158e0c2705938269c3ace60d1245685dfd56f1a6f9e97c85f2418a690810f0e82f742e4e08a70bed828ec17b616a705639de2ba5f3177f7a4464be63c6a0af30bbfa222385f31fdd062987ffc11860cc3056187f4c106616bd0ede823fdf1f2352104bd820ec3f8e1f751a66613e6139ab5d8fc7cc5a8d61f20c350ab2ba3e76fb2541b051d82b1c174ee928d87cf03e541f20af325a9adf6341f3cbd929a9703e62f920bdb0fed830ec2fb6083b051d87eec3d8e1fc70abd857243b9287790ed4820642fd20accc3bcd6d4c2f91fb798f6e878d42db9db798b93a6de62fb60bdb38986ade6b15a17cd66bc62de62b3246ad38986cde62fb61ec6e9bcc566546f258835ebc68de66c0208e7041d87f1d7af30c5d27c5775e618a608a70673b5e244d31cd798fee87dd4dda5f579856382e9d5bc1d57985308d77b2af30ce71bd29c4c34af3a6e90ae697b9c102df979ad4f85f5b72f37ab96864765e618861e9eccbcfeae47d15e9798fc9987053cf1c979846d8336c15b61ef30af982fcc15960ccb0b8d85ee4177228fd5a1c854e33cf31fdd0b51855f45fb60942c73cc30042b420cb8db3cc56841681d679862a87954984239ccd33cc5824142a9498c33cc7f7411264540dd3cc5e24d63dda7984008214c2da649190b1187ad53f11f279f65c82bcddf71d279cb9c830ec197617bb063d877ec3ff616870ec38211c134e1d67062aa3ee43d3e311b5c089b974144a0ba527859620c2e4e1f27055385f6c1076153b0b7d8201c3ece0be70fbd8781c138e086704f385d1d28423f3505258ab45b201efb9c980b04652f72dbb8c7dcc573544b2dbb94980a5ee62f120a3b0b438211c184e0b270eb39ac7bb7730c010fee8314c2d469301122d828ec2f760c7b0b438761c184e0b2704d382e9c3cce1d670ea285f34faf6fab9575c954a5437217270f9385f6c10761f670fbd8279cf3520a330ace9af0412863299044982a0da65251a104a4877043ed1a1b98be482f743bba159d0ab482725293217ad27f06bae62f920c534e5c876a4f3520a330f3d85f6c2e4e0bdd04d9b2ae3f5730c010b2e85624aa0e0c6d05e09247b95730c010fee8314c17ba1ddd06598ca6417261dfd0bd687f14aa0e0bc10f84672e6bf1a17c8f65cc5f242bfe088f0f5f82dfc2ebe15cd512cbb9648ec646ad2519828ec18f60c270593831755e72659137aab66a4812609d51b00a0a647e6a08e704ce85ac410761da90ba887bec966daf39860085f342f1209c9330682f05e19197398fff820742aae1ff7046785e7c3dbe15df0fdf831fc12fed939419c82cfbe67308010ec085e443e4208b0f19cc5d6416b270d0e19cc7664f53d83398476a14e3fa7315996b846f4e63cf6157b05bd85f6c1476153b04b38269c2dce79a8ea9cc7ffc15c227b305b68870c2de585398acc90ec51111b939841185633b2730c5505fa8566578720cb70fc28573415da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab94cf269a5617eafa95434ac310cf3ddfa95f7dcb4f93752b39cd046dbf3043de60acb0b3582ee5e52b17b974c4b25e3a52b7ab977dc64a563c1a160d6b8487d5d4af1829586278327de92acc950a9b8916db2f2f438e64ac74c5192befb91c6f7d2571a023d33051d8269c3acef301135f99d45f12b1fdd3cd48224c3ece157d0bed87ff42e4e170d0ed687773a12b1dab05d587bcc17e616f3342f602570e2a0a610517831542a7e0c2f0eeb874fc17fe17854b8aabca4176d97158e98b1c547c4aecb8e38ac2fd5d8e187158517b6c543a7ed9e4ed8ac2fd546299b15862aa5ce42caa3f3506258592c2be61ff30b1585f2c73b1a315e1eca2223862b9739418ac5f75322a0b3d0b9e87d5c2c1e15cf061f87bfc187a1e3d0aff83154ab1a08bf5ca485e141886f0d94cf287adb322bdde55b2c8300418aa1fdd680a8750417320a590b2c87964122e1fb70f27856f43f7a0c370fc2a8854145e17c93151946349e166e5d188d828ec154e0c7b0a9d857242e8e8a150ed482e542fd20884c50ac5f2415527d81049a826542f2a47c8d10ac314c2d46154f0ae6828bc62368d01549493c2c14761727062185b8418f60ba70bed8250c2b921f670fc985e4cfcfa227b2049828cc7e6a16330af193fb43b1dd0158600831543fbad3e50a9a87cd4116a0cb50fcb82bdc2c9e17370fc2acf9419be15cd2c418c46c9e1617270f9385f6c10761f6704e3adb9543ca152f062185b85dcb2aea4d9f2c2fd587b1d3e5d1f29f54419aa5240d1f2c5f2415526890c1f2c20042b02f2e504a7777976cb20c015cf285e04145e8de5c8f2bd796708238bf168f8fbd4147615891c9385eecc17e1f08dcf2ea7948f19d9e59f12903d333cbd2590ec19979b53cb0c010fee822d4196a1d3f06189d12b23cb0c9d52d282f7343cb0c536f728328c14661e9d5c9c77b962f920ccd0fa6824c4fc121da905a8876336dcb0c550faa8fcd410960a4b0f7982fcc2cb6171b155e87e8d85e20862d572c5f74115e0aaf065e7cb96100217dd0fff82e642f321f99042c8785c2a2e17b7043b8213c2c9e1f4f056787b3c139e0bcf0be787c04185e0af30621831545f0a88e50baa8e73411b61ef305659d23311cb1599062a855955cca1dd50bf6a759416aa0ba505c7bbd942b9a73eb041b7bd9744b21d4f5bb291ab4f572489edbb2c20dc2dc21db90f658572c17e60c0b05458256c3ad61eb10b5887e8c10c60a910ba88288c3d8690650bc4b2194147608a7067387f9d76b2be64ceb2dd235dcca0acb0f658572c2b9a16e10f7982fcc1816a259042582a2c1756095b0eb58753c7e6a1eb10b5887e8c10c60a91238e85d4414461ec30547a4194108abe658f4788a94524230f0f732d1d2c106dae65c732917bc106d8e65862a857342dc21db9056587b2c2b961ef305f98302c109608db054582eac12b61d6b1f9a87ac42d621fa3043182a442ea20a230f6185fb5df4a0a5505d282e3d20ca17896432828ec2af609fb06038241c3a8e08a7067395c7c19aa09950f47829e445562de8e432c5a1c108e0c2705938759d74f190658be482c343a1a16b504ba928ccb10616cd1e909fab3df4b17c9238eaf694151eb3a56e52824d4147609470aa3830ec18f617db041d879ec100e17070f03857e414f2cf2526db6ce9617920c550f7283054932208d50fd4857a41951bda5862a8214c162a08d505999b8a42da58da584b6bd696f5f61edcdad2c2d742b1228cacad2e70e55e51e5a5861aad9634b4b1727045385f6c14761e7b063db23a3334b1d3123f37a69618aa1fff52e285adc6f0a15cd4774831bc2acaa8a505aaaba943e5e08456352830543f4a1eeed752e0d4443c298390e8d85c6c3de60bf304458292ca839c6a5862a87ffd714a16e1546c82e943f4a096d048f87bbdb94a0a3b0b438211c184e0b270eb3ae9e5994a1e354aec772962af61d470673ab764dc2dcca58b438211c184e0b270eb3ae9e43c6a51ad533c82a4cdd0e3734dc52c31543ffe099505d28247b514b88a504b6a8543114bd52504ea85f542c6a1e3528d687d9c11ce0ce70bed820ec147616070f83830edae49cf258b5887ac42ea20a916e9275c963ffe95d90530b8d4481267a1d6fc487cbc7e6a16b10f5885d441522dd257992c596c3cb6095b0f79857cc17e608cb0e8d87d2c3d96618cee92c300410c61fa30f618288c17f21e850be0ad9e3aa4b8525048c87b5417aa0a3570826149617920c5504298314c3ffea1510b70b8d4481267a1d6fc487cbc7e6a16b10f5882114e23a17510548af7152bb2f3c57f24856fdbf8ab8250f7283054122a1eef3b9496bb43f460acb0f658572c14461ef305f98302c2b560c6b0e8d8216c17561d6b6d3c8235414a615e90f4a85c8c144a0a0362128ae6c14660a3b047387fec10768e790f8387a13884b171341028ff6c587db8258fee8314c126a09470aa38751c2fb6083b051d85c1c2d4e1f6705f38781c3ace820549029e6a3bf8b0c55042987ffc162a0995048f987b4e0520acb0f658572c3de60bf30605831ac1756095b0eb58235410c61fa30599b69e3e78b1feb040d8286c3de615f30ff98232c3a361f4b60806f7163ffe156d0adfa70141476157b0ea38339c2bce1fe76482833557109a5c58e9896a7c12da15655462b2714a35a09996562a0713938b1f67067385b9c2fb60a3b0a9d87eec18760b7b4682607178d8a17c9062a87ffc174a1fa5048f87bbcf57226812448828ec2af61da90acab0b138d8b0c550fff82e943f4a091f0f77bab16152617897a6272b1618aa1fff0b1a85b54174a1fa5048f87bbd858b1fdd054985e25e98a7ab90ae4b49643f763d7f0b4193023e98b1fdd05ed87f6c42fe17db041d82af43f7609670fc3ba5e4139215c539e06a3163ffec8850b0687fd4181a09995ea2858d42daa0c450522831bc3e5e466b10e682b2c2d961ecb04e587bcc2be60bf30ff98746c13360a9b05d58256c1436c3450adf855b4a99631616f44966bd42520a030f819eae42c26217ee1a2c7f343ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x900d8b51874c42c8a0c870f1d8329c9e15bff5cb9c85a3c148a0c372421928cc9e1617270f9385f6c10761f670fbd8781dc7ea178f0fec8f12de7ea85d55d948fcd4739ac1c0f9fac268c3b46b9d50b98a6c53c7eb17c90652826254dead0a8fefac213494664f0b0b9387c9c194e17db041d878ec3ece1e0704e38219c190e8e61757a85a3c108a0a4504c7830dd2baad709062a857243b920889537a85e3c2e2a1fd91e25878951dea1e451ee1874ac4f661ff30bf963bd72e7272ed6bfc8e7347e6ad53960e069bd62f920c5352ea8262414661da904118e0f3d5eb1fff0b51859e58eea17f90b22874c5b9ea0b93763a8584c3b9a15c90444a03d3b9eb0c550fffa5ce4e4821d8304c9b5c24154a178f0b8a87f6541ea15c92a6f82225d1ea2b413df082db3d1eb1fff4b9c8773419d61ef30e8d8236c6b8639cd48fc683d63ffe97397bfc603d619d60aeb0b7587bcc2be60bf30b79824ac19561d1b0b9587b2d0d12237d3daf919ab8eeb098f0622830dc179217c9062a8214c18a697390ae48772415e281750fc987f143b061d8f04f29cbb5aff2c2b51ce68fcd411aa85750bc7a975413120a330ed4858cc1752279b0b69615d6179217c9062a8214c18a69739044a87c542da60ca90b1982ea41466e1758ed48328c1262617cc0bac314c2ec62b05553a8760d2cea1d8f19d98578c12620a330651985f32ceb4133059585cacd5421ef30af9859842de61d1b0b65b6a2354eb088d0bc9921b584ea0b450f84a1de43a9a154d30be709d618a61d8f19d98578c1262e9c905197b1d618aa973905c987e4c3f8a16130ec18763c54fa1fa5326985724a9be08896b248c4c590ea1fd96b3c721d611b60adb0f7982fcc15960b2b0ef9854acf6bdc0758600afed42f91ffb59a90bfcd37f6b17710fb89541b3f6b570905ed7bed6180217c90fffb36d42e221f110648826a42eae0af30acc9dd8cb1060a3b04d389afde6021fdd0629b76d5fb6a157d0f7185ed417fa0a3305c6acde43ecdfdb58629829cd5b69ddb58fee823d43d060cccd6dac31cc1599cdb5862987ffd8b6a0af3047985dcc10be95790519716d7f36a99b4c2dac56648b99f9b5b898856649ba60bdaccdac7ffc10bed1b4d4dae13e5e729c9b58fffa5ce43e7ee9a53970746d7900a7131061d824ec1476153b06738569ce5c251ad33a8855956e01ceb58fee8759c587e50990bc975ad72fb20a3b05638309c164e09a768407ead62aca558cdd5ac23b54569dab5cb9c87afc7c4a15cd0b708566491ea096d4ba4bc9e4186ad9a8d15ae2de553f1c2b58ed582eac3de60bf30b798746c3d964c90d65ac5f7410a680957f9a87cf4117a16630f3182d4c2dae1d0f051e824f42ca61553304f856dde16af495055f7c2d617ea15cd4b9c8310c2dc2efb93e00bcd648fa5ff35840085f75c26abe350a9a874d4166a17350bcb833dc3c9e089f0fef834041102163d0a9e831542f0a8b35059b903550d2a08dec59ac74c57d2a0c554b9c8237caf920c430b70824342cd61e6b04b5875ac7e3e1ef30af982fcc18160b0b04258232c11b6150b0fa585cac15160bab04ad8572c7e6a39cd0b5887ac410c6734d3d2682194d399e135cb9c82e643f1e164f7a4aa0f937c6b2f856f1ac30043fba82956dea87cd4116a0cb5055a825f43f2e0af7061f87e04188209bd0bdeb7f551a020a3b063d877ec3ff61d87042382b1c164ec2350ae6aef53846b0cdf2b3f85c3414c21d834b9c830442e6e4f0b25199620c2e4e1f27055385f6c1076153b063387d9c3ef609c70ba3b4d85606a8f611f9aa1755a069b035fc7085f23a06b0baf062993034e8965c4b051987c14ec960934efeae3f5419bec3d9060898a8c2e6d8fd5cb9c82fd577aa1d3118de82ebd1a02c315051d832ec1421bbd5a34385cdbb7ab0c010feea065414b216590f2c82564122e1fb70ae785e04108215bd0fdea7753fbab16a30ed38259cf0819dd5c680828ec19760c7b0ec38211c174e1d6770ea657563b067240f2eac2a4c2f25a5d58f8987654154985d585258f4947df9b9d58ec188df42f261d1b0f8d8584c3de61ff30565876ac3a56dd54f0eafe55417eaf5554f6a830442b92c5550ee467b56186e6e5d251993c2d8caa17270f9385f6c10761f670fbd8781da1aad7096a9c831552e72f2d50faa8e7359542f4a0f96ac2f242f920c554b9ca13543b5208e94350ac3542f1ebb2904c7b42543fb2171505dc82b2c3de6084b1f9a832a411aa0be560e0613572e72e8d51f9ab5fe594aa1d8ef46ae5ce5e942caa17ad0a1e842f1db0d585ca8f7bba1ab0c534b9c8760c46fa1da30bc987e4c3a360b1b0b8d87c6c113616130f79857cc17e61ff3060582b2c3f961dab05558292c17960adb0e958202c7e6a27b3054985e3dbaaa098f043c889ec146615e35f2a8763d9982168eeeaac31543fb217150492826e5451208d4faaaf55541822a554eaaac57243b92c55552aadb98c186dc5559c93912fdebc9f955cb9c8553d3caa0c370ae68c6f4131e0a11418a7c5572e72aea51f9a8212c14961e4b0f7982fcc1816ea88df2ac245410461ef8cf2ac5a8c188609431f4685e4c3f261613412ab195514aa0a6146f2719562f920c5505d287e942f1e1d8f4350876a594ab16096690629572e72df895d4aa5ce5bc92168f5b948b0e49e15825585e48315410a60c530fffa5ce43d9a9295372e93c2c2e4e1f27065382a9c2fb6083b0f1d854ec3ece1e070add85d1d1cc2608b04c79386c159616cb0f6587bcc2be60bf30a8d8746c11b61ddb041582eac12b639cd2f0d824d4162a16730519858cc2bc608b30b698763c3df21d230b47821cc13cab4850b7482173e72b080105e4831542fba97390f2a875543b4639cd7aec8236c19b60adb0f79857cc17e6090b0ec582b2c2e161df30b8d82ee42f72919534ffa0a243d821d810f90878e411620cbd0fd485d65e6719195840082f2412e215714144606576d2af4957d4a6fa56f0624631468099d4414761d677980be2544d7db695c680828ec1876) (ReplayFast.packedGroup 6 0x9c6d0f548283c191e0af30ef68566481799c6d8fffbd1b42fbe0a3f4636c24fdd759f46d8fee8314c3ffea86d066182b0c11fe1dff057985664b895d86db898830ec1476b7d8d436c7ffda0da177f0b7fac1b63ebee3ace836c314c3ffeafad05e982bfc15e61ded551685594e2629fb530006beb63ffecbad70968217d6f5b156559d675eb63ffe1e710bbb85fdc181e1e0f0587827dc111e1ded7e9c7aeb63a7eabad8ef6a6733975b1fff45d6c21fdc25a177ed9d6c7ffdec5a16ff71d6db1b59199a3adcce6acf33875b1fff0f9f8337c197e173f0afb85afd1359adad856bbcab39b5b1fff04078777c10fe167f0ebf85dfc156ef9ad2d4fb84b3f35bf1ad066f832fc2e7e154f052ba26b3935bcead6b84626b79d5aa3ccf8d6e6695035ac1e9040ba87a4156ecead7e9c606b618aa1f850ae6a9ba53d5b97390b70b2dc551b1cead84b6adab419da175edb56cbe158d5a09f7045f8295d1559c6adcb9caaab43eaeeaad0e9885735aaa1eaadad4f87adb555b5acb2a3aa2ab619dab0ccf956c30042f921fff0b20879042c2217110f8883244135216170ecb85d5c19ae09d70aebb52b419da0bd6ea56c31542f0ab0ad645682fd42b9a0bd7060b82bcc3b3215656a969281b915b16574a16af73417adb0addf968595d545ac0ad057982f5b815b0bd7242183044182dbf2d85fa82f5c15e615994b9c855958e5a22730b7088024182e089706229941b8e5b97395d96a74b5bf11bb2dcb9ca0cb5dcb2378578aa9620d3a5a7a1d20498fcd5e64a1fa30511831741599832dcb9c8305d3a5a952d4696674b618aa0ba50f4ba5ee5baf18d2dcb9cb79242e2ed52d85229141b2a5b39cd046d82b6c3de60bf30565859adb25b171b7e46664b618ae1ef70b4f8777c127e1d3f0b9b82bcc3b32bbd4f096c77b56799a12d84cabea242ced812d8be4877b59c5a15a9056b8575d7b9aaa2ce716ee8b50c5a934cfb16c7fb56c5befb55516758b63ffe08ff057f821fd285a1f3ec316c59fc3afeb3ccdd16c7ffc10be1e5f05afa6f33545b1fdd062987ffd285a15630eb185f4c2bae1f0f0f5e82ef415feec2d0f1ab64a4e065ec2dc616b96942d46e8f8c616c2bcde85bd9295bec6d0b617ae088f6466650b6180217c90fffa60b43e220c9104d4b4de42ead982d8fffb20b4141ecbcce416c30042f92a9f90fb8833c42d528fcd041a830d4191edd79780287f75baf20a3b05638269dc3f18fcddbe682bcc191db7cd86479a1b414760ce745e687dd4cea2660d0f53820ec3a4d9bcd8bbb8213c153eb3cce5e6c217d90098bcd8fbaa17e41119b3cdd1e685cfd53f2db795c6668f37bb9a099f54fc87d7d7b9b156577da777362b32e5cd235691d8c14760c7b646682bcc2acad2953369797368ec60a3b05638309c164e09a76840b2333339b0c010fee87ffc3e6a08b5065a85a7c3bbe17df0fc083104137a17bd066f856652e72a4cd61ec91ab48ec60a61051d85eec18f61dfb0ffd85a1c3b0e084705638269c3acef5790b8682bcc2aca1d83251993c2cb10617270f9385f6c10760c670fbdb4d85606a8f611f9a8292d0baa3a336bfc82fcc2ab2b2110ef9b6403499b1737372f830442c6a3f4cdc66c5f2418a61e1d048ebede3519b1e353819723362ffe1d3f0effa9d33619b97390f5fb3d34739a0adb05f9877cc2e362abd4cd282edc2b9a21e169b873d376e9a0bb706219c87b6e9b97390ae68f8942dc2a8d8d3a6c5665769a0bf52356ab933769b1ebf17c2a4d352b4a0bb7062185b85b56a7e130ad2bb2e3269b0c554b9c855cc3caa1d550baa87d54739af5d9046d82b6c3de60bf30565859ac3fd61df30b8da19343bfe17ff0e9fa8535229a1d9911bea2535f91a1ebec4a6ec5341822705ed8a6c7f55aaf2f64cc8a6c2edcf8da944cd0a6c768c2b32d709672682edc2b9a541b0f5fab9372982a9f8e726f5934890ef64d86228e3f42addd64d8530858343d7e35df0fea9c17b0c9b1fdd0629b913411860cc3056185b0c46fa924d113985664b8960cbec926ce3f4ff3eda890bdc82ee42cde1d1f0af7855642fb2898d04ca832bc108a0c151c4c87be3289b27b35444791363fba0c537bc6859f42ac60b636826876642acaa84db0008259c2fb60bdb3d5cb94a3a09b1db70ab29800412ce17db0bc388df44f665433125f9fe7c12de17d9272585c7bef1b237d58c6bf6348ea25e9f3da4b6a242f720bb92bcca2635871ae38d115187cdc2e6e09370f1bbfed469d6407cf1c6e5ce5536aee58e1c6c76646946ff34fec6cec952e72644b7e4692a44ff3e17b905dc97a7c2ada15cd2bcca26344546ff350f6a87664e0661737049b822dc14760a93675a626361002e3390bee6c636100217dd7b468566444e6fc8d25489fe7c2f720bb91c7e85734af32ff35719c88a8bed1b15990fff82db5ae11968d860087f743ffe1d41052c859643cb209590e8b831dc149e0ccf0b678773c105e17810420856f43f7aec8d0bf6828bbf91b9739113982ee4ff3ef294f646f32342aca0a2ee646d1804145e0c556246856143f0aff350ecc830db891bf50d0aa78310d111a15991f46b4c043b0e0847632a622362d4697396186830dc8fce1d994eea82914188a168f04c7b4c343fea0c0d0b06919ac439a518d056585b2c739a0a3b0f79857cc174e1d670e8d8266c153609430fc985e4c2ec616132be8b4613a61b973910048a9f444e664d2e186e5ce42b9a31bd0b70bb965bc92098f0b4785664108a9dd4fa86c2fd52fb20a3b0bdd831ec3b0e084705638759c2b320c554eea9b9742daa1dd57efa82985821a1fa505d28763cf0fe178ee086c5f2418aa973964068263c188a0845061b85a3c90864a33278585c9c3e4e17db041d85bec3ece1f7b0f03af035241a178f06528262412921da97a5087d5509a9920d8be4a5ce5f98239cd426aad6943b51bc0d8be48314c3b06237d0ad187e4c3a36171b0f7982fcc3f960bcb043cba0343b1e15e30be2828cc2c12e174f406c315413ca68ace406c5fe57fea1679480683044186d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb42d0b37bc55415e6b7d90657828ec2aca1599512c8211418760c7b061382c9c174e38b70be68250ce8da5f334cbca99e46171ce3d85f6b0be43bfe0af36c36758f63ffecc3d057f82d5c181e085f0bef821fc2d6eea1d062a87ffd2e721f3f64da857343caa1d550baa87d54739af5d9046d82b6c3de60bf30565877cd2899cc3d8be48314dd7ba1e1d0a8e830cc12ae17f70eef875fc156ea83d04b6be6b417eae0ecd41ec31552e72b3cd05fa857346f0a177f0579ae3342e4e08a70bed828ec2b3215650a93832ed9ab20a61772cbc5554fba0ba52b438787b4fbb97393d0e9024c7e6a90a90f5882a457071ebdd85e4ab7743a521777057b82c3c2fae088f057996b2dfbbad6b504fb7f77617ea15650acc85b85e4f2d0c8d6eec7f7418a6bf5d686eb637417eab8dd0579b677412c615630be985595cfb1d9dd862aa5ce57dba17551ce6a4d3411b60adb0e9b87bcc17e615cd0565859ac3be6d92cdf6ee5ce54dba1d370ae68c6f5e2aa1daf0497821142aca15993006918334dbbaadd0b9b856642aca0c5577dcac324174a8a88d56ee5ce42b9a31bd78aaa4b742acafcdcc96ec54bc175e08450ab285665fe69fcdd8b70b1375519a3521051d879ec16f60c2705938759c2fb6153b0b9385b9d7009c4ddcbec828eda4f2cd58dc6ec7d7d9199d8dd8fee8314d475ac3ad0ab18758c2fa6ab6d0bff743762b2e1f970f6ba9ba4102e15cd515a8295b7ebb096d57ae87b5c17daf9acd7aeedd7417eaf9ad0bf685ffb6ebb0bed61d675d763a62fb5ccbaec30042f920a410ad48545d5b59fb5d860085f2418aa1fff4b9cac6742ae617550faa8e73411b60adb0f7982fcc1596166b0ff5877cc2e36b65d0aa0879c42d521ea9050b821dc141e150f0f878323c3b32995d04b6877b4b53ec3acccaef79742bee942d0530b6a25f98238fd05dc85ee42aee6f9905bb879dd131a0c4550967797644e638fd05dc85ee43cee898d062290c1b6cbb97397dce82fd5e5ca5a9f04b6b01743b328a5d712e8223c3bae1f5f0bbfb233314bb0c530fe9820cc11ae1e0f49a67897778ba15970fcb8255c3daedeecde2ec314d18bad45d05e985f4c161e934cc62ec2bdc2d3e1ddf43267517788ba17770bfb8916d72f1c45d8be48314d10ba864d0f0e824743a3a15d30ee9bd69310bb1565113982ee42f7228fd44c68d28cf019c05d8fff823fc15fe0b5706078217c2fbe087f0b7f826642aca1fff7e46889cd70520bb93fcf8a3f5ea09fb9d8fffa4e7411fe0aff05ab8303c159e085f0bef821fd36da1f3ec9cedd2359b3a15970fcb8255c11ae1ed70eeb8295c3bdaca6d5516736763fbae59d063e8783c197e812d0eff79677d33ad99d04b6b0eb59b5a1ded5836766779c5a093f51d67a6762eee0af70bfb82c3d01da09f6d8cec20043ffeaa9d0f40879c42eee0af70bfb8303c3c1e0b0f0ecca3a75a1da09f6c74ec315417eaf9790447b507412da0af30ad2b6f542daa0ba50fd2875dd858a0976d54ec30042f921fff7a4e855043d52087705078543c3b328c9d05faa6694191e096d0579b01d4cace0c7ac64ef43b42bedf49d8fee8314c3ffe9b1d063e87f4c106609cf0b5e876f411fe1d99584e832fc3bfe1ded0608b0be3613b0bf54cd2877fc12da0af37f8e856955439ff1dd50e831542d460ba50fd28747c2bdedb1d0bed82f6c3cf67ab93c56aa4a414f61e3b0bd38250dcba9db1d8549bf753363b17c9062987ffd3a3a1e1d048e874743e9e1ddf043f8574c3ba61d99707682fd51b4a99a4ce8ec7ffd543a15a55a8e8593da43a0aceda8efe8743b324a87730eb0eb512da096d4c9685f2418aa0c535f0e82b942dca0b5f0faf82bcc174a1fa50ff785dbdd58a7ab90549920037c3bc8cd0579aa1354d2a1dd57b0e85ec45c09f61da3b191ab414760c7b31697987617ea8c6d69b682d7d1ed9fa1d8fff82bfc16ae085f5c767a87617eafb6cd50ec7ffdc43a164f05678273da43bf36d68768253bc43bfc1d057b85a7c147ee3ecfe0ef4bb418a61fff6a0e820cc11fe1dff0ecc82bcc2aca701aea0ee4bb5883a0b99048bb5db3883b1fff4b9cb8fb42b2e084f054f85a7c10be0b5f0fafbb5b43b32b2ed557682bcc12da15652f5583114148a1daf0497a1ca4181a1ff50b06919ac439a416b056587b2c3b3e1ef305f98746c1336095b2b6597ccdbd1231612cd78229c14061f03051d92e7bc7db1fff7ef682bfc16ae84ecfef6c76656bda15350b27824fc3a7eed6d0579825b48d0db5ed8fee8314da3da15630be7858fc3d7a0bbd0bffbb5b415e6096d75b4b43b42aca7ab918c0bf753a3db08017b7682a042d021dd776b682bcc12dadeeda3b191ab462360a3b063d85594efd5f6eddd76854fc15e617ed23569ae542aca7ab92e93ac01375db97395576a0f959d5ac4ecd576c2fd565da8aed8617bcbb62acab76cd976e8eb5a5db096d76b664bb610020bc90fff87a0413021d290fdb85ddc15ee0c0f05878223ddada1d990579825b48d5a783133c5b13b6e6cab0c8c276c2b3c17beb8ed8befb26d42dfeed6d0ab2a2db391db1fff0bef828fddeda0cdee876c2fb41822aa2cf076c75fd7eda173ee076eead4129d80ed8476b0ce55459bf6d84ab85fdc173ea76cf7b6c54d418ae1ef7463663db6153ee12d0faf6ddb63bdab62cebb6c793d2d19976d85f69bcb55459a76d8fff8203d1759876d8579902f3f6db1fff05078217d36dbb7ad0b7f7adb611daa3ccd5b6c2bcc3bdaf42cc5b6c25b56c59f36dcb9c82fd5e5c9d36d8feeb8eb415e61ded4eb6859f4c002aa2d4dbc8259b3adbabad70967b5b63ffef66d05fab79b50ada1e710507a66957cda1fd6d2b6c56642fda7906c2b6c7ffd12da17770bfb8303c3c1e0b0f2d65bf4e312db1fff4b46a05b411fe0aff042f85f7c10fec9b4c0b6fe6b56dd2be6d8ae6a7ab3bcdb08010fff83204142e0b570f6bbc6b3ecdb1fff45368285c122e15970fcb8255c16ae08d70f6b8295c3bae0af30ef6b5ad394dbc339040b629b62f921fff6bd6a5a35875a) (ReplayFast.packedGroup 5 0x15370acc85fb42aca82950622856bd26022623051d87f6590ca17eeeefefb7f43dc280c8f6fec566533fa1fd57cfe874c4188a2fb30ad7b27f42b866c69175a8d44bf3fb15370bf6a3ee5c19199fde4d6825b42aca8294e4fed19ac933e09236f446c7f7a9fa096d50fe8245d3ef9a1fd8fffb3bf410ae1757066b8275d5dfa827d0b2b6bbf63bda0bd6e77ec7ffd35fa16f705078243c2e1e0bed062a857dc1886c0bd4cd287e143fad9afd862a87ffdb9fab2fd0631b09f419fdb2fd8fffbf3f43efe0bdf413e87cfc2dda16fefe7ec5fb42ffeaa7cee7ec7ffc2a86083f04ff823fd04fa0cbf0ef6877fba9fb1fdd062987ffd94faff7d063e829f42a861fd3041982b5c2a1e083f04ff823fc2b32827d065fb0be5c75a713105799506bfefbdf7d0667af1f3befbaf7d4fbec793c3f9eec7cd7bec7ffd0efa16f705078243c2e1e1599413e857dd0eda0c8ec3bec7ffd3afa1f7f067f82bfc2eae0bdf0befa8df42d6e827d0fffb58b418221f3ed1bec31543ffe1f85605e8310df6da1f3ecebec31557cfab17d6abe858fc166e1f856a3e755f618aa1fdd0629aa9f418c615630eb185f4c3dfe1db70fc2b02f4188616bf4616ad0b362fb0c010f208215c2baef2ad06218595de5da0bd6df3ec3005ecfa1e41042bbcab41886d0ed0b2b7d9f618aa967d0b1fb09f32cfb0c550feeaa9f42cfa0c630f7f85e15817a0c43687685afb54fb2f856a3e729f618aa1fff0b088285c122e0b57046b87b5d84fb17856a3e609f618aa1785715e6f1f618aa167f0bc2ab1f3d8fb15cf4b466b1f63ffe1d570407821fc3afed47dec3e87d3c13be1ddf053f855fd817a0c437076761f61002f07d0ac08593de6da8aed04a77c1f70f7a1d5f0f1faead4157e0bff0579856642fda1565565a8315418869301051db2194163e0ba5664a8fb0ce23e0ce10eb08944b0f7b080149de85a042b2e1f970fabb02f418860a570eeb82bcc3bdafab4c9dec5f7410a6e6bd059e82d0c2e86160f0b2f830fc187a1e3d0acca5af42bfe0af30bf685595bc6a1dd55cde85734e7d61eb6dcdec3154188617a30b2d8796c12b61d5b0f79857cc17e60c0b498085bcc10961d1b0fa587b2c3d160a3b1139b21942a3e0ba53d6c95a44148aaae4cb5ee5db4117de6bdcd5e85ddc153e169f605e8310d1eda099ecd5ee8af417ead2bd715e85f742a6a163d7c5e74af610020981715ec310d8179a2bdce5e82bdc13ee0bed044782bcdf5699cbde476b52f5697a08df51e6833b47c49b4bdf25ebadb3a97bc0bd046fb92f62a7e0af30ef6a16d55459f8bd846f854fc15e60ced585e82cdc3b3215652e93ab2d3617b97390ae6856642aca81e97d2c702f6180217c90fffa5d75aebaa73d0bb887dc42d521ea905078543c3e1e0c8f0ab2a95b34e7b1fff659e8213c2c9e1f4f05678273c2f9ef36d607672cf62f921fdd062987ffc2d4697396b1e821f418fa1fd304198235c3c1e16bd0ede8274c11fe09b7671ebe6b4197e096d0ae68de15269a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff58fe8759416ca176504728265c3b2e1f7706278227c193e0b9f0fcf8317c14be095f0aaf828a4125283390f4f85d7c15e617856cbc8315537facffd0ad282e943f4a17ef05b7856642fda82950b6ab0b142a6e8fb9698089a039ffb0c556efe87d542b3299fd0feaaeff42a6e15cd5118825b51929bbfdccd2825b4cd719bfd8b70833843ac2) (ReplayFast.packedGroup 1 0xc550fffb180c17321517043b87e3c159e09cf0be7b09f38c070bc9062a87ffd64061e7105948585c3f6e0c0f0f0782c3d84f9b20385e48315410a6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107)) (b20 : f 20 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 86, 113, 120, 153, 168, 193, 205, 207, 208, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h76, h86, h113, h120, h153, h168, h193, h205, h207, h208, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b43 b56 b60 b76 b84 b96 b102 b103 b104 b107

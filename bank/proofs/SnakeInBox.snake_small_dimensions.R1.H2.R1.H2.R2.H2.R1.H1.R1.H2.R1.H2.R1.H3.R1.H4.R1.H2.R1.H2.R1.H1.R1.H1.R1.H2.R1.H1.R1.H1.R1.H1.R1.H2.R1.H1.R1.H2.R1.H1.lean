import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866109059) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 101715094462613) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 12550627475) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524477583) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 130572843752768134553338000) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703)))) (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57730333745221)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)) (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61028197523471) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 122609573945543) (leaf 114912858267791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327403610181)) (.fork (leaf 64327403610133) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 121510330785941) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 135804116164807) (.fork (leaf 118211661586583) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690018337) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15772475619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15772442787)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 128108474212521)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 149311710749391465442230478) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 139105067245757) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4243797) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4489649) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 11543470124)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 1925179) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (leaf 38119047188)) (.fork (leaf 38253281302) (.fork (leaf 38387613732) (leaf 38656098346))))) (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39730249820) (leaf 39998783592)))) (.fork (.fork (leaf 5210681) (leaf 5292603)) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 44162933309)))))) (.fork (.fork (.fork (.fork (leaf 5456529) (leaf 5472915)) (.fork (leaf 45505274433) (.fork (leaf 45639508545) (leaf 5636775)))) (.fork (.fork (leaf 5653161) (leaf 46981849669)) (.fork (leaf 47116083781) (.fork (leaf 47787254343) (leaf 5833407))))) (.fork (.fork (.fork (leaf 47921488455) (leaf 48592659017)) (.fork (leaf 5857865) (.fork (leaf 6013653) (leaf 6095583)))) (.fork (.fork (leaf 6177513) (leaf 6259443)) (.fork (leaf 6185553) (.fork (leaf 6341373) (leaf 6349397))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7305858332c1b02174905588344418620df305f985fcc2ce6097306b987b2c1216162b0422828242caa0cc50f424d8a6114a34291128820e43f160a73063982c2c571134298400826242ed608eb0675829cc12e6177304f987e2c3e160b730418830c41bb232890f10897262e920d1106c04a72618021e950f5085d5c10d22cf105578b92414e609f30418830c4122232b10b438261c170e165b05ad8236c14b617bb067d8a5243d820a410f7082c6413ca09790fa88221414dd29499b9887a5262930c0104f085b8414812e498600831cc1616176b064d8b824145e225115c48283c13c216e105208296c2cb6168719588244418620ca51d844ae261002098904528ec2410620c3104888cac42d0e0b870b2d8236c1a760cfb194485d241a222f909944c36243d2a092905a887b2414de088516884a2262cba096b06b5825cc1ae60c4b0ff5894227613165d05f987fcc12e6177306258206c4a131fd9041c8328c1146177d065e827725c130c0104c4836243d2a085305f087b841bc20a8505078290414b60d5b0b2d82d6c3ef616870b9d8cac412220851061887b241be617f30494859cc1ae617490b45835ac10ba089d046985b943f9216b1047785fa413ca16789678c3004157227b11cb8828bc3dc20de105208296c2cb60bdb0b4388dc46561337185888360246e30d890628858a41b6a084c92b8c2a7411a5397184008262444a23c710539831cc16160c9b1ae88206c2ee622718ff98c6c278e3165d04f987e2c1bd60c3106518228c3c861eb904ee85df42fb127b18400826242ed608eb0675829cc12e6177304f987c2c16e631b18418830c416221f1114c84dac644a235d09358c2bb414b93ab1867285d22556325c10f444cac61b6a0a4c9158c2ed412193cb184c4837ac17d60a730b3982c2c2d1630310ba487a443f91373186bc87d543cf13b318ff482ce256630ca304518790c1a8632309698c20043f160c4b0539825cc18e60bf306c082544106136318be18234a4c630a730bb58326c6ba132318b2e8214c17861fc31a18c277411a608eb1418c25cc2d35303184c482ea42f52174897e8c2c2c3e160c8b0539825cc2ee60deb04758266c6ba3165d04298328c11461e4306a18fb4613ba09c304694db4614862f809368c21a42ead3ad1861885d5a55a30b211e404cb462cba082b0b158bd4414e60d73057485dac3fd609dd05e18228a5ea3082b0515829cc12e6176b06258894417b13d51934885faa5aa30a7304154d5467442082a92a8c217472a30c9d0ba44a5461696167306f948546182a089904118ce426ca30a730b398592c16961f3906dc489462cba0e0316f04b1461002176b0675829cc2ee609f305b987f445f230d5106c04de463d2a0b39049c832142db133918fa8859541bf22ec104154d6462ce60daa92c8c2cb412193991841083602532317490f2883602432336610bb54fa461122168c9748c59ac4cc20d6a9348c25cc2e353a918f118367476220b2d0bc685eb418da0a6d04d48589417f20bd09048c2d0c65020c9105f58ac8410f13b118fe685f341351331184228311412c60db09688cf8443d2935118ff5835cc1ad539118b8d8a44612e6096a9888c2f64184208389f08c5f9412f12e118b3885f026c230c7305b9829cc2ee60deb06758ab027823164105204b04618e60d809a08c5a242d420c3b0b2d87b6a60232621068d480461876093b0b2d8236c1a4e092715504af8619d6177305b948f8610e20a711e804b786160609dc9af0c7a244bc3167105204e7861b1216890f4485bc43f621ec89770c7bc43d9136e18fec8fd8417b13ae18539837aa55c309cb06e5829cc2ce60deb0fb58ab0249c30bf10bf685a2251c317bd0b1e4c3862f42166106c04fd861a820d8097b0c20041bd617eb0539825cc18e60c4b06c0835043fb1356185a18ec84650139618f2e8788c2c7a0d830fa38596c138d36618539859aa4cc30a7306b985dac3fd62ac09130c7bc42d113c61850c8306468c3163d0bac8290270c3162b0651835cc3fd520618b2e87ea413da16550415828ac2c560a7304b9835cc2ed6171b0ff5827741b2631a186be8228a43430a5b06ad8596c16b61e2705938aa86514217929950ca2843f2522a18b2e87d2c2ed609dd053e8e28612fa16f89450c7a5418a608730fd98374a5e43250106634dc862ce60b1a9390c37ac19453b21941087ee25643167305a54cc8618320a1914904f4863d3a09a89690c30043cba1fe9040c8a486148231218b1e884863eb608db05634b88615e216a09b10c32543d91262184ee8e88614e6176a9510c2e4c64430c451110c2c6c784316730f654b08618f60d389a10c596c18f5242185dc8328c50430b4b1810c59cc17d5202186518ff063e7a0b9297e0c29cc1a3537c18f31827724f830d890f4a834ec15f61ec9064a87fe25b830df10b444d7063e8e25c18b2d830ea738309dd05e18228c2df23ec186f58bb0614e61f4a9b60c596c1a7526c18b448eb0615e21ec89560ce5042cb932c186828208c2df13cc18f9e82c8a598317590b1e4d3063cba1e830541858f25183165d04ee835f41b2616930f9282d8a4e83234104514ed0614e62b4186f58228a66830823045148d062cba1ff50bfa85cd416fa09dc9ca0c228c19460dc30b21827727c831e59069c4b9062cb60a5a9b20c59741806090304ee4a90613120853060e82172788316890f4487bc418e21ec89c20c597411460ca31bc0822f45f030dc304ee4de0617ea08cd042e4ee06131208530ba987d4c2e913d8184c487d7c123e174892c0c7a543c4a0da505d2835bc1b9e1f030674820e24d031e5d0b418320c2c7932818b1682d0c19453c818f168220c17e9348184c48339c2c2e17489440c78ec2eb61e7a9040c797418760a3b0b2d8256c3e8e0adb0b1e831d42f813d01852087b241ab6250185ad85cea7203080104c48227c2cbe1fdf19004b8063cba0c5305c18210c2cf20aae9900c36042e921e731600c25cc3e15340184008262418e60b0b06c087e7c2e91) (ReplayFast.packedGroup 6 0x387504018a5e248eb364118da4e1d618021e59069c831ec12f6165b046d82bec3e0e0c05045085832476b16510fa8829bc3cb20c05069c8d08415f531b5910a830c43fa216510fa885d4414de30b505078e0e418e62cb58f39829cc12e60deb0b4d8dd92616b1e95109a825542eaa0ba506d28f2a4145e0afb06308596c72020bdb06dd87dec13923bc50628484d613120d891a1a837ac14e60c7305858b4e42e920a2f04e48b752686b0d890b2e8228c6eca0ca306e185a6c13ba09730f21879cc155e2d390428828bc5bab1e5913e0830142cb616fb0f7d831ec12b60b5b069c82cec1bb6080d171087b2245ab1e95146a8f554442a0c311e0287f4251ab1e950bb5833ac14e6177304f982dcc18621fd1169c87d4464093d558f4a8597444a20a2f0642829bc3ea208230fe8827cc3fe60a730bb982aac3f56081b0586837343e461e7d049e8277250ab0c0117328fc542c821f9106e08b144155e249505078da5410062251051782ce418f61e7b0b2d85d6c1a761e3b1eb24da5610023da5110a830c43fa23d050410829cc11e60ce0924acd904442a0c311e828869470713f1586008290414b61e5b06ad8596c12b60b5b05ed830ec18f616fb0b9d8f594141e33e505578314413923be51b208a0541862221584f987fcc14e61773120ac326c10363764940ac21847a0a09a11c80829cc2ea209f30fe84ef964f62086116284cf961b121e95042887b24125231e50fa88cb14795131e584c487f4413e60df30ff9829cc2ce61773058585dac1936168b040d85d246eca08031128828bc167217e910bc4dd962cba085304518328c1b8617c3105c4f5961b121e9514b2895963d920c6911304a5961b121e950534830a43d112e65860087a5412aa1755156c8283c174a0da5051787c0c7b4a0a41052d8796c2cb6095b06dd87dec2df60b191e548b80474321fd09ed2c59043f222c5105578e5c45a723d0510d2c79cc14e6097306f585a6c6ba13aa58f4a8a7245772091113628789415aa09550baa8b494141e1fa90bab8ab642cd60d6b0539835cc18e617f31c1c830c25a4b0c010f4a82e943d4a0da50bd2828bc2fde08ef0f8189b441b6a1fed1f628596c14b61fbb057d8af1417020cf5050682c1c12b60bbb047d8a814778b0b190b3c4af1618020a41056c87e44100a0aaf053785d94182a08991968859527d8b1e2306838271c44b126c59e7c8283c4da222c49962c325414dd22c58600836243d2a17ed112282abc3f2208511aa2831a43d920d3b0b9d8596c16b60d0706ad8e51414812d45853987eaa6a8b244514a28e51619ea344494a2c30041b120a41052d8356c2cb60b5b061d85cec648b2ee10b4448916157230f915c285d5a688b0db505064911618020d89068385c1c2cb6175b052d834ec3c7626c105204ae161b121e9518c28c41410520c69062887b246d820bda98c2c59045d0a368518fc4ba1647f23685840188214145e2d391942c31cc3ce60b730539825cc2ee60deb0b4d833ac6ba12085840087b6458a23d050539823cc13e60ce1041087f427a0b080106398326c1b0235d104108bce2620b0db50ff68a81412b60a3b05838a01414192a059b3c83622640b0a6f0642828ba780b1f51053783214145e35b9169c4a01618020d890b4487a2419420c2905208314414b6165b05ed48fe618020bb504e0824343d1239f98b838a7e62eb61e3a98fcc36243d2a0829063487b241a76165b05ed8341c45620c509e7cc7ea45ef22ad906b5835cc2fe63ad0987cc5d5c186227b111f44bde62eae3839063982dcc14e6177304f9859ac1bd60ceb0fe88d90452f308a318bcc5b3410b92179847787d942d621fc89b3cc5f6c3d0e0c510b148213264f30cf50520489e62cd60d6b0539835cc2ed60c9b0ff58a7a260f30c9d044e85d2411a60c8b0bb98266a777330e104004aee64da22b991bac8df627b732c0104754b6e63ea21fd09adcc7a542cba08530639879cc16e60a7304b985dcc1bd6169b0675889446ba20ca3045182abc110a0a6f145cc2f0c3f8620b984ee8290c11a52f398fe88206c4e7317730ff94ece61312085305858326c4ae21748969cc20041b420c6106c04e4e62d0e1e8705c38596c12b608db052d834ec14760cfb15348a52244730a4d048687a1c12b60b06921cceb041481383984008218413420d80901cc31cc7fb30a7317ecc59ac14b937d98400836d4149a16870f438596c12b60a5b069d828ec160e32d905078ab642eae166b04308268414e62c10956cc27b414b932d986c487a543fda0a0d146c8936618d20a690f644a366180216890f44832844bc12f598459859526eb31e950f1182b542eaa0db5052687a1c170e095b046d82c1c1b8e0cfb04bc85d5c155e3c59050782e942f4a1fed112cc360c12193c5984008218413420d810639879cc16e60a7304b985dcc1bd6169b06758a7a257333d1919584ce661be20cf506b64f66612b60a3a96ccc5f4c1a6608d292ccc23ec7333095b053d4a66618020b250f9285fbc11de17e90f3c87dec11f6165b04ad8296c14f60a4106ac878e27133166b053985dac44a228889f8cc25cc12152f198b35835ac4e330a7306b985dac19361feb1ae84f4662d0e1e8705c38596c12b608db052d834ec15f60a3b067d890642ead3a1984f987fcc14e617730bb58326c103636b0920cccba4155e27b115f488fa410620c31058887c441aa2390095f4c8fa467d31751041848fa613e61ff3053985dcc1936081b14f4cd9046ba131e985da8306412e217c09774c300416720d39060c8aba61ab20a409974ca52411d237a905078a9a4145e0ca504c487a5468522251041c8ec243f160c4b0418830c414e609730b288ca2416160a2b0ba485f241a22165516988205414de088505024a9a618020d890f4a82a143fd20ba504bc8b444148208d50f6482bc43fda16889bd4c30041b121e951b14828bc150a17e90ff4825e45a2208ef052082d943caa1ec90b9287f04125224a90539827cc10623ca98b28828143ea20a6e9254c20041312)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0f2585aac2e720b0d1c8187d4416ad37638b818e58a4ec7225115f08b4e256c72d8304184cd8e2cba0b95181882c2c2e16226304454e58e2cba3bc31031821a4172a303105cb82c2c2e16088b04118898e14e6167306b9837ac1196094b1bbe85ce47141206384008262471460b9706a885d446c8209030bb5823ac19d60a7304b985dcc13e60a8b0b3587bac1bd61f0b05b985d245fea0d8118bc830c43e4609411be185d0a7147098906c487a5410461f5104688d9041206176b0475829cc12e6082b0b3587bac1bd61f0b0f9185d242e8609c90b7287b2410ba373d052e87c74152e08ed0549831a42caa1ef1040a85a2413520c3b0b2d87aea6f8716e50fe449f0e64f2160c9de1ce70c6c812bc3862987d1c198e165b05ad8789c164e3a429ce1c2004131208530bb587dac11d60ceb0539859cc12e617730579827cc2cd60d9b046587cac10d61f0b0f2585aac2d360b73181885ce4161a390305cb820c43fa21e4105c8836042f920a21052e821741b9a089d10068234a748728a106e987f8c2f2522438f2e834ec2e762ffd0b2d82d6c18f60cc7059c834e410322cc09bc1c21a46b060deb0539831cc16162d3916c1cbfd4186135839bb28326c14e6166b14bc4c60e2cb61e5916104fa0e102617929741c208c11460deb05398592c3e96172b055587eac2e720b0d1c814e20e2cba3e7d0f9182a341b860b3d04ee4dc0e1bd60a7314364ec0e163a1e329581c7c7410b933038400859743f92098d055682af460b9390384008840c2cb931039c8883172420708230f7c8373419fa0b2106ba4e80e10320b389501c59ac10b932038ff58880e1ae60d6b042e4b00e2fc61e929a01cff042e8524038b2c878e27007364105c9821546ec92003844e8234a7ffb0c9d062e4bff618020d3b0b9d8596c16b60c7b06ad8b8f27bfb0ba90bd487ea468020a730479822ac2ec20df49f7ecc0c418b92efd8f99831726dfb1643127e49bf61bd61feb0539835cc16160d6b167ecc0c414b934fd9d1e834ea49fb0d0306514e3f614aa30311fbe8228a41fb0a730f054fdf675c20b0a97becd98418b9377d8b2e8295460621f23045187c2c127a09730475827724afb1e5d1690858f4167234210fa34f9f62cd60deb042e85d343e453a7d8b2e8214c3e4617c306e18234c13ba0d3d06194e1f610a6164b0fa58326c2e7208d30fe185be24f7b165d0b35879ac14e616730bb5836ac13ba16430f464e6f616720d3904ac8b482437b3641048185dac14e6092b04d5859ac151a0a5d067687ad2597b0a5b06ad87d6c2cb60b5b046d8789c164e0ac7159e4dcf66c8209ed1d9ecff642ed52b3d8f2e8314c434228a1040987f8c3f26163d0bb18374a627b169b109ec25cc11d63640971ececc41481363d8520858642c793a3d8b2d8789a547b1e95064282a14125d3c3d9c1e8795a587b1e9505d285a942ded383d85f082a5a507b1eb50656830ca407b259914a44ff762cba0a030681827742ed608eb0539825cc2cd60deb0b4d8a77412462b5c94eecda7410a531dd8400835445fea0d810530830c24dbb0801061887f241812094106704f37610a6085d064e85d343d1a09ab05d5829cc1ae60b0b064d87e6c463a08d295aec59741a0609dd0bb5829cc13560a5d0f7a8a57610ba174d0546485761312085305858326c11a6085d064e85d342e920a8d0be482eac18660d730fcd4a1762cfa0ab2982ec2b043d69205d97ce837aa7f3b166b17cec29cc2ed6364093cec20042cba0a030681827742ed60ceb053985dcc13e60b730fe8820c43c822e9d85d0836026d3b1f2304a18ea7611a62a9d844e82172653b09890b2e832742e9a17490f85825cc11d609dd059e82a327e3b094304694bc76179a2d4506f549c7615ca0bb89d8ec5f246a392b1d840d89ce41061231d84c485d242dca351d9006829724a3b0801110a8dfb43f822a1d0fe8820c43c820d81165a8a1b2543b16510fa888ed414de1e59060282bec2df6165b04ad830ec2d0e0b3b14e64dfb665da1fd106a887d442ea20a6f12f6829cc1bd6297892f6c20041802098906c487a5418e60b0b06c085d242c8209c91e7a4cbb671da297906f5829cc18e60b0b17fa4e3b610020c010b2e820c43c823cad05208a1b414e60deb04518dd9419460dc30b4d8277412e61e430f3982abc70721fe90507879e472721f7b047d8596c12b60d3b051d829ec539a0b389436c20041312165d0429831cc16160aab0fd58326c1b020b0d1bb282884139a0beb06e682274193a167306e18234c2e920b9b04ee85b9414860c6306194f2b61002098906c487a5414b60d5b0b2d82d6c18760c7b0b4385cec539a0b39069c823a4445a0a73063982c2c15561fab1c1c83604161a0a0f051082734193a174904e489592445b09890b2e82bcc2d960deb04518328c10460dc30537827742cb21e430f9e85fbc155e0b910bf4837242f9208ef049282512539b0d890f4a830343c9a0a5d04f68283c2e3a25649566c200418020989042985dac3ed608eb0675829cc2ce609730bb9827cc131616cb0495837ac1b36086b0f858792c2d56169b05b982c34157e0aff15fa8bfd410623839169c87904141e0a2f06c087f0414420dcd04e68208c2f860c9d0f9c8234c2e921f3f0b7287c441b920a5d055788034194617d3052185ad413d20db5045f8dc34101a0cbf047f82dfc12fe167f063f8f83414822999052d825142cb608ef0fbd85fa45291370d8f5f87ffc2ffe0dff04ff87bfc2dfe0cff0fbf82dfc12fe167f063f8c8347c1b16710ff4834fc2e7e09bf0fdf82efa641b0c0105208a66414b609450b2d823bc18f617e9059c480361246089306194bfd61002098906a885d444b912bf58600826241b121e951628830c43fa21641063087d442ea20a2f053785d241392317904518200c476a3cf585208796c1ab6095b05ad85bec2e7636211e544fdd618021e9504888363445aa28550fe082e0448ea176b0675829cc2ee609f306f582dcc18621fd1169c8e0e43ea20a2f0507829bc174a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b07840082a3411821e8c9e83c20041312085316038b9cc10ca0c65069b859541b020975150387c4c15f92a078400830843c420831042b4b01e1002098904298254c4f961e3104988269c3dae0b37045b85edc18ee1e770b8085e242d6e29fb0bca8324c186529fb86768dbea63f7080104c487f8418221e8c9b7dc597413da0cd71c6d8d36c17a609431e6d8dfcc44160ca31570888541bd60beb0bf587fac14e6167304b9835cc1716164b0fa585f2c2e561fab0b758786c2de60d2b06d582bac17360cf30b8d858ac12263abb04ae8370c3d6a098d054682d343e9a3dbb057e82f6416260ce10619820c415ca09909eddc597410a608fd0f4987f4c2caa31eb0670820c4132224210bbc87ce275771e9506298c3ac1aea1e3d0631826f43d260c33069a87b8c2fc609950572837143fae17390f8c89b6c10b20c370f6c820e4110a1ea10fb08fb6c5db61ec315ed8e58411ea3fdb0b2d87f6c15f61e47069387db41ba61ef106f882a5440770dd10b024ff6e3c460d9d068387e1c165a0a0c95edc788c1b3a25db0b2d8341c3f0e259092edc79743e8e1ec70b1e823d43ff93edb954587f425db70c8d0be8837324db7082304fc87d343ea209910f464f36e1806090318754d36e10a628b317394e36e10a6355b05a18590c12862e7304698326c2d360a7304b98262c11d6225104f44d56e2cba0853144d8996c5ce608d30b9e8326c14e62f6a932dc59746b36095d06e18bdac3e460a7305f585bac2ce60d8b0695836ac17361eb5054682d3418060afd0589830cc11ca0ae505f44d66e2cba30eb0b9e85af419462ae106f582fac2fd60a730b39825cc3c360b9b0b8d830cc132a1e9306e285f8a5137165d1f758c86c61d6173d0b5e87af46fe60ca3110a82fac2ce616f306c5836ac1736098d0546830cc3e9a08e50572826443dd209d904184c86e2cba085304ae8370c12fa08fd17b587c8c14e60beb0bf587fac2f96167304b9835cc1b16171b0b1587a4c3fa616630b2a837a463d71e99054c82c527dd7165d04298b9cc11a6097d064d85a6c14e6097304d5837ac11d609dd049e8e20a61d7165d13108bdaa7ed70a850feb4bdae125609ab06f587ad440552b6b84008597414ba08ed13e58200c4b66096906b482da41a021f010bae827b413121e95042982ddc3e0616ed067685c4c11260a93048787e3c174a0be1042e82274193a32ab053982c2c1936174904698250c2dca0c3305cd85e6c3f36167304b9835cc17d60b2b05d58b0aa655709890415824ac13560deb0f5a8d0ac1536099b0b3985dcc2c1608cb06e587f2c19161f710ba485f1462560b15041187be43ea216969895c59546c561f650f388323a6c5732c105e287c3c151e322b85f88bf2c51020a889615c7ad468570853042e8227411a609431015ca5743e453fcb8f3d82ce25f971e9506428b4ca4f9708010b2e8882c43962ff30f34825a41ad20b69068087c042eba2c4a90e5c78942f2a2ff3040087a542cba16690f348219c13ae0b8f06a785d3c2dda09ed065282c943e4a1f8f05bb8243c151e0c8f0f3882f8417e20a89061d878ec2cb6175b052d87d1c3cf634c1177482a14161e20910b4b4c92e2f860ab29125c2c2c77e6310a9625c262410a60bd91f858294c12860ca3042e837ac17d61feb064e829cc2ce60d73050582c2c3e9609cb0be5834ac1b560b9b0b1585d242dca0c3319458595255171f4d0f464ca2e2dda09ed067682c4c3d6a1f710be28a574151a24d3058a4fc2e10a616ed04f68aa7411a60c9b0539823cc13e60deb06708228c10ba16cd19054c42e10a60b0b0645829cc2ee60deb04cd8aeca541708910b4b4c82e106216969105c214c3f160c4b0539825cc193617eb04518328c2f863f1c97f9cd84467e537f38bb58c1cc77e70a7304a189c8267e7080104c48aa745ce609430651821741bd60beb0ff58327414e6167306b982c2c2f96176b0b7585a2c1a560dab05cd858ac2e9216e506198c5cc1b0239731ab98370c12ea0b13057e8366417320b149ab9c597418c609dc9cb9c324c2ca929738fcc85c8262e70a9104c682cd466052e7384298c1cc11a62ac11d708326a64e717c3044e858541bc608a30559837ac14e6085a9839c214c2ed608eb0539825cc1bd6169b15d9cd8c4114533b38400820e417b20c211ad9c79841b0125b39fee8e6ce686617c30491820046c82176b0539826ac79ba3e7d14ae8230443793cb386008362416621731054482b5a5167313d04694c2ce3cba0c3b0f1d8596c2eb61f470f3d858f412b20d389199c5d6c3c7616889699c59641a7135338b4885ee24a671e5d069d85cec1176165b05ad8236c3c4e0cc70b938f34a546717b306e94c8ce3d2a0a8506cb4f0ce16722599053c4d0ce71a636409219c597410a636410bb5823ac14e609730495826ac2cd60d9b0b4d8a74c71a617c306e18248c63a539d3865687ad253a71f030fe74c74e11a6085d14ae829747cfa329d059e87a342dca0a91141e4f34e2c7a2cd394508fa0a69a7215d1e6e4934e3e9a1ef89c69c5dac11d60a7304b9837ac2d3629dc9ba9c84f43e1527538fc88c9e276a7165b0f234ad4e6c82176b0475829cc12e608f304f982a2c2cd61eeb06f585aac161a32530be18d64a74a709191529c23d42c7932538fb5823ac19d6167304b985dcc10d61f0b05b98e24a40a7225113b185dac11d60ceb0539825cc2ee609f30f8582dcc56c53593842985dac11d60a7304b982bcc13e6166b06cd85a6c11a6317904008262410621fd10f208ec741721389384008262410a61f23048185d0c1066085d052e8dcf4193a17491b09820c43fa20dcd05108790419c131138fc885f041b5a1e4c9709c5d246c270d5117fa89b7274271e5d0b1e895f463061f469e09c2f343d9a34138490835d2482731dd13ce4e04e6dc6376306d78208c66c63be31b204df8e1a060a0304ee4ef8e3ed608eb0b39825cc11961f2b04358792c2d56173905868315c3ea2279d1c814db8e18de17031b2087dac11d6167304b98232c3e56) (ReplayFast.packedGroup 6 0x989042987f4c14c616630b2a85ec45d3d3e9f86928987a5d3f0b290f044da7e13120853178f8219418ca1f670552859544bde162b0539835cc2ed61feb1f8fcd90419452f1f938f8aabc56d5271f8400826243fc20c11108f8ab627a3f08530fd58326c11a617c3044e82f32623f3ec104fc4847e2cba3c9704ae89ef26c3f33ef156c4987e100209890b2e825a416d2168f052785d24142a177106e24a07e183e0b0104408cfbc6d8e085d04d58327457df0a731a004cfbe3cd6167306d58db1a5bdf314711288e1824bdf082b0b358c51c54822b6a90f7c597410a616a30f518e9ba4ddf0c010f4a87974190a0b39069c825643cb2363c9277c2bb43d6226b10b56879ac2ce60a6a97b7c58346edf1fb5052049dbe1b120d3b0fdd8201c3c8e1ec90bf8858943eda08f5067a8336262df0dfb04038261410492e6f8600837843dc20a409d37c27b4154a09931137c5c6c78df097304b58297268df0c01061d878ec6166165b0bad85ed414b61e7b0b838583416720cf50b0c829027b5f1f0306528328c7aa21e929cd7c296c1ab6165b05ad830ec2e7624e11357c362449b21e949557cf25c12062e909157c800c10a53caf8b88830c2595f27cf04294d2be3f560c9b1b1887b32515f1e950f2e8c4bc18d21ef118e785a2411c61f63061d824ec5786165b046d858f41a4e092716694c4be1b121e950f2e8e0bc11c61f6312998af0c3d92163d0534831c4102620110f444e0be1b121e9518e78375414d226f697e7c24942eca165493e7c59ac1ad60a7306b98326c3fd6341696e7ced3c2dda1703052e8d444194531cf957b8b704499d3ecf910185fca5d9f098906f587fac14e60d730585835ac4aa13ccf8b4c83264162934cf847285952499f0c01165e8abdc6bc130cf97a78f25c56d53f4f9a2b87a325e9f0d031ba7cba4456d5274f9f208e6f2769f080104c48597410a63f0f04c0879a41ad217a70b6b85a3c149e0b4f068087c042eba2b6b0b35879ac12d60d6b0539859cc12e60d730585831ac193616f3060582d2c1a560dab053582e6c19e617f30ff58328c3e4617c3046987c0c19c2368f138e8923a6d1f098d0f5a8298c19da0c330b728239413621f2d0b564923e511e2a0b0ba44a23e13120b8919f4826427e1f1e9511f38200c58ae280f1687837dc461f0ba50f818373a5a1f1e950f818843c6c1e160f05d2858ba421f1e9506d382e9414cd360f8f4a8f03c174a082f0f6782f5c48653c0f866b87bdc101e25b304818f25a501f165d04298bb5c15ba0aa30b5187a8c2ea61f53068b85c5c2cee09770fa785a7c1abe163f049f8357415be160f0f818e3da4def1f931a7e87b2255ef0c3b049d8596c11b60d2704938ca8249ef2d3904184e3de2c5e0be10f4a8e6dc2cd61e6b04b5835ac14e6167304b9835cc2c960b4b0695836ac2e361feb04c987c8c11da0ced0411859bc3e720c851fdb85abc70ee1eb504c6832443ead3877840085a446a6616c104c64fede3d2a22431adb831c414d21e890f1d8c2cc2eb608191fe54d6de1b123d370f4a4e6de13120d890f4a8217414ba0c9d0476833b47fae1f23041185d342cde0c85161b826ac2f560a730bb982c2c2c96174b0ba487ce4139221370b578890c7a6f2e370f64837c43cb20cf50568831a468212137867287a443f712e3786c487a54448639bd0f64879ec18d21ef111994b0de13122b070f468bdac14e60b0b18e385d227faf098906f582fac10360a730b3985dcc16160d2b06d587fcc2e9221d705488fb6c3ead21d78f5a8c71c13192ed786018240c51ae3c97052e833b445af165d180b8277461d6176b120b8ac1a51af08010b2e87f542dce1f37060f87e7c6d8e09ab06d5829cc2ce61e6b05f58217414ba1f23044e8224c69a53e579ecc87fea5caf282704004d95e1b4e0be105334e95e19ae0be105eb4c95e3e0e08db04bd4f15e17c20996962bc789448ad34579ac882faa48af0853194b859cc1b561f6b18fd8db1c6c8217530fa9859dc15be160f0ff682a4c194a0b250f9289bf42c5e1fef067787c8c17c21e7104118c8ac2cdd32978f3582a4c14b93c978b2e859ac1ad60a7306b985dac3fd62be6904bc214c1bd60beb0539859cc19360b9b06198234a462f29170546836ac2ce61e6b15208e6ca522f085306868f9f44b660a730f35835ac1936167306b982e6c3fd60c331a0bcd8c43e45241785398f9f2702f0deb16a283732602f165d04d5836ac14e616730bb582fac57cf09dd06e187c8a47cf08010b2e8328c1bd60beb0bf587fac10360a730b39825cc1ae61773063987dcc14160b0b05c58592c3e96176b0b758326c1816168b0695836ac14d60aeb05cd833cc2e36162b06b587fcc5482085d052e87c74113a0c9d04768c7ec630e3e471b638909c3c4a0d950bca8fc9c19ce0d370b9b8263c143e089f064f82a7c123e1ef706c0827743f821e3d060087974194a0b250f9287b3c2dde096f05f082fc43ce20a89061d878ec2cb6175b052d87d1c2e0e0a411a60858f43f6a20a7847a858327e4f08010b2e822b4194a0c93059287c9418662e730b3b8357477020d8105d8823c43d6a1fc91e588a574151a08910b9c82d343e9a0ae104fc8a5ca684f16771dc04909e628e20271e634a09e10420a2106e64809e100209890b2e8214c438e39c704698adac13ba16310698822d41ac61eac9ce3c59dc770231c7844887d5a438f165d04298e11c658d36c78400859743faa0c3505464cb1e10022f4704c44f31e100209890b2e87a34131a0c35067687ad41aba2f4793e5878c4126209a70f6b82cdc116e17b7063b879dc2e0217891b7d85ada628f098911238214a7c8f080104c48214c12020b0118238b11c448f0865063285952588f165d042989f2c708f16a30f5187a4a608f080104c485e54670e1749054887f241582098c99c3c20042cba0c9f04ee832d4131a1f410649826f2630f080104c48597410a61f5d046e8370c7a0e0a01048089f2c10ca0c650b3285954560e0b4d0fa6827e43e260afd0592832942f31)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97306b9831cc16160aab0625832ac2c560b0d041c87f648c220ba90bd48f604d6c25c11246051846100231473e60948448bc240e12460548461002165d067e8266487c15c1186f585fac14e6097306398312c19566960bc08c214c194608a33a109c0463e66085ca808c7f54106a0c1f04cf8f20411560cab0539825cc16160bf304b585fac606208a3042e85b3410620a56a1f0c36043cae16c11e405b7862cba1f8b06f5957863fb2177d04515178610a60a5304a991b8419460deb0bf5829cc12e60c730bb58786c1896171b041c95d043fb146e18b2e8214c1486083304ee85dac3ed608eb0675829cc2ce609730bb982a2c3f16082b0fe587c2c16e608390fec8c0c4a1c346c10b2a583861b8608a2a070c5ba41b021e211e8f5bd8610a66f0128b085d0c628e09c30f7596d86e28208d2b5b0c20042cba0deb0bf5829cc12e60c7305858312c19563d8119d987f6419fa099922508f202d2c333b3273087f62e2c31f9f2d30545862cba09dd246085dac19460a733910539861002165d0b7487af455a20d80bd30cbc7411455a61a5309b18454814a6184348355ae4c30989042993184183a1f9f0fce9b186f4420d56a630c597497420c1f05ae96184f0c30869052b56186a0c20a5d2430c79acee020d6aa830c214c14ba26fd04b58328c12e617d30b8d82e4aaf4328af13408331cb0820b5b0b9d89aba9743085324d08254c9b427aa0a1d0c9bf419457da18539976862ed60c9b1bb253686606226fd2ad0c7c2c191609730bb99668611d6099b1bb25268610a672a13d508e3f460620b0b0645829cc2ee6166b04cd8234c3e661f9cbd50cff642ed60c9b137e8dd92e543098904298219418ca54a12e50c5954d9431e2b0bb982dac14b954a184348215ac94308cd04fa512862d820d80bc50d6a04100158a18400859743faa0835060f827d411560cab0539825cc1616096b167e55c862cba1eeb06f58346c68060ca2b590c26d413e94b21842987ccc166608a31ea88364afa431e9504f2836943c320d44ba90c597410a616a30f51835742ca63daf0f8185d0c3d26372104f550486b88239f90506578863d2a1e5d0629970843c0a08850421822e2f443166b31108e262d44309f31d108ec22e4431eeb0ba15488678de0caab110c29cc18e62d38be10c596c3ef55c218fdd82bec15b21604ba10c5974197a0a43041c9750414e61f8ab410c20041312165d0429879a416d20b4f06809f90410721f8b04258312c14e6167304b982c2c193616f3060585a2c3d960bf304b58234c14ba085d0be98350c19520c450ba4827b462f2083106768364483830bb10fe45fb062cba343104295bb06121236bf062e5db0613e60a730fd5827328d83080104c482174195217491e678360419821f410fe45f30610020c31041887d04d30174c18b448e78413e20a40a260c20042cba1e691c4c82172918308010b2e837ac2fd60a7304b985dac189609dd0f34820e2ae8308010b2e827742dd216bd06c085a64580573418429828ac2fd6165504198328aba83165d042985dac193608d318a38b7bc14560cbd04b98312c1071714185398326aa283094306518d15c6d8d7e4184008597410a61e690b478293c10721f8b0625829cc12e60c9b0bf58fc741945624184008302c3d964980ae20c30041b121e890b44859c418e21ef106f88f402b0830c0106c487d1c198e0ac70b2d82d6c11b60c3b0b9d87d6c3d1216890f78837c4a7021ec8adc0c2bc42da209a8a5c0c300447c20d88a9c0c7ec414816381858587c2c14e6097304f9879cccb0175818451823342fe965818400830c410620d5119b85a6063c420d80a4c0c3114148a0cc106d858606100209891e57820c411521e51042e836042cd60a7306395ea061152085cad40c7e846b656a8184f9837ac106216cd045158a0610020d4104f45f206188a0a450660827a299032d390fab5d20610022d39127b8f2bc5f217881840087f641a820bd8a440c20041b020be92180582062fd22402a040c29cc3dd60deb3d805bc061856162b3b80c59cc1ae609eb0ff59ec062e860ca2ad80c27b462060992a580c22e410097301869083602a6030891061858c062d420a40a180cc44410017d0191df82ea42f5208690fca9a80419460deb053982c2ce2020d171a135c40610027e01064082a0469fd7e01bb0085b5c2d1e0a4f18185d806100234ff0f9b8307c160208811a005a80610ae08010b2e8214c7dfe09810f34835a42f4e16d7052782d3c1a02175d181882c2c19160a730bb982bcc1a96092b04d5859ac1bd60d9b04cd82ee43e4609910be18234c18661e8d04c685d343f3a1ef51ce94fbfe10022cff0b7387cdc160208811a00829cc135636c6967fc7d5c69ff085706ab89dfc19460beb0b39836ac63f63c7e9bbfc37c41481277f96bf8f1fa76ff08931b20830cc2ed60a7306cd4b5fe1002098904088304462fd297f85538f1fa62ff165d18fd826ac175630170539835cc1a7a3d1f0fcd830ca78ff089704c485d2416161f0b06458892c14e609730bb9837ac1b3608eb04cd8e9f2677f37e30b2e48efe1002098916e7887bc5e7e16810f40858c43c623cbe9f5fc78245d7f0a5d1b5fca444121526bf864d88abc10b92abf842e87c74113a36fa9e5fc27b4154a1e090f058242c14e609730bb585fac7e3d2f3f8400826242cba32df0fc482124189239df04c0834043e02175d15b5879ac12d60d6b1657859cc12e60d730b72834ac1b560b9b06798242c3fd60c330651827b4154a1f030b818298c3d6a098d06e48224411c20d089eefc58241a120d2506784977e2d6208449cefcd87c2cba2b6b18678f25c595e2e91059e834f42dca2316996fc20042cba24df0f6e85b9c503d24df84c48597410a63d5f050e8293c54822e910f358f25c2ce60b3d06d582a327abf080104c48597410a6369f0bd385a3c1a020cdd15b5859ac3cd6096b05b58b2bc14e6167304b985dcc14a60b0b04e58786c1816090b0b8d878ac2e923e9f04f682a945b3e3d9f8bf18264a5b3f) (ReplayFast.packedGroup 6 0x1ec90b9d82d6c1ab60a4106f882224196243a933d4c32742ea27848bdd4c24a43de243a9065882222e75309f30b35837accb5143a99a0087f242d16167306f9879ac17d665a994bc87f428b530c0106c48314c14b60d3b0f5d8349c14821ec906e9837c415a23d20a754c214c11a61743064d829cc3dd57aa984298328c1bd61feb0539835cc1936162b32548294c2c2a1655190187d94767164a984298234c11ca1663104b5a2a618021e5d35c490324175e7529067a823d4a652165b052d87d1c1482163d0b3882464ad9220810f7882222a6530c3b0fbd85a1c188e082705bc823a49e9175298f2e987248f920b7904749b8a42cb60c3b06dd8341c1112160d0b3885ef416316e298f2e8314c14b60d3b0f5d8221c3e8e0d270f86940a4111256c9051d878ec12b6175b0f4385c1c3c9a160d058e85ef41ba6163d0f4e8304c184646b0a814c30041b120cb10b38831c4d8920a410f6482b44560609a8a3e4c362418a61f7b047d833ec2cb6095b046d834ec110e1e470693828ec170e1f0d04448793418e20b1d04d687b241ba61e9d06b6587262e120df10f7895b242cb61f7b216482de2ad930d89069d8221c3d921f0d0b8e879343c520d870bad85aea85930d890f2e832ec1a0e160d0bde8e5842dfa0dfd28648256c16761ec93864c5c743c5150c9841d85bec407540c990a88208c3eca2ecf045153d2618020cf529a4822242ce20a410f2d8256c137609473aa454d263cba17090b3685eb43f5a0b1d26a4c7ef42dc5754986008362418a608890658859c418e20a4106ad82d6c2e760c87059387b243e1a1e4d058e826b41ba61e9d04d482db42ca21ee33124902047a3d624984728598c3d26222104a25b1263cd648610b39823942cc61ecb04a25e126139a085d1b3087eaa90931e5d044387d1c3e1a0a4d111c87a1c170e095b046d82c1c19f60a0d05bc823d451c16b89869682dd4141a0d0705838596c12b60d3b0f5d835ec11f61e8720c459626f51230313cc4c2c2c3e160c8b0539825cc2ee60deb2cd0506261b12097904a6832e42e3a1ec90b4e87bc413a209a8bd44c30041b12085332f882104166217310458829dc2f020cc92d8487a8471326a21064b97c24194608a3042e87ccce8426f6123709f684dbc15f0986f585fac14e6097306398312c10727cc10fec56c263cba0c53280482a2418760a3b0f1d8596c12b6175b0fed87eec1af60afb0f2387d1c1a4e08fb052385c1c178e17ad0fd682c741ba66409069682e342f1a0dd1064b9e88410ba1f1d06b682db411ea0bb304d98584c15b2163d2f1087ef419722948b204c79743c460a0d0486827f44d020bbd06c1540263d2a1e5d056a85b542eaa17a506d28222414761e3b04ad85d6c11f60a47061385c1c2f5a1fad058e85b8c177a1fbd0461824342f1a0b78b2f8dc4c414e608f305798202c15161f8b0b65820ac2cd61eeb06f58346c194608a3062187b0c8a621ea132989964410020c010f4a859743cba17572438955442e860a9b0b4d87a6c12ba1e3d065e87cf42ce6097306b982f6486021f2b0435879cc3d561f1906c082c342c8209413238999c416aa09d51357834ec1676173b0b2d8256c16b60d070b7d8251c1ab60cc70520858f415ea160d041187bf4172e16050b2887c841aea1f6d0f8e82732cce32a030600879743e3a1e932c20971043dc6163d061d823d42cb60a5b0f23829041be21f6cb238c7a543d4a0da50fcb91e442f2d48718600826241b121e95042982f4c148608330be9821742caa1f1d040a832a4d5620ad50b6a87b542eaa1ea506d287e5c2f2e1e930f7187b14158a788105ec829143ec208e90658836c43f8209c923588596c18761f7b044482de43de21f911e8051ac618a60d2704538a8cad56308010600826242cba0dc304ee823ac19d609730bb987c2c16e617492f28823a41a820d910fb087f243f820cb12d9887a2418760a3b0b2d8256c14b60adb052087e442f815b31860087a5411aa09d51357834ec2e76165b05ad87dec1ab652d0ba98c7e44148155319b6089abaca6365910f4b514c62cba6de1041c91784197a5160b898c31cc3de617cb055587eac2ed60c9b05869e0c471326a212d188de0c49ed5a31a1689178410ba423104b9988c62fd63764a118c597418961fd90bbe8266419fa0a9906e68327419a17831842990b4414a6165d20188328c6da208a2a018c2fac2fd61feb0b39825cc1ae60d8b062585c6c2c560d6b042e859748ba22ecf0b7287a4c412e0a4304ee835f411fa2e5717b082f628ba30989042987f4c2caa0ca90b2e8598c18c6488104ee8c7acf1016ed18600879741a5a0a0d048685dd43eea163d052085ef43f222e10a968c29043f220b78a168c214c11a664d1045182274640574d185ba953461a5a0a0cb268c597410a609c3069987ccc13ba5f5104b98c80c19461f3d37a857d4612d6085cb7a8c5c6c3d254f5184298307c12a60b532a508c51c10566f01053997504a6a30c73169c8215a86a3429129489ea44194608a30b7691542aaa308532dc88234a8aa3091f34a89568460616951842992e4480a20a43041999144fb425e518400826242cba0a8b0fc5820ac2cd60bd921808595410ba177d06c0832a413ba09410f20823ac3f9209732a28c7c2c2e9164518b2e831cc16e60a730bb987e2c19d60bd90bbe8277280a308532ed0829ccb72208d30b4d825cc3ce67290a3c8c7a4c2d8a1644adc8c214cd7231f33150152e462cba0853065e9d6442e861eeb053985dac19363ed0bac8c214c2fa65190b2c8cb4e43ce60b7304b985dcc9323169b06758dd92a323165d2b48827741afa76910539831cce5217691868d87a4aad230ceb0bb982dcce5217a9186f5829cc18e678a13948cb4e43cad529184cf82d8414ad4291840085974a022165d04298e264d4426d1106518228cce22095d36f085df414e61fd90bb58326c1096167304f585d0c12a63764b388c59748bc25161065e820e43f160a7305859e044175217a90b768f602da230deb0bf587fac14e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc906185191610a61655045985ccc3e46174304c9822443f9216b10f5882d8ad88b6445156c5311678260800ba22c7c4419ca1fb8b222c59ac9f0a0a7306398e0e2d08b09e904a2521163ef21f38b822c27cc3fe60a730bb985dac48295f85858582fccab094f858400826242cd6096b06b5829cc12e60d7306398242c2fe60c3120c2834441b920d810b1082822eb0b0a2d052e556165b064184b2c2c200412120d090b109bee2d30b418504848fc6417e551859e2b98616787a1f76a0c2c24b410617e858b728800abd0b0a7315015ba1614ba166b06b5829cc1ae60c730bf996a1610620c31175f979e2e50b0d290f289bee42c11428586a69f402f90b3fd90585572161312166b04b5835ac14e6097306b98282c121617f30618837247bbd5085afdc83172c10b1f110688827a4de095f058b8187e3ade0b098906e485f243c89570599df85dac11d60ceb0539825cc2ee609f30f8582dcc48254305978c82972fa0b1e9504f285fa416894d059d9e8d902ea0b0d853e90554161a5a0b750f065141618020d890f4a828443c22166705b38799c150a17e904f28f0cadc0b17e705f08599aec0b16890f4487bc41be24b80bd02c349c164e17270b2d82d6c11b60c3b06ad822ecb80b0c0106c485a243d120a710438890e2880b3c3d1e2b85f3ab00b176b0475829cc12e6166b0f858fbf2800b165d053e8a172bff3165d049e85cf4177177f98b38831c4488967f986a1830ca8ff30ce50f88836e2b7f3080104c4859742d021e810b18878c413ba1e09107e85daa9bf370b90bf95d7e616761f3b04ad85d6c2df6177b25805a7e62de24b80a4fcc7a5418a60dd505aa89abc167608bb04ad8236c194e1727151959be618761e3b0b2d85d6c14b61e7b17745cbe63f860915055958be61a86271ca17cc597410a60ca304518290c2fa60a5d04ee825ac1afa09733f3c5a3e6d6f226fd04298328c11461643239c8270c11a60c9b0b4d829cc12e60c1b068d823ac51816b7984a190e8296f30801044e85f0c7a3e0ab30f668278c68256d7985f685fda9af317ed054b5d5e62cba08530bb58326c14ba35d10469825ac90c20d3304b987cf4fcf3171b0b49579e6100209890688837241b0216210b04519e614e608ab3ac0569e63fea08bd0651529e616fa17f4b93cc5fa41a895279a23c989e6b8f2085ca13cc5eb41b6a0db6ae3cdaa0414e60c73058585dac442a2b62a23cc59ac1ad60a7306b985dac19361feb1bb2581e61312089130c085d22bf7308a904185bee62e820d80a7dcca5e4106177b98b35825ac1ad60a7304b9835cc2ed60cab0ff589d02a7732d3931dcc31cc3ce60b730539825cc2ee60deb24c8556e62cb617fab2dcc2004131227b13b5c8d7441936169b04cd829cc12e6177304f9879cc191631b0bb5cc200413120deb040d829cc2ee60c730585889c2e573098906f587fac10360a7306b985dcc1616162b0ff98595418620a150f8885d22d1730a61174e522e63fd670b986b9835ac14b960b984298328c114636fd04a191ce41386573984699c5045fb147398b2e8214c13ba7ec10bb587ccc5ef953398400826241bd6081b053985dcc18e60b0b0ff9990e2ca731e5d05f08f2cc18760a3b0f1d8596c12b6175b0fa38291c3cf617070fd682ce41a72160d0fde85ff42c795a398f6c900e2d4730ca50f9285f5c2c6e0be10bf48f2cc7cae0d44b61cc370414a14c398b218250c7da154399fa78328ac8730c31281c820c2f073080104c489d8c49ee0c31281ccf2bc11222990a01cc223417da1f032bec5bf662ed60a7304f95df667b7209dcabecc20041b12165d39309c58486a216f506da93d44cb121fd5041a830d4196e178f0b2f82c0411020b5d046e822fc14ae086924ac87a8462920a5b0f2d8356c2cb6095b05ad832ec2d0e09bb0b9d8321c164e26af3fac830c4106209110b28977a43d921ef10f4a8314c1a9a1f510f8682ebc192a09a90f4e8374c19860b1d0f265fd6610a609f306f982fcc2fe61ff30539859cc12e60d730bb982e2c13d60c4b0b8d858ac10361fd906518228c2e8608330be98595419f20a590f6287a4a92b30c010f4a985a4d1320b5504ea831a44d5e0d3b059d85cec3e76165b04ad82d6c2eb60cdb061d85fec1a0e1687041d85bec180e09470ba38356c17f60cc705439bb443e1a6b99048887e44e7520a410539837c43f560a890658879c41ade71693dccc32742ea209ccb5ccc300418a60d9d334c82a242ce21e710520835bc130a0cf50b0690664133a0db3061285db43dde09ad3d548310c3c9941998f2e87db41ada1efd04d6858f411861e4cb34cc30043cba0b0906f882fc414820dd10f77836142f827d21048c835bc2c7a40c9047a82ebc2c1a16fd06fe85812d1330d890f4a8314caf4258412e20830ec14761e3b0b2d8256c2eb60a5b069d87aec1af608870f238289c1a4e0adb055d87a1c2e0e6ed10f8682afc983249192ef4928643d920b1d360c5246618020d890f4a879743f220851052087b2419ea0df10b4a87c543d52160d0fb687bf43c254a1986c487a5418a65de90f2687b2419866c198b4a8374a98330d893a74977a43d921ef10f2e8214c87d20a730b35837ac1a36085d06518228c3e3a089d27548208c17a617d305d787a4c8b521ee30b3887db474a617c0a1f4c7eac193675e8aef4c7a542fca0c7138645d7a61b121e5d04298314c3e921ef1397487c74113a09a904698594417a60dcd06e98208c175e45a90b3885f041232163d047a8304c3ed972e986298273410ba16512430826a417a61e9d06e95d3a618020d89048887e4410a20a410f64833d41be209292090832fc2f1a73a905398282c2c961f710b9c82cfc1b7e17bf043f85afc17fe09ff0f7f85bfc19fe177f06bf879fc14fe1f3f065c916a415a20bd304d492184560571699a0087d94875161698600836243d2a0ad50b6a87b5412aa17550bd287a941b4a1eef06b79eaa4188668a9048887e4410a23273206482ebc9d520bd30472916a42cb60c3b39d4829ccf752) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164304e192d52f2eb0853052e889e4ae425a652db0545d613120853373a82d242d1e6ed4b73ad60d4f9aa73b50652971d2cceb095b0f2d519d6640626311501569d6f3121748b53ac597451720852b93ac5d44e08a4184b13ac370c2cea1eccbe3ac79d41b015c7584c48e264c0ea2550ba3ac270c114554758be18228ac8eb0c011e8083622f0eb09ed05d3561d613da1ff6b43ac29cc12e6176b064d988c2c0eb0b0b0645829cc2ee60deb04cd8228cf86a0ca2b3dac27b42eed47b58f4a823544d5e0d452adc834eae76b0ca52e5a54ed63f160c4b0539825cc2ed60c9b0bf58d742eb6b0c0106c48797418761e3b0b2d85d6c14b60d3b0fa385c1c62921ec90b1e85bc4d14a0dfd0bfe823645edd46b58f2e8314c3e8e0d270b1e8284c1ba552b58b2e85d0c13ba3a210f75572d6713208ad04299a8d412e61e730625823ac2c36171b041c87f648a6a0ca306f582fac3fd60a730b39835cc161617cb064d85a2c2c56085d319a8294c2dca50e0b19ac597410a608d30599832cc2caa1f650f4985af416c54535840085974197a09dd36f085df413320a7304518360419360beb0fa0833042ce6168b231ac214c10ba7e850fe45a8d62fd6169b04518328cf86a0a733c1a5f0d610a61f8b36f0820e4c86a1f332260590d610a646e104695e0d62ed63764ac1ac20042cba1e6904b48293c2eba17d90fc58212c18960a730b39825cc16160c9b04f582fcc1456096b0bf58228cfbaa0ca2a1eac2e2484a97dd5842983294a3aa220b2cea85d0c14a616e534109cd02b3ab085306a1833945eb208d2a8eac26242e92169704c49ea0483096ed584a982d4c194a4cd4ab6ac266c2ee60c8b1ca85eb5610a25de8ad6ac34ec2e76165b05ad830ec1ab6314905445f35654820ca51c4c5b3564d5e6ee4a66ac5974628e082b0515858ac14e6097306b985dacba820c4b0ff59578413b97f55851d8256c148d6f55adb0859aa9eab26fd04515dd562cba096b06b5825cc1ae60cab0ff5969e296ab165d239c8277411463ae10bb55f55614e61f3315a05b5562cba0853056e85b74154616a30f518268c2ea61f530b8b859dc12ee1f4f0b4f8357c2c7e093f3e2a98e52acab6a81042e5995653f224e0a32ac200412160c4b06848242410721fd906609cc0284ab62a529b25f156194a64550f498346c14e60c732640591563eae4b9537ca82624ea421e9331c085c6c2e9209730f8882fcc18616f958f498346c2e360a7304b9831cc17e67480adcac29ccd5022a02a5cac32742ea23ecf20c258e563d2a162f3b728583c174a41950f5087d5c17c20adf0b7685a4c1a36171b0539825cc18e65f84a0cad4f9411da72952d4a89abc2e760b5b06638d3042dda0adead4ac5bb415be4a95ac208d302e52b54150f4a833b4b8825841061d828ec3c76165b04ad85d6c14b60d3b055d879ec4dde166f388a87d54150a1f570b578cd041bd617eb040d829cc12e61773058585c6c3fe61e930f92833bc3ce24d151dc087c445b714d1586c4824a416a21ec90fe88244419221e290b8e82f7ae22b0c0104c482ce41a7208e90f8c9af9419de1f250f498346c16360a730b398272c18161ecb062285914132a0bc906d882f142c822ae90ff7550563d2a09d51357834ec2e7622430b2d82d6c2d5e0c7b06ad8331c16720d3904749af9419de17650f928c8843d255be58f928a882d7cb0c011e3087972e7cb0c2106c054f9644de1692b1f2c2004168209b4bef2c30041b1234c10ff687d1c198e0ac70b2d82d6c11b60c3b0b9d87d6c4d5e1ec90b4487a2415e225e0b772dd30418014ee5b45c82002edcb0aa53bb298392cdcb20391c1c51b9613124ce50ba482c2c3e160a7304b9827cc3c161e732e72c30c4cb0a4184a672c262491ca0c5d3760835ac1a520d730bf99061291cb09890b94822a4d30960e58f4996c041a360a730585832747701776584c482e24c54a1f56a3b2cb5442ca97b65858e821b2b6cb08a505ec5ad963cba17570b1e5cd961b6a17dea9b2d85941a4a1f5726b25f59610321fe91a305b5963e060bd8a6b2c5a5c10a609ed156c859acb4ca0a73137e85dac1936373d20d25859610a6646506a995992bccb0c0106c482cc411624278ab32c27b4154a1697052e9699610a6166b04b5835ac14e6097306b985dac2e361feb1b208364c1a6608a2b232d2e943db21f570429827b4154a26fd2cd2820041a021f01052e859ac12d60a7304b98282c19e6090b06788238412114ba584008597443de0aa504f689bf4f34a1e6904b48243cab4b1f0305ec9169678de0c4abcd2c214cb34b2ad90b35829cc2ed60c9b1b209069685f208d2bf52c59ac1ad60a7306b985cac15561fab0ff5931143e460b43058652a961a720b5906ac8d8f2c54b0aa5379250a96442a1fd0be52c300418720d590fa2835c4148154a58fa18ec0ac94b0d89069d87aec13521ec8b452c36243d2a0d3b040387b243e2a1624bf92c27cc62f24184b792c20042cba6c450b34879a412d20d6905b48275c3d1e0b4f0ba787c042eba0cdd2292825841bb20c4b04b9825ac55b1452584879431413da26fd0f4a8214ce78a0a5d0b35879ac12d60b6b2e42829cc2ce609730bb987a842f960c9b05a582e6c2e361e2b046991fe42dca0b0f0b2a82a14f04a0ca32212c5f4c172578258f4a8200c12460c3304318598c10460c8f058a826942fd208c5059c95f1618f60a7b0b2d8256c1bf61ffb06c29f412e78b08a30f918200c14ba1e950429859ac3cd6096b05b59721414e6167304b985dcc3d421e1b064d82d2c3d96090b0b8d878ac11a647f90b7285f4c161e165506228264c150a0c8f0bf182714134a17e904f2823143c120b3906589931618f60a7b0b2d8256c1bf61ffb06c29c9e2a18b08530529827b49a8a4f45044e831729e8b1e6b04b5835ac16d6167304b9835cc2ee6168b05a5827ac1436171b0ff5878ac8ff24644a6a2c2624132a0bc9052e8fafc2cd60a7305058272c19e20de305e25851614ba096b06b5825cc1ae6090b0bf983424cc8b) (ReplayFast.packedGroup 6 0x98904299e3742eca08e51d9c829cc13e6080b04c585b2c3dd60deb296e82a743e6617490f9187c2c97da174304b98f2bce9b952dd84008214c11a67ec10b4d82c0412e674dd86d8827a415961e850b225e376ceba48dd05399b17291bb098904f9820ac2caa0ca90ba485c2c97da167320c287f2cc599675d84298294c196647651d9c5ad7610a61f653bce90574196616550415830ac1456162b0539859cc12e60d730bb585a2c1b161ecb067985fcc94ba3640a0aedb17414e608f304f982a2c131616cb252e9fb0476fe094306a18ad4a94bb080104c482c04110226dd06e487c44d0896c5d8400859743f56176b1b20820d4186a09e706e79c5341bee480d13579710468de0baf041187d441b99779dbece8a80c14e60ccb064d87a1410ba1e6b0b398362c3d960b9b2c4e5f676bd0a176b042d8d90413ce0dcf38a6837dc901a26af2e208d1bce5f20baea8cec20042cba0853218e98c74106a0c3506b787d94e13a0c5d0b35879ac16d60a730b3985dcc19961fab064d8362c3d960b9b0f1587a142caa589d045987b32b13b085304698598c9639709d84298bf6414e60ccb064d87a14e63a08d3052e8598c3cd6167306c587b2c17364b1db3fc94532e63b0853065997282c63b6d1d0b2e50c762cba4d1d06b79b476767a09dca68ec2004a83a721d2c02831746c82166b06b58279c1602088106e79c53414e60d7324068d0042fe64ce520c2837dc16a226af05d7910345f95721d84c490874aeda741ca10ec262411ca3b39053991d34e83b7c850ba455076100209892af692fb42e9274ed04729bfb476720a9d05399fb0411e64decb7f6c2004b00a0c5d1b20825ac1602088104b9833cc19c14bed840082c2c3e160a7304b9823cc11d6364126f6c2c0411020ce0aaf6c262410a6086104d094bb42e9234010b858322c14e616730bb98782c1056166b068d8582c1236099b062e90cb42caa0cb33eb68234aa5db74ed04729b5b41b9e36413f6082a74b00974ed8400826242cba576d2c02831746c82166b05b5820d4186a0a730bb987eac3c5616550f9482732aedb0989065482a742caa082b0515829cc12e61e1b1d9c85c6cfadb17e30b318264adadb098904ca85d9411ca416d1d9c85ca414e61e0b04c58782413d217852a96505b63d2a5805062e8d9042cd6096b0539825cc1716090b062c8e1f4175e17150b2c8bf2c18f6165b06fd8201c62de09850f7187f14b6020b710fc287822d0db080104c48597410a609810f34825a41ad20b690bd38219c2dae0a4f05a7834043e02175d066e8243c191e480d0b8187c943f1e602d31e6960b4a45a68ad062e859ac3cd60b6b0539859cc2ee60b0b0fa58326c10b61ecb0f1585d24c95a099504728234c955a54ad2d8052ab63d2a08530f71834cc2df21f0f0b8a859645f96342118b7552b61a26324ab256c214c2caa0c45068a98cb2d15b09890429954b42e920b0b0b858322c14e616730bb98782c2d96082b068d8582c1336432d0b2a831141966632d8b318234a865b085304728234c19e20b333a96d18b43c11552d84c48214c19521729054e9e8b411a63b39054d829cc2ce61e0b04158346c12361e090b2a85f8c8c5b1f8504c95e8b611ca16630b2a8311478420c2aa916c262416ee0ce11357823cc19e60a7304b982c2c3e96096b206685d22b05b098905c49149419c23c6f0679580b6180208ed04f682ddcdf9b26af2e208e6bcaf9b0bf10f1d85d6c3cf60d39059c8356416b2438d052058f3613126b4d05bb89abc839a1f65052e879ac1ad6167306b987b2c2fe6664504225c7363e2247f914a8830c2839b09890429973342eca42cd0b39837cc3f960c2b0f35906142caa0c5d0f94832ccc59b1f51058a50b3618161ecb19885733613127c850ba491d3414e61f4b2066879ac1ad6167306b985bcc2fe6288f06185033613120c5d0454832a415f217ed12708d1bc3e1d474d84c4827cc2cd65084b5a6c262499ca62a50ba482c2c2e160a730b398782c2c160cf1048455536dd0a46e4b2a6c200413121fe1068b830c4dfb23640b8a6c5c0c133d514dbe4082002c29b0a2d3726505361afa09dcbf26ceee48ca95e4d8fd49c432dc9b54a118a3945d410560a7329a851936c1c209dcbd26cd30442422e6eb526c79743c460d3b059d85cec2cb6095b05ad831ec138e0c0705fd8331c3c7209851a6085ef4104a1efd04c154136901a450d048f878b4951a1f1906ac85964135e0d0535c687bdc3f52650cb5c6c9abc10ae08693f469563412dd438d8600879742c320bc10b1e8d7043e11558d8b7685c0c3e4a31470415828ac14e609733cfa85c6c3cc60b92bf46c3004cdf274f5063d8596c14b60a410b76944343dee0a71384652a361a720c7b0f3d8596c2eb60a5b0f1d9743410ae08690f82942342dda510d0f7b82fc43ce21f08b846c2fc43e11508d84b79dc343dee6ee5047687c94d9423146bb86c7bb41ac2172518a3820ac1456162b0539825cc1ae60c73048585fccb9c95d0d86d489abc10ae1ef70f82994363dda510ca286d28343dee1fa9051698834e21b09ed2886d7834154a36411aa88c51abc1b165d05528c51c40c20a2b0b15825cc1ae6171b0ff588082941b26af051690834c41b1f05042b50836c81a0a5b0b2d831ece9ea096f2a5095fd2c81b780d2206d99543cf5780d9774825bca94249f4a406c30043cba0d3b0b9d8596c16b60c7b06ad8331c954a0b38abfac797493ea0a5b0fad8596c11b60c7b05638bf2c1a7209af0f8c82d642c7a1e3d3cfa829cc10561f2518a35e7d62cba176b11508e70293eb165d0f928c51c10560c2b0b15829cc2ce60d730bb587b2c3fd63641045185fb4ddca1e3b0bad879ec16722fcb0474826bc188a0bc31be05d3d63cba0b39069c8bba414320b5918905a3d69dca0856a47ac20043d2a0c8505428215c135e0d2f0618906141622095106c059dd63d2a165d064282a14135e0d2f05e194dd63c8609dcb1bade5d44dfa42f8bebac2a9417255d758bf69b5e2daeb0853217c9d5e411a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2505d2836943d4a09970bcb87e5c9e067aa919399728ce3c70d430f4c9fb02c3c70c01061d878ec2cb6175b052d85c1c4f8556e3860082e042c82167127318dd3c3d2a0957267187894174a0da504cb9458c2f2d4ce384c483624c1065c4104868583418760a3b0b1d878ec2cb6095b05ad85d6cd4064e030fed834ec3d761fbb04038291c2d8e08470f3d87b2412521ef10ba49058c2f2e1f250fb285954102a716304cb858646f220b391d4888202e2c71ed928b1d45d4dd464f02a0b1c346415c620810fc6821f29cc70d890f4a8797418a653a305de85ef4132e517506528dd3c12ae4f03375185e5c1b4a7a053b02830ec1476165b04ad834ec1bf608a70ffd87b243e8a17450f78833543caa0be506c28374c3d3a16130bd999294d14a17f913b75ce8ec5466e82a9d1d5a8c3d2963a38600836243d2a0a5b069d87aec3c8e0a27052087b242d3a5b810fb685a543e2a1e12a8d1c597410a609dd3f609f5542ed56ea384008ca14e7ca5ca2ab51c2e94952966a3840094ed4650a36e0ad51c797419b60c470be087ef43f5962a38f50945d488097ca386f89540ab94753b5067482f6299476f23135796104b8820c3b051d878ec2cb6095b0bad8296c17761e7b0b839548ce6456f23869d85cec4486165b05ad836ec18f60d0706ad8331ce6470b39069c85834d7ca17b50fda85c62da4709ed33115348e3e8e097b2a91c30043cba0d393eb282ce2b2470c730f3982dcc14e609730bb9837ac2d360ceb3711c328cad0608a2bb11c20ac4e32162ab311d1694ed06430532018365c3d2e0c97211182e3c83054223ae118219c83055c23840087a542cba582305429060c3cd2096927c15608ef18641830400859743cd209690f478593c1a9e0d010bae82ddcb6ca090f052e8262410a6166b0f35825ac1ad60b6b2430829cc2ce6097306b985dcc16161f4b04e5831ac3c360c9b042d85bcc18161ecb05e5834ac13d60cf30485832ac2e3617f30ff5878accffa0ca3045185f4cb9866cfd05c49f30e11526182ae61c2624193a08cd0f9685d2449de6b2129b25e30e1002165d20c1879a412d20b690f478593c1a9e175d062795e0c9f06169736a187a8417c21f8f052e825ac1ad6097306b9832ac2fe61feb293e5b50e17da4643052e8214c12d60d6b2430825cc1ae6171b0ff58328c106617d32df282e4c191e0b250bf482a3c8b062402a321c7c3c91721e9504298328ce2fa0c432754820cc2fa60a5d2df2825ac191e097304f285fa42e360b93059282a3c8b061e3906ac96cc4e706168934fc87a229f07090f065282f62af071e950f1282e9417b2090eadc1c7a24feaa17aca5c1c7894ca0573838600830ec1476165b04ad8296c1af608fb3ac1c290419721f91053c5160e18f61e7b0b2d85d6c14b60d3b0f1d9b352c3077e8304005060e88f20a5cbf41c7f44b27a0830b741c7a84a2ea6184bb41d6a0c14b956838b2e930e410a54683a8418328af5071f51174156a0e2cba08530b35835ac14e60d730bb58326c3fd60ca3261c8228ae9070ced052e89bf42cd60ca30451829cc2ed60c9b36ba5420ed4ea08a2b041c5c1c53f25702bf81da80c60615f03842991094ae414f03846b95f641b2d5703bbfc87a22ce070801042987bcc2e560aab0fd58326c10b60b0d3f018234c7a3e0d15048a8208419a155038f78991d2ca073b3d31ba5140e10a60d1b058d829cc2ce60c9b05cd8234c82070ae533fc5f80edc060852af01c2e947f6d6e03a5bc8234a9c07082b0b15829cc1ae6176b064d87fac98056a03858587c2c19160a7304b985dcc1bd608eb04cd9300e6c823764ba01c2a941325540385529dcf2c8077c8534015100e18020a5b0f6d98c02d0070a5d0b35825ac1ad60a7304b9835cc18e6090b0bf98e0e4f77957fdb3729dcf2cffb08010f4a8597413021e6904b4835a416d208670ba7834043e02175d066e999f492fa41fd237e82414190a1697367e87c3c3c2a0b51057c507f63d2a1e250b5282694151e0c8f1f4f87d944bbd46fd84299d3f414a672fd257ec7c142d2d72fd855282624d9fa0b8916cf8fa7c7b3d6cfd84c496cf42e9174fd8f4a8214c11a60aa50b4b919f4eb7a1f050f5085f0cd2fa1f230f87995f41566165506f182a3c8f7a17150b2c8bf2cd0da0c7b05c28596c3dca0d7b057d82ae4137208b90fe8859443ff1657d84c4826541a2a4f450ba45a5f6122a16f8a4beda9f4c2f9717d868287f0c1145617da73e85f0c13120aa52a3e8364a9cfb67bd045187c1411c1667d8401969f28cfb169706b09d6f2b4fb507d2e3e5a9f62d2e1f0506b0949f6830a08a3056685fd2f8fb0b05317c571f613120aa506c9911f4a8fb17e33d9e8fa7a88fb08530529834cc11460b23058285d0aa0fb1697042987c1411466b791b185bef61002165d0fea820d413e967bd85529f6f28f7b43d504c45eef6100209892d4290614186272850ba458ef6193a42550ba45f6f69172226f28de966f4eb7b09890b4b87c1499ca62a53a0e566f614ba166b053985dacd57951bd8400859743dba0b0104408295c3e0a76bda672829742cd65c8515f75eaf62e0a1f0304515aaf62cba36412b9e82c8c172678bd0f9e8278c13b96cbd860087834121a0cf51bb7592f613ba09e304695e2f610a6166b04b5829cc12e60c9b0b8d8234c2fa63802af9ec214c14ba094337aa5dcf63e0a554cab9ecd9041b25673d8b8288944a2e97b3d85c496cf62d2e1f05315252cf62e76224305ad8331c6981433db37c9d3d4901a0c7b172097012ea7b4ee520c2554f69dca5584b29ec3004735e57cd1270564f63c820b90b49ec20041312165d054087f84102209dd37ec87f42dc7b165d0fcf8a904432209dcb31ec3004a33a08ed04f6833b42e260893261e82d9c159e176f057b92034df994c3d84299ad74cbba7d9d3fee85d9411ca08d3064d829cc1016098b0b6594b72ffbb09891501829cc16160ccb0bb585d243d0a364131208279c1b9e714d06fb859cc901a26af2e20830ac68de16550f0a82ebacbbb) (ReplayFast.packedGroup 6 0x73a90f5082b1412220d11378283604159e1fc106d2879c413ca4a2b2c209d8142c7a0c3b047a8596c3c8e56c90f7887db294571e952d98831a43c326474a115c2624f9861748ae15c26242f9273a8a615c59743e7a7e3337e5590ae10a60deb0ff5829cc1ae60c9b06b58ea72a05732030651580ae10a60d332fa889a443d256fcb8ba194ad49d5209eb04e19b0ca8f9708530f818d90412060c0305498224c14ce082f05eb85dac11d60a7304b982a2c1056166b06cd87c2c2d3666cb04698262410a6085d065982a742caa17490be482f248c6966cbbd658250c45ad7acba0818ad4c132d6acb84569341489964182a965c297410a6166b06b59699414e60d730bb58326c3fd641a4a265c597410a61e531520820bc2cd61e6b04b5835ac194a0a730b39825cc1ae6176b050d85c6c3fd60b9335a5c328c1146734b8f9e8a302a697080104818300c6c8222a10fb5833ac14e616730bb9827cc13160d4b0bc58232c16e648f527258248c3f720bb90f20837a29c9708010b7c827e43c420c58a325c328cceea08a2ad25c200413121fe1040887f42a49709890429829942cca0d3732255b12e18aa303104c99512e5f820b0ab225d41343d9d444b86a68b73af0970ca536b25612e60620b0b0f858322c14e609730bb9837ac11d6099b2bc553e2e180233210f2e55e2e2c5a438b1c7e51e2e3ce21e891f2b85d12d7170ce90bb2820e43f163651042550e2ead060ca2bec5cd2bc10a55d8b864e82732db1741730fd4837b4c7e676b3045682a94b7e60dcf052b9862c7fb23400b0c5c29741312166b0f35825ac1ad60b6b0539859cc12e60d730bb98282c2c960c9b06c582d2c3d960dab050d82e6c1216171b0bf9878acc016660b0f04832c41b9216b105e485a343fa20d6f06f485954173e0db5388587bbcd616172f242291fe2d6171e950f2e82a1413ca17e93a7a831ec14f6097b0b2d8256c11b61f470ffd87c1c3e8a160d2485c2b8c54a5710b8f4a82314182a0baf0f9c832148ff2172f04f2993144e9d660b8429833c4118a500b06b7837a4d81616550b728234c16c60de304c95b02e3d2a0c1504e282ebc3e727403064291fe410c6172f2be289d3aa0171f6533f95802e3d2a09a50b52835bc3dde16b10fb287824cfe71655066285854b1395bf384c48295c12c261453a0e82622c7e7098905c49dacc115a1e9504298fff42cd61e6b04b5835ac16d60a730b39825cc1ae617730f4582e2c13961e1b064d8302c17960a1b048585c6c2fe61feb0f1582a9414ae4ce504b08373ccae608d31d9c834542caa50f304d285a941ade1eef0bb88378cea5950f384c492dcc1a5217710fe887bbcaee60b85297655dce10a61ee505b1826e4e8060d330f9152dce3c120aa90bd882d44170a17650bc28a8f410b20dc5331e87bbacae7085305298b67ce80617e30bb8828543c1234cf0bd8505ce1bee6873243982414f0c21e950f818373c190a0a85052b82ebc2e5e0a5d0b35825ac1ad60a7304b9835cc19e617f30670830c4830a1f1105a88d002d0e7230f0f4a521cef0c21f0306e794ecc2fda7fb3b29e97ece99465c41067a823d418761e3b1a378596c2eb61fbb0f3d85b641a7153b393578295c1a76173b1121920343e0a165b05ad85cbc3dde0c7b06ad8331c16720d3913779af94175e0d6f060a9b2845f9d4eb38b7a9c532ed671f05052b55ace10d23dfcb359c22742f86161517e7820ac14e6172b055587eac10b60b0d200293112d96717c32b9c532ce10a616ed137e8328c11460d430be18234c19360a730495822ac2cd609b52f99d928418b96f3391578c80a9e670c012a91879ec2eb61e3b21995ecce18021f4705638596c11b60c3b0fad90cce3d1216890b388ddfada672ecf3a99534ce3d2e5632ba99c328c3c867e32b299c37ac17d60a730b398592c15560b4b0f9c82c34f8fa3d1ebf19c328c11460d430be18370cfd8156338b538325c8c670b573a195e8ce18020a5b0f238ce6414817233927082fc418763b5306b65f0cedda668f8ae19c29cc2c956c3398108228a9867374f0bef5d0ce18ae6fd2aa19c7bc41ad964339ba785e7a886708f3343a833cab0670c433d545a0ce1b120d070b838596c2eb60d3b0f1d8c912bfa74e030b2a5bf4e3d2a16570f2b85d5c11ae4a5306ea82d5411aa16d504ea89abc1a760b3b0b9d822ec2cb6095b05ad8236c187617fb06838311c3e4e0c0706ad82fec198e172736698dd3c9da56ed386769da0a9da709570600879741b6a6cbd0b06823d419ea163d0520859c41512166d2d5185e342f596cd38f2e8314c6982099728ba8dd3ce9060ca504ab93c0c157279530b1e878f4177a17bd2a528374c12666b530b20859c4dd461f450bcb5ad4e18027ca3052096b543f821e71335185e5c130a1f190fe287e5c3d324be33d545e54e3cba0c7d06fe85bf43dfa75f905cb8acc410460deb053985cac15561fab338182c34988a0bd30f8e927e294a71e9532499fa4ca74609971ba78255ca92650530f12836943d4a4f030bcb87e5cb9467aa90f2199f8aa0a7098906c487974b0825c4135b2830ec11ea0dfd0b7e87bf4194a165b3ada93c0c1a760d7b057d8791c3f2e0ab917e887b24117209290f789380c2e921f6d067285aa43d5216550f0283054172d7e939ba787a5412ae549306da9b24c3c4a0ba506d287a94132e17970fcb93c0ce2c67aa90b208790ce7c56c93ac209820c414e6b64aa49c33b4830564938f2e837743c7a0c0106c48797418a608ad0bda95b8cf94673e329d182ef41b7a16831ba78265c12ae0ca5278182ae4a76a5a13273182224f1020c3b051d87c642cb6095b052d87b6c1a761e4706938291c14821ec90436833d42d420b1d0b5482b441ba61f6d05cb8584c11321f96ad09c30041b121e710bcb9728c3e3267e32e20830ec1476165b04ad8296c3db60d3b04438791c2fb61e87052087b2418a20cf50b5098e8c2d521f0d06b6826b43c9967e38f4a87a943f2e7aa919399c78a97c70d433f605cf8e3d2a374f04ab9878cb882)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e47aa23837ac17d617eb0539859cc12e6176b0695836ac1956171b05c98f47c2cba08530be98318c3d1a09dd04da923eaa88f165d04298328c11460d3306be9011c2fa60a43180882e4a808f085304699fb04193636fd0f21829ccae4167878b2e8214c9a0e0d9305c99dc1c9b0e52cb04a98c51c10560c2b2983858aa9b0f09890b2e8214c175217a9043487e54e10e164927438328c114617d30f9e834cc1afa7ec0a743c37ac17d617eb0ff5829cc2ce6097306b985dac19360d2b0655835acd90e4b210fce5b21e2cba0853046985f4c18c609dd0fbe85fd413ea297f31f25c21e10ae30312c2582c2c5fa20a73137e97c0c1945770784c48597410a60c1d0f2987e742cd61e6b06b594c1e14e6167306b985dac14361feb35a55341e13120853068d85c6c14e609730bb58326c1456096b0bf59381c10d26e07060e87e72dc0f08571bb25381e628e2a4129655581e3e0a0a55042a8355c10ae2fd905398326cd7f67407113782e4af80f165d04ee826d416fa09f4ba03c597410a60a5d0b35879ac1ad60a730b39835cc2ed60a1b0ff592fecaff617d3063190534164557fb8b2e8214c11a60b6306998f302d7f7226f06c952fee2cba08530b318798cc97943fb93a78c95c2c195dfb8400826242c621e310f048335acbf7450505b38d3042fd21f473e10829e2e3f7080106a0879041b7141fb8f4a8321410ae09af041187d44623e08a2b37dd4e8c69822f21135756bee18021e5d0bea828d42c6a1e35049a828f43dce08b705c78797c16be17dd041e828b4e1f61f050b2b523ee3efa09f4b87dc244c17da7f030f4a90dec10061f030b8182f3c1b3e0ba50b068341c2e0e6b7b8b2d85d6c1a761e3b31bdc9abcb5b5437b8f4a990cc111a67bb25dd823544d5e0c690b2b834ec1676173b0b2d8256c16b617fb06838311c104e09470ba382fecb4f654d106cf85bb483055a7b86298367488f263b9336d9d1ec2f5a0b092e3dc35b42eda0db304ce5d1ee163a085d0f8e822741ada096d05f882c243dc609ef06c287eb4164a08630b7187a4ce4f245030f9759eee3d2a0ba525c19d20c2dda72daa5ddc26243d2a165d04298314c83060ced0b769cb6c1b3e1ed939ed911e49c066a0335ed9a0cc8c66160d2a9d82c7410ba1f1d044e83274e4666edb0ba4827bc2cb60b25061d8581c3c0e5adb0f4482cec11761e7104ad8236c16de09470b9387d94f552096d06e9859543dc60bb30b59830542f5e0c8505ea87f941572633b0539837ac1a3608a30f498370c2fa61f3d28d158cee10a6176b064d8dd9411a6166305219f5aaaa770d890f4a8314cb7061e71221d8596c1a760dfb04038791c144e0d27376d96b6c3d920985051d858ec3d521ef10f4e8256c16b6176d06e98291c120e1e1305d687f1414661633051c82f5288770c5306ce830ec188e08272d6d85a2449c20bad059d87bc42dc6095b06698251c2e8e16270f098267412d96bdb863885c74b70573db86c4953441a5a0b070b839a0cc12b6175b0f43878ec3d122965051483132b3b7447931dc93b94acaa0a73058585dac442a553caf6dc21a42cad6edb86c4834ec3c8e54330f6459b6e179e2d3928ba5eb6ec0f20c30ad6dcf1041b116adb844b8dd3a95b709432a1c5cb6ea1360ca526ad9926c1312165d042994d6c194608a30f9982a9c112e73a3054b934cc13926b5b041985f4c14865da10539820ac1a3616550f49832a41afa77d90ba45ad6e131208532b6a8234aa6b70aa7044b8bb3ce74609c9269982a5a9ab7080104c49926ca936709b0f18824c41202178905249f26c1bd60beb0bf587fac10360a730b39825cc1ae617730fa58272c2f96176b0b758786c193616f306c5834ac15d60b9b062585c6c2c561ff3055a96a6c2cba089d37999a66c172261830618833343ea2739b04ae8290c18c609bd1601830cc13b2099506e25ce6e2cba09dd2acd87a4c11fa0be305ec82c54699e0be8aacdc214c3fa60b130b2a8c7ac15f9699b8b2e82b9482061655063182c4c13ba31eb05ec85f1415fa0b15066687f442d721ef8ad4dc59741b8608230b6682774c3060ae932995f26ebb420a7305799d4cc172273a8aa4ddc114b495649b99018597410a60ca3045194eaced55709ba9dc945d2a1370d890f4a8797418a61e230617828bc2fae1e2f04e782f3c1a1e1667053382f5c3eee17cf0fe78265c1b6a6deb0f1282c943e4a16cf056782fc43ce25ad513578322418760a3b0b1d8596c12b60b5b052d8201c3c8e1f47069382aec148e09fb04838c524a0360dd3044a8584cc03616250f4e87acc3d920de53d6a85c7417aa086d0b4282b8c3eb2163ca80dc338cf6c9601b8400830043d2a1e5d044a8584c2c4a1f6d0550823d41482163d0b2083464410263b906c0824441aa22c5121525b7ae3d2a165d0429946ac14a60bd339d587c74d4d60d43041985f4c148608cf3eb58228c3d865da1053982bcc13e6098b0b65820ac2cd60d1b0b2a87a4c102a1ee306be927e413ba1f6b0475859cc12e6091b0f858b00c8456317917419cea4d5020ac504e498214199e09110f5082b3c1b4a1e713b02830ec1476165b04ad916a415b61e190be05f5ae2cba0deb05f585fac10360a730b39825cc2ee60c73058582aac3f56176b0b7985a2c19e6171b0ff982c3413ba422b0f49835f43efa361306e65a9ae131208530651837ac17d617eb0ff58206c14e6167304b9835cc2ee60c73058585dac2de6168b05cd833cc2c561ff32dd587f4c2caa0ca90ba48d84c3fa2418506888dc0ab7572097208185b94845573aba81594eae2cba08530be98290c10ba166b04b5835ac14e6097306b985dac2e361feb04ee8c6843d2551ab8b2e8214cc8560ca304518310ce55676ab842e859ac5e320a7324308326c3e7a602b04695caae10021e950b2e8797410a61f1d0f998234c19360a9b0b4d8266c14e6167304b985dcc15e609f30b65820ac2cd60d1b048d879cc19164c2b0f4987b8c1afa51a31601878f43c860cbd0467908ac13925c2b3f92859541a9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c7052087c346226087cbd7bd5ddcff655af799199ea0c54794af78400826245fa269773a99996e41bd60beb040d829cc2ce617730b2585dac16961ff327bb82c441a821fd10fa885d443e7247f90ba453dde7a0a2ff51b8155dde18021e950f2e827544d5e0d3b059d85cec901a6f230b2d8256c16b60c7b043d8356c198e26ef069c82a842ffa16d8b4bbc2a5c8c6609c93699545de1a0e1f070b2d8236c14b61f4704bd89bbaecef7db705f09f1dcff6d46778683954c4c1055a77861d878ec2cb6175b052d87d1c3cf626eebe3bcd90412060c03113c85dac11d60a7304b98366c2d360853318e8224c10ba41031001501deb36e5b36bfdbcd9042ed60a730b358ad4c64660a5d04768365c7f6e22431ce185944702553b79fce82172c76f364113d88ad4afb6f205d2e5b8dcf4f36d4db7868387c1c2cb608db052d9348af36f0a972cdbc262410a63641048185dac11d60a7304b982bcc13e6166b0f7587c2c2d3662b7046996e44bea21f23054e8eac42e8562b7857285b948456085cae5bcd9041806176b0fb5823ac19d60a730b39825cc2ee608f304f98352c2cd61f2b043587c2c3c9616ab0b4d82dcc161a373d054b96cde10a62b5332c09f4dc12460d43100193112fa6f080104c487c8c104631790f9c9c7ece88a0ce10ba482884bb154937842e8262460f20852b09bc2624175217a90434958dc112e37530ba4558de112e5a7504c4518de10061e8305418d304f49a1f4704638331c158e165b04ad82d6c11b60cdb063d87dec2ff60d070b4385f1c13b616fb04a385cec16f60c870fad9af9ccfae1fa9043482a5acfaf6bd7066b82a9413da52cab5ebdb48c1bda0a9720c19395c102a099506ca8dd3c3fee0db53a6887c34d406447931dc910ccc4f2080106009cd5c194608a33a998310c3d860823047b833dc547a5da10539827cc1a364cd70fe8859441042160506c08796478214cd78400830042cba09110be8879043c9a0a4d06c082174101a1fc10f8e85d3414822d210be0835c4135a0af704b687b8c3d2616630f9e9731ae6af080106f582fac10360a730b3985dcc2ed6168b0ff99e55c832e1fd0bcabc26243e522e12b4abc2c2c3e160c8b0539825cc2ee60deb04758266cdc454e57bfcb85e5490ae374f0429911e4a8ae0a730b9582aac3f560c9b042d82c34fc060a5304199a9ace755545784008262415e6565539d485f24b279485784c48bf4419ca1749064e919d2ff2f1e953dcb82a1411ee65b929cb96a5cb42e1ff6bdcbd725ca72e08f70b9c970ccd22d539784009d88ccb721655059285bdcb52e753306f58206c14e617730b2585dac3fe61f393f4b87d44832f1e411b815fa5e18023d050fe8859042ca20a41067a87fc41ab216a0ad4bc200465020c911048837ac1a820a730bb58f412b92f73172c3a9525c9ace08f6aa4bc7a543c466917053985dac19366e230ff5835cc2c5616550f9282c9415ee16f70bf4827943c7216593e52832e419c60ac30b3c5cc5eb42e08f72fe9830043d2a1f25059282bdc2dee17e904f2878e42cb20d593ac15a45e3d2a082b06f58595419461f2505928310c15ee16f70bf4827943c7216790b2c832e2b42f08010600826241b12762317e88ca14cb7216550f9282bdcc02e09110f88879042e920d81049487f043d9231e905205805e100257e70539827cc1a961fd138fd8e642afcf176b064d8f4146ba2282138fd5af9e10125d75337d5cf9ea8963030a9f3c31c4fbc963e784c48214c3f4a086506328599419ce0d370b478263c183e089f064f82a7c145a67673b7395b9cf49a5e4d0f7b85fb4cdf576e7a37395b9e123e66e78b7695d9a8dcf6ae7042b821a4b6cd6ae7af2687bdc17c217ed292585bbc164a4ce72a508595299cf165d0415858ac14e60d730bb587fac6c820ca3045197ecc4d5e4b3d06e194dd41a5d6f678b2e822b4e6960b92abb3c5c0c8ccd67678f4a82e94bc9a1ef6adb3c7a54190a0a8504d7834bceace1655059287c94a69641faa6b3c32446ac175678415830ac2c560a730b39835cc2ed60b4b0ff59192cbff222a0a0b3c262414ba0ba90bd4821a4154e08970ba45999ed27a0aa6a333c2624ba8e1e25042a83154f8ce094906a49526c154d7c67840082624fe4e0a310b18878c42c921e4904d387b5c166e08b70bdb831dc12027ba7066b93e9c8f4e4ca6a7d3c5fac12e6090b0b0491e9e1ac20896bdd3c329417ae69a70f509329c112e17eb0ff58206c12e60d730bb9832ac1ad61ff30bfa83174199a0830b4d3dda0c136e5ca7245c87a5419461e430feb82c943e4a0a850f1b828dc17da1e7105f89160c13ca17e90544878e42cb20d5939c15729e115a634727a35329e2cba085306518228cc17252c7285382574eeaa2efd3b635429e2cba4b552263929e2fe4f098904299189c964e0c1d050e8a904dc7a166b053987eacc4e94b27b2939060c2cba08572772831cc16e60a730bb9837ac19d6464cb293c5974d24e0deb30e385faad24f165d04519589c18ba166b04b5829cc12e6176b0655929e413b95627a33c9471c2cb94627afe39dd5454820c5d0b2e9060cd04e0ca30451822f43fea08ab0655829cc12e60c7305f985b34ea7a0856b413c20041bd617eb0539825cc18e60cab2ce357f1ed78e0deb0ff5829cc1ae60c7306b58a904d1ea4182b5e3c5974194608a3045e9571c830668f50639829cc1156166b2f995571e5482166b0539831cce38d59c78bfa87fd43e6a7c74b8e3d3b941aad51c78bb58be02c38f0a7304b985dac19566f4704ee53b1e5c824f32bb63c597410a652c704699fb04193608bd0539822ac3fe952c7b1a38290c14ba77b93ba35731e2cba3d1f1839829cc13ba0deb30705131e2cba08530455832ac14e609730bb58326c2fd609dd3a3a8234ade8f16750bfa53d1e14ba77478b35879ac1ad60a730b39835cc2ed60d2b0ff59f01c1145634784559a1d419557d4784348225aba8f080104c4822b4ac0e67870ff0820441822094906a483804fc8e0d93068d9a1d42e35) (ReplayFast.packedGroup 6 0x741f045185f0cc43e0b9f241f837dc154a683fa83095ce2907f1e9505d287a543fda0db5233b82434dfbf34c13ef294f9c3e8e0a69155851f7e9a0a4182bdefc7a5411da09ed28af8283c3c1e0df735019013c9c061e25056a85d54134a2c3d057b9ed7ce3be69df95b58fe746e9d71df854b87fdc1b6a090d06838596c99be08e50b2a9eb7ccdbf2b5306a18edfaf5bf63b922199eaa4a4f27357257b8310cbb4260df047b5737e12060a433d545337e10a65f5f048198ee464e67aa9257b8234c188608f7064d9837e90920a7304889cea2bebf575f06018ad4ccd667ec0abafd8ee4f5524af737e55ed7e180208031a60858e46e9e63b93d5487d1c158e1ff7257b8310c2cb608db06da823dc3ef60d070fad828344ea60b78a8afc7a543cba0c5305d29097c170617830fc18210c2cbe0bdd0fee919dc999e6cbd04018dd3c754a0ddea12fd717c12be499eae2fc30043cba0c5320278368c2f46467726679b2f41006374f261998ee4e6ca4af7050687abc19ea0a413e67859c42db61fad0bad8591ab73f08010f4a8597413021e6906b482e3c1a9e174f068087c042eba0cdd218f82ddc174a619f04769267e8cee4ccf337d9b2f2c33f0989278f9927c111a2b6b214282d0c2cd61e6b04b5835ac14e6167304b9835cc161616f3067985fcc19c21697061882244511e1748b24fc297410a6166b0f358b2bc14e61673064d827ac11a617430be182274fd494f1f84298294cc43e0c4f398f8200c8b4a496f0bca94182e63f5d7506da919dc1219431f84f689bf4ba3f0a5d04c4859ac3cd6096b06b582dac14e6167304b9835cc2ee60b0b0fa58272c3c360c9b042d8302c3d960bcb04f5833cc12160cab0b8d85fcc3c5663bd33fe5887e111a5f3d21425f07eb5f60bf6ae0fc300c12064d053a0fc20042cba17d50fea830d42cbe095f05808220410066d8ab00fc2c2c3e160c8b0539825cc2ee60deb068d823ac1336454ebdf7c59ac12d60d6b0539825cc1ae6176b064d85c6c3fd6454eb6f7d47bc115a5ceebaf7c20042cba70cf0fea820d41602088137de95acca44151ef8b2e8214c15ba16dd055185a8c3d4609a30ba987d4c1a2e167706af824fc15be1e2d0b8185bb4c72a73e70b49573beb15e41af22d7926bcf4de616f042994dbc18aa3031058587c2c19160a7304b985dcc1bd60d1b04758266c17260d9325b7878b419462d99045152dbe3f1e099f22a754dbebade1f8f04cf828b483055d6f8f1691694aade58a13867555be1002165d04c082e3c1a02175d3397525bed6f26b2f06a189082c2df714d2f828d9042ed608eb0539825cc2cd61f0b18189d612f4df08ed05169a6bc1006714d0f4a859742dda09ed0b898300c12060a93044987e3c19be16df06cf85fdc13ba0ba5266785dac3ed608eb2157912bc14e6167304b987ebc115e082b06cd8316c3e16169b18189040c10a608d319188245415661655054e833947b0145af852787e7ce19e1f5eb4d7dc6bc935f0a1f31f35c6bebd5e08690b768795a835f08010b409bcbabd5f1e950b76827b43f1e0cdf0b6f8367c133e17f705d2922bc895e08af19429e4ba855f5a772e2089abc1a76173b0b2d82d6c18f6484ea257c7a54150a574eac57c200419027f2ea457c5bb43f1e0cdf0b6f8367cae5d7f2f85409c33c17cd6f2f840087a04e19e16b6ab97c267c865d672fa7aa92cbc111a4cb33597d088c161d4b2f8627835342f865f3d11df50cbebaea5d2ebe97c7c6c8a9d5d2fac97822bc145a32853c9787a84cb723c3cbc97cdd3c95ed592f8f4a82ae4150a0a2d06009a33c999e1e5706a68dd3c2ebe7a830fd7908bc14827ccf066d82b6c2cb6095b069d828ecc6f5422f86c4879743c460df10f2c9ef3cb8820c3b051d878ec2cb6095b0bad87b6c1a760abb0f3d82f1cf5aa1e390f648206415a2098304fe85a82f79f1e950f2e8788c1b3a0b551357834ec16761f3b0b2d8256c2eb60c3b063d85a1c3f0e09c70b7d8251c150e0a890f1c85cb43e1a1e71040c85dbcd49a09830f92837bc3dfa09fd0b7e9eaa42eda08050621826b418f2164cbe67c7fa43f22087517085333e14b60d5b0b2d82d6c1876173b135797102d19f1ea1293c8f0f2e19f1e2d33735433eae0a59dab067c27cc3fe60a730bb985dac1936081b234155d3e448626af2d6d961049d8e0c3ab5a7c22342c5a0b43214254d3e8cce33bf0bb5823ac14e609730b3587c2c82cd554f8b7a828b4809d454f8b2e8214cae7a364105c99b93c11a609e30699827743e7a1722b727c597410a60c630be9827741afa1722bd27c27b4949d5a4f86da837b4e9a14a4f854b935e4cdf5524f86008de4414826675043d5713e3c160d0b053985dcc2ed60c9b044d8d904faea4bfb06c95213e198e26eeb827c23ac2e3636413eba5013e8c6e61372d8782234f61e08ed2c479da3acf1f085321c787c8c19463641048185dace31e0a7335c850e3e2c864d8f38c78d904b31d4d8f8bb5823ac14e6097304f987c2cf5b5598f842996a0ce02208a2b8c7c214c11a67ec1064d8300c14e6695704f99eb6aed1f468f04f68335c811d468f84f68335c6e9d5a8f860089d3c74260c7b04ac8288c2cb625db052d8221c2f0e0a410b8687b44105a1e6d22015623e10120be12f879112c16867f0f2047cfe7456d57f0fb38787a52be1f1e952d4189f2c88960b433387d5ddc7ed67fb2bd87d3414ed055b0f8400826249fee16310f18824042e02700f26079383caa1e4182ba87c2a94a595550f84f68335c112e1e952bbb9fecc190a0a85061b87f5c3ea244333a998338456394e0fa682827b419ae08970f4a8d9042ed60a732bbb9fecc11e609f3064283384186e1f5104185303e2cba08ed0ff68335c154a3cbf2965824f418065bf8b807c7a8474ae600f8552827b41a1252cb17ce8782a9fef767736918353488f263b920c1823b4a7ee1ea1313c9ce8aa7ef4af72d7b9ebdc3fee08f726db836d42c1a55f78600833d411ea2d2112be82ce411860c7b053d8596c12b60a5b044382b6c3d0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x374ed190ff485864317050f828265bfa430a2d5e90d1f2ce5b5dd21852a8c0c56582179d35017348618020d890f6cb8b0418820a31059885cc43e6208b10f538275c2e6e0cb70fdb829dc12ee0d770bc083325c24270cf0f5b784863d2aadc1041b82c15f04208ed04f682b5c174a0a89061d828ec3c76165b04ad85d6c3f7608070f2382d1c3e8e0d2705238309c3cf617071a609ad3c3d2a1e5d0629836dcbcca550506daa5084163af0c1329c87eb42dc60dd3047a835543f7a37910b098309328431e5d2a82836d5e182490b0fd67e0876582c7c10f1282a94164a1f25056b824dc2c6e08ad0f4ab2b043fda0db71e59836d418760a3b0b2d8256c100e1f4705238d3043f5a501b329c82b8c1aaa46b5061271f06f7debdc16d6082b5c115acac10ff6836dc79660db5061d878ec2cb6175b0fa385c1c6982090d0616829737b831e9505d282b5c145a2ad8d6e0c7a54150a08ad62e087894174a0ad70fd4827b5b581c5c18f2eb3b05bd8208ed04f68f2cc18761e3b0b2d85d6c3c8e1f470f3d8d30416720d39040c858f417fa08f50bb677b076582cac106db836d54d81cec18f4a82a943e4a0ad70b1b87fb413ca6a38d360fab041006dac1056b87fb4ca71dac1864ba6b06125a57fcf560c28b55583560720c172b062c5a4d052b039f0cb65830c55052a9807c6061e2c1e5a0824141a0a0b050f8282954145a1f570b2bafd05a18208ed04f6ba3043d2af8c10bab82a5c11ae7a4f2f017e3063d2a0aaf0f57bad0411ede8c18f4a829bc3cdeeb41067b7c30618a60d9d2e3d7430614ae1e957fa085d5c152e08d733ff7fd062d2eef40dfa0f3d042dda099f63a07bd066e7a08ad2b0373d061002165d7da087f54106a099f38a69488413e9c7418b4b9c33c3cadfb41eda085c0c3caddb41845685a5cac0deb41b37d82e94f5edcb418f4a8597410a61e2306ce9b7bc2deae441056e82a8c2d461ea30ba987d4c1a2e167706af824fc145abc4105d2bc50411da4677337d9333caeee6cbd2e20858ec16b608477720836d52001f141b6259b55410061f570ff6919dcaeee9e4105ef836d52002483ecf20eb90414b9ee4186a682cb35c831e950f35825ac1ad6167304b9835cc1696171b0bf987fac13261795059287c943fde0cef22c190cf45f960a850b3785abc19220b430fe887c8c11f21fb8de20c583c3f5209ed055296c0413260d1b053982c2c193a42551dc0791061002e98159c0a81052082e8410540828b50081e841840087a54935ef3010f40879dd7702554ec820c5e9c2daef300d020c7b9c116ef300c020c26243d2ae78104a4b3e04174a1fed49c073e061b4e1fa904f69d43c18060903333379e063d2a49af7980879dc809ebb818f1282e94134a0cd7051b87ea413da5c4f2efd6ce063c2e0c77798064e0707020aa724d7a6605e601838184c487a5410d2b98104a482c5cb496637f04f987fcc190a0a730bb98259c2ed60c9b040d8d9048d05b981a4d7a0c0533031e7720277a60613121e95042983074143a0a4f0fcf8317c3fbe0a3f0f29a72043dbe162d5d40823b413da080f337d82e94895e0caf05a18355c10d20c91152089ef418065438dd40c7e742cd61e6b04b5835ac14e6167304b9835cc2ed60a1b0b8d87fac6c820ca30451822b42c8628c0ce40c28b50902080f0fd4827b46e7a2a410456825ac12e6171b3b839c13b09031e9505d2a220411da483f233b836d4cdf6d000c440c7a543f3a166b0f35825ac1ad60a730b39825cc1ae6176b050d85c6c3fd6364106518228c115a6f6704118a304164a1f25043787fb43c860bef0fb783214195e4583304072c0613da0aa537b37cc06935e830104348c0c4145a0a570b4b9a80b060308010b2e828b49c7e7bff04c0879a412d20d6905b482e3c1a9e174f068085d7419baf4010446ba403720343fb0fda85ed4b51de9018f4a8214c1a9a428515b582d0c1286166b0f35825ac1ad60b6b0587829cc2ce6097306b985dcc150a0b0b0fa58272c3c360c9b042d8302c3d960bcb048585c6c2fe61feb0f158234c2f86089d34be8228c3e1e08037e0082ddc13da41fd237e7f0063d2a1e2306ce82e944e9e167b05ad8211c1659f4018f4a8313db00208ed04f682ddc1b6a66fb05d2919dda001d801937e87a541b6a57ff05d287fb48cee6fdf6800d5ddd2003160d06c487a543cba7fb32c209710411ea0cf506aa953faafff5d1f05bb59ffe174a1fed31bf5effe2cba0853331f9b5fc2cbe095f05ae823748bfe09ed055289bf4e83e506136598228a8bff1e9506fb82e94adfe0b9f214282d0c2e5e0a85377f823b4c6fd6eff937e9707ca8ea621eab7fc36243d2a1e5d0bf699bec1b6a4677266798dfcaeee160d06aa8a364f66608f5067a953fe18760a3b0b1d878ecc3c6163d0b2d8256c16b6175b0b38858643fb60d3b0f5d87eec100e0a470423879ec410237910bc882fc475221ec8b1bfd9becf5ed437f841187d44702e08a2b6bfc7a54d4064e0323ef823b413da69df34df98ee488f24af72d7b999fc141e1e0f202787894134a2c3d325f82bdaccff1e9505d2929fc2fbe0ddf2027529fe3cba0c53223f9013c170617830fc18210c17ba17571fba8ab344a39447f84c48797418a60da305d185e8c3f461eaf046b9ea0c3cde45bf057787c94c77e081f193990cfc11ca16632e6f9ceacde7e3950b1dfd160c2cb20bf117e582894101a0a070bb68236c1a8d45bf8f3885fa48f6a478ab4dfc7a54180636410bb587dac11d60ceb0539859cc12e617730479827cc1a96166b06f587cac10d61e4b0b5585a6c16e60b0d203b85d5c152e0ba5046b9553ac97f0989042982a5c867e0a5304728598cb9be1655050a85d24cdbe6f3f84c498ee4a4f273ab3d5492bdcc6760a7304c585b2ce752628106e482512867f165d042997d7c12061e6331dc911e464e67aa9257b8234c197a0c9b053985b2c1a365457062287a4c158a1654a71fc3534b73e5a3f331fc5f548fbe09ed3e0f568fe2cba08533def89bf48fbe165f04af82d7411ba) (ReplayFast.packedGroup 6 0x835061a8279c196e178f0b0f8217c12be0b010440ae945e7220dcf0476833b58aa28d5104cf8244d3e2209ed065287c0c86fe0df704f08c52414b60d5b0b2d82d6c1876173b1357a79441392fa513e5182e7c1912fd610f3887c44d7160d6ec6a8c220c79020cab04b982fcc12d617eb27dc715463c4a1e9504f687c0c1bee1ea506d287bbc1ade9e510fb2be944173e7aa97eb089604e5720d430fc59eaf414e6c360cf28d6e546801ee518400859752ca20c9d29db9c9d36ca30ba73702914132ca30835061a832742ea276c120c27e946111a8890dd28fa944145ad25179c87a94794a209ed06fb7294612269f110b7682f84133dd2518434aa24324a317d506f3822dc156e1e1f052f97b6c8fbeac5166287b14619dabd20d628f82442cadcc5185e7a91441012165728678367c17c27c1ed228c27b417edc4518f4a82a147405f851860087a543cba17690fb48319c1bae0d8f04a7bde459f22534f0427a36442eee0ba50bf6a7e4410064182cfc8c24e418f66b7b0f3d73e461a1e90910f4b7de463d42979141c88343b2f23534f042787a5c17c21777055295ff377231f050f4b8315c2cae16a705ab8235de72308010b2eaf6450e421fd5041a830d5d1c18391a8ba8ecf444a1bd918f6cb66441226f9e10f50bd6448fbd8d919b9e9b48beb2308010580822054b224eb33af769646133e0be1052b837dc154a76bcecc8c7c141226f9e10f508295d632208ad55606c6462e060d2333de8f0f3c32308010b2e826042cd21e6904b4835a410ce16d704eb87a3c171e4afd5b48faa450d22090f5c4887a858d231f0328ba61a477122da9104f682ddbb5230be10b7687e3bd523d8910487ae2443d4216974e488262414ba166b06b5829cc1ae60b0b0bf98cfa42e919c9184c487a54171271cd7c4882c3c17c20a850fc785c0c8b4a4df929809608bf12362a505bb6e24612269f10ec48c5c14145a0ca52ad26a24614aec891844b9fc0b1123428504a1bb5836123cae15370889432123205320c17824640a6709ad048c262416160aab0fd585d24161a7b98cf88c362418a6f9e1040e858743c3a091d068e8285c2f6e08770b2785c7c10be0a5f041f858fc3c7e0ad36288a5444185e0ded5e88827b4181efd114288831554221fd118f8282d5b7a231e955960bd444174a08ad6560ae84413bdf511860782a9535820b56ca88c5c143e060ca556f071446e19e08dec288f78443e0636410b81830bc11d608df04b987c2c60620ded50888303c145a373cd088c7a54174aba1104ef858b4d3bdde118f4aab784185efde161f0827b42dda0c0f046f82e9416ae08690496ae8446e9e09dedd08c7a543cba0db545f0b3f85a022160d047a833d5482209d566088596c3e8e7a330b1e859c42c3217ad059c8e664148dcc118f2e831ec188e0827059c82eb49f164d48d208c7974f6665b830b1e859c4f46661e30b2d8938418f60c47292787ef41759d0119a609eccc6982080d0fa38231c2cb6095b06238251c2f5a0b0906b673f8618021e2305068243419ea34c10f4187d1c158e165b046d85a1c2f8e1f5b062682134ea6216c2c5f0c341c160e165b04ad9e8cc148e16710bd670f8765820a2d29657f78611dab2c12965878b41bda08ded6f0c7b65abc2b2c13565824b416add5e1867685bb416ae08690496b2b849ab5f9e184c48214d9a429ee1060e8305c176e0a4f0fcf830fc105e17050652bfb841aadc1e18fd4827b4d595fee18434824b4f442085ccf70fcb843ece0d370b478307c193e1ecf0b8287c0c194a614cd370c5dac11d60ceb0539825cc2ee609f30f8582dccf071cae1a8ba9648c5a71f2e18b2e8214d69c216a30f518345c2cee162f0b8287c0c194a1e93068d829cc1616303105169b55369c308010b2eb05842faa1fd5041a830d43dba16e70f9b8257dd1c30b0104408373c2e0a1f0306528214dcac20ced04f6837dc14ae08690496b7584cf52fd6175b08294c1a860ae506518825c1bd60beb0b31829cc2ce63401060585a2c3e2241c0f5b0ef58413120deb04519554413361773064585d243e2273a8e1b0c214c19363630feb0d68e42e5dbd618539ad583bac30b9f28a0bb5876ac20a7304d5859ac7d224936dab0c214c193620033ec57958610a6b16105d485ea4606234010539837ac1a360b9305168c42c2fa60ca2d8b0c214c145a683f051685f0c9ea9c161840085975d7421e6904b4835a416d217a70b6b8275c171e0d4f0ba783374121e17050f8183294f0961f8b04258312c14960a730b39825cc1ae60b0b0f0d8326c2de60b4b0f6582fcc12d617eb0f8d8c0c4eb0a08ed04f682ddda8c2162d1105751863d2a08530b4b824b4194608a30f61aee8414a60bd33e3e820cc2fa67341160182c3c188a085d0f4982054118a0c15064787c7484561ee30f87836943ce209c924fc9710418760a3b0b2d8256c1bf645a90ffd9d41377430853046987cccbea1eba18400826251d421fe10408830441c020a672c5785c143e0616f50516aba8411da0ced04f6a7a859342e5a10446af484173a17c33d30796863fce54390b219731b0b4309f30ff9829cc2ee6176b064d8206cdc45c9a184298234c19360a730495826ac1bd60ca36f5087f9c2c861eb50b4677a86111aeea0cf50d2b6ddd43cea15e906ba86d596cea1843482a9b1d43080104c4a12843c620931045b831dc3cee09010b8085e2414920bd7379785c143e060ca50b7aa728411da0ced04f69f51dfa42088d0b1696a0c1a9a2abece50df51db141eca18b2e85fac12e60c4b0b8d820e43fb20b9306c985af411fa48c0c250f74851e4209ed639076286145a6acacc50c782c12160d0b0539825cc2ee6176b064d85fad5e41e0a18639829cc1bd680a1863982dcc14e61773068d833ac8a9daf21844d9153b9e431e733f2663c87f642c720fb90c7e2c14960a7306b985dac19367d2ee390c28b50e43c32135657ec8611da16ed0676bac833643162d65907ac874642162d499072c862e0a1f0328ba9648c5a726adac990f0c848f96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed06769cb6b6d13b8890fd28239c15ce0b370f478363c2c3e1e1f0f8f85a7c3d3eca88d544c315d7111ca89e938823b57661f289dc4487e9411ce0b370f478587c3e3e169f4d987f22771121fa5047382cdc3d1e161f0f8f85a7c3e06acf173f87522771121fa5047387a3c3e3e169f0516b4943711388890f2787d3dd9e280f1043487a5b11130c0106c4a9fc43f0217e10508858443c2209a704338339c13ce16170b8b87c5dd9e216a70434824b5b4621ea16d3885bd56fe247df0676823b58c12a6096b0487b65c61236410bb5829cc2cd669df5e5878c261002374f040b836d4d406447931dcb70243d2a1e5d60988799d6ca25af73d4187c941ace8e094f04858f43e8e08c70b2d8256c18f61f7b0b7d8bf2c2ece7aa919398310c12f20b650f2a8281410ba1ec31da098ceb3c1308f504ac8583464ae0d38c704f114411860819101e758262cce47cb65709cb6b4c1308037d047182739a2f4f10b337e8261002c13106a6b82446e9e6a0331dc8599c69820a830fa38231c2cb6095b0fbd85bec3f8ee8096e04dd4cc1bd60beb040d829cc2ce617730b2585dac16961ff327bba8ac41a8265330f9c85d448ff23480f404c799cf5065af706b3abfc43e4a8009061c85964529258330bb3600263d2a1e23609887fe4180a0a950b116bfc63d2ac13105b382794cbf5b7f184049e1d5ba6197f1c678b2243cfe33bb97c7869fc797e21ee705c78287c18be0d5f7678a4944125a1656e5f8f8fc527e21f570434824b54be193f18f8287d5bc7e3d9f16e78828b59262e5f104008597413021e6904b4835a42f4e16d704eb85a3c149eb690f2f8f17c54be3a4f16d18717c61aae0a97042b827b5ba61d9f18404b47c43d4e09d70fdbbb3c4192e08694a78747c612269f110f50b73c41002165d7378826043cd2096906b485e9c2dae168f0527828b56d2208690b4b79bc7b5e216e7060f87e7c145ad251699876bc7d5e2fcf106ab7abc7a5e21e2d04968f0f410ae0b5775d074bc705e2085705abb1d0417c2eba0c178c21a5b461fcf18434824b5b461dcf18f828355dd9e30a557f386b3c63ce628317050633c62f3ab2c0fa78f13c5d7420b574a78c24b553a2a4f18f50ae24389e316a70496b8243f1e3080104f6b3c853142eca17b90825cc1a1209090fec820e42d360cc10690a02841b0180f18600879742cd217690fb487e9c18ce1ed706eb8263c2f1e094f79b88343d16e216f50f8187a5c125ab0917c28b0784e90608ed5e9062dc6e19e084ef9b8c7b6542e216f561b8af344145af850e1b8c7a55eae2170f054287a5c125ada317c2887a8411dae970fab8c7a543d2e092d6d18be1443d4208ed74b883214111e67b50404a86c3d2e31e39063d879ec2cb6175b069d878ec13da637b0bbb685c6109e1e2d453887a5bfce317050f8287a5c10aece710516af4c39ce3d6710b738373c145a9330eb38c5a9c154eb891044bb1d042deafd310516aee43b4e3f2715938878b5712216a74538fe8c5b461f271b8678347b64e317e75c48749c61b121ed9613882b257121c27186c48314d712216c90fd28799412ca0d65047382cdc3d1e161f0f8f823242da61ed30516830043d2a1e236098aecc42dda09ed068f827dc18ae1f0554e8a26c410060a830f418d3043e8e08c705639eccc2cb6095b046d8275419b60bdb0fbd8341c2f8e16fb0fe387d6d7b620b2f45d88223415860979361c859e317630c010f11b04c4163e5a4f3e678588c14827a8364d8836bb7b630c010f11b04c4d3be328517e882c7cb49e16233a99837ac10360a730bb985dac3fe64f775158859041b5e0a4164d8c7964100989b18f4ab7ac4190a0a8506d782cbd4363227934efaf2c4650a2fd1795877ac7826288b1113c9a77c163e0db55e588ca145fa2f2b106d7945dc2c1a7533053a837ac14e6164b504887ce419ca1f112bf37cac6566260cf06f5829cc2ed6a2b1840087d449eee1e410fe86f2c66c820c0325f685dac3ed608eb0675829cc2ce609730bb9823cc13e60d4b06f587cac10d61e4b0b5585a6c16e60b0d203b622c782620b2f26dba02c41b5ec0b134ef8ad4b816369df3d41602c78262274f063d859ec2cb60b5b052d8211cd97ae7310696836d4abee43faf398c788c1b3ac131059682dd57201bb31ddc891f7bb6631f05062b66cc6da462251067585dcc16e63bb954e88315ba663a9d1052b64cc62faa09e70bc78587dd4a2e530fe98c27b4a309bd318bd3b8643ba630801469882a059f021f050553634c7f2621ed90b82a49450e42e53184f387cdc10be095f79c87e4c7526209e70f9b8217d7b220dced498f84c48fbdc9318fd4829541b4e0b770f7b8203da4a1e1318f828225d7721c1318f2e8314c187a09d30f0b8245c1a9e089f0fef824fc145a96310f8285d5b2c63d2510489a7c443d42e8310bab7e8c69dca570531dc768c610a6e831060b8585c176e0a4f0f2787c7c3f3e0c3f0f298a9042cd61e6b04b5835ac14e6167304b9835cc2ed60a1b0b8d87facce7a082f0489a7c448b5e364105f08228c1946cb0104077a0c61002dbd1064082a042fc21fa704738345cb49609f305f985fcc3fe60a7304b9835cc2ee6176b0655835ac1036bbd105f38244d3e22654d156c8d95c194a6a20dde8ccefc7081dbd18b2e8214d1ba20add0b6e87d4c2e2e167704bb87d3c2d3e163f36aa87c0c2c5e09134f88947bc17c2160f04f69500b1ba308010b2eaa744130216690f34825a41ad208670b6b8275c2d1e1e8f05c7ada4353a3e1d1069b85cdc183e171f6348926bc3d9de1d184008262505a21e810518858c4134e1ed7059b822dc2f6e0c770f3b9803c19ae92d10f6c9bcbc3e060ca53565833b42dea38990476af484111a56552225829cc128626bec968c7a5417ae0ba52aa7906bb05a3ee514468b334379a31e9505d299ed339a31e9505d29e1d48fbdccd1f04891f7c2dda94d131db949e329a30989299caa344cf1e364104a1823ac76fe09730b729514351a385a134ab9eb6b11a308010b2e85f543faa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb370f478587c3e3e169f793885bd5a71209cf05d2827dc13da0a2d5d9874e263db21f0361c4827b5f911c389dc44827dc2fdab8890fd28239c166e1e8f0b0f87c7c2d3e9b210516ae2243f4a1e8f0b0f87c7c2d3eec5129657662771121fa5047382cdc3d1e161f0f8f85a7da912f2710b7aaaa24125ada310f50ada24139ef289584889d8c8306) (ReplayFast.packedGroup 1 0xb8896d98ae2243f4a08e7059b87a3c2c3e1f1f0b4fb66243c4ab7890434a5fc36f131e955c4487e9411ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 3 (by decide))⟩, ⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 3 (by decide)), (sz.scStep1C 4 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scIncC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 4 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scCapC 11 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scCapC 15 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 92, 97, 106, 113, 121, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h92, h97, h106, h113, h121, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107

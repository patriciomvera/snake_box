import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 21442020368391)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 110511187370119)) (.fork (leaf 110511187370117) (.fork (leaf 118480929112868742923075716) (leaf 1138699)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 113810124955783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 1187857) (leaf 44531361898505)) (.fork (leaf 44532435656719) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 101715094446217)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 57727112241189)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 137221566992417901034094726)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128106595147913)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421)))) (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61029271330891)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606491851)))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076883))) (.fork (leaf 48933972369477) (.fork (leaf 51133264076821) (leaf 48933972254741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865689)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 147498100659037338362216616) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107185) (.fork (leaf 132507192074417) (leaf 132507057856689)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 70926621024345)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554777) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 70927023824991) (.fork (leaf 69827243728991) (leaf 69827243728959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4243797)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4506095) (.fork (leaf 4424177) (leaf 4456945)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14228283476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16644333688)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 100067638165556) (leaf 12080078900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 117659824472116)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (leaf 38387613732)) (.fork (leaf 38521847846) (.fork (leaf 38790381618) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39327498320) (leaf 39461732434)) (.fork (leaf 39595999320) (.fork (leaf 39864483934) (leaf 5046837)))) (.fork (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5210739))) (.fork (leaf 5227125) (.fork (leaf 5292669) (leaf 5309055)))))) (.fork (.fork (.fork (.fork (leaf 44162933309) (leaf 5390985)) (.fork (leaf 44968337983) (.fork (leaf 5571231) (leaf 5653161)))) (.fork (.fork (leaf 46444913219) (.fork (leaf 5735091) (leaf 5751477))) (.fork (leaf 5817021) (.fork (leaf 5833407) (leaf 48458424905))))) (.fork (.fork (.fork (leaf 48592659017) (leaf 49263829579)) (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6103631) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff98640c276619970a3839381c9e074503b601eb81f37855e1ffc6190309d8395c0e58074a076f83d980fa386261ffc0fff03ce21e81c27ae14744db60f7851523ff81ffe615703f003a580ee007a107b381f481f6e07dc03ec23ad909420a2a47ff01508c28889ba0291032680c9c513f470b2385d0e188e1a470da2bdc0d420d46035201a981a9e5b7a46b5036e81bae0ddf06e3037e81a8e0dea0370835dc0aac0aae02a094b507bdc28a91ffe613d44dd9851c09bc09b605230291c0a3c052007d701f380eb0d80842ab610c8515384f50ca1840e1ffc0fb7075b226e815ee575042ab5b7ab097184e9137583de14548fff03ac83ab81d3e0752039881c480eb08ea70328026eae0bc28a918748fff046d826e8c21685220292019400c980c9b07d703ebc0fb40e4e072781d140e8c076c076d01e701e7407ae07af03e6c0f9c0632438621a901ffe610d42ab10e5cf72c3ffc872f6deab7b8e103307ea391c0e4a0e87075732f32d74d69851c4e0e2a039a03a7d15ef6ba6bf0e8719071b01ce80ea4bcdbb5d308db049d810c014548ffe07ff983941cae074a076f81e800fa207d870742148a989c28a9bf0e8520a62704004477228a91ffe60cc44070203c0868047c047d039390e500e5a0447a1940bde08cb7465d213780ca40caa038b32ea90d1c066ec09f0a2a4597218711ffe60aa459b8167016740b9b0312018940e540e8e03a401db81e7c07b107cf83ee81f5c86502fc3a291809bc0ef6705721558155c07bc6fa63c9092630225d62a61e55600b0fff305181f640e8a076c03ce01eba4c9c100111dc8a2a459721940bf7e608944a381290094a0e6603b002cd8bf0e84de075db7b6012f68cda466da1948194e06642f692339810f77b6e08008a2a4597381890a4c0a4e0527814a01c760e77073d01d901e4e0f2a03d601ec00f680f6a2fc3a26ec09bc0eeb703603db9c0dc0f4e42ace06d85574e0a857b3c98b03297c1ca7dc07e86cfe23d390ae0b7e20aac055929f70f4e8200223b91454e04d444d0226c11ee0e972fc3a13789c4c8e6b423721981198c8652032b01a3819bc33372161097f85152f740bf0e8a460290026ec09bc6029301e94c78c07e513a077d81d7b00d42f7c0ee58032c0748bdf03b96007afef015681874e02b300d218b81cbc0efb6cfc3360c986c0aae03e62223da4377f220ebccc363ca70b2f461d22e981f760ef7689d3360cb810d9f8661b01f2979a4087602ab162307bd5801ca63c600c289d14eed0e6c0779077501dd80ab40af62cceaf260155c3bba1d340f4707b581f5071d57c920c246000439703a681e8e0f6b03ea5f25afef17fdcb462d9ea02b8130d8ac4e5fc0071759fc82ab02ab8bfdc57182b9617f451c7e8e2e661b5fe282b817f21bfc45fe82fe8b7f243cd423bd1874858207c7b360ca4256232080288ef4437010e2c46c1005165e8a5603bb330d8b3f0cd8307ab2223d0aac0aae043b16232fe457f150ae05a1d695d01558bf90bc9843a0b360e90fc2cb91ddccd83b9215fc02fe0967a8ac4f67f20aad5c7aae2c1cda14548afb039281d081d0e0769076b03cdc1eae0f5a07cf03e981f4e5fa94523013789c0a877866c1930d86f4c4c358e2d4bd202ad0f2600f74dfa366c1b7a6851523ead9888bba502e6178c8725053b1451d813e0bf1e5e4e43508379c1c2c0f8e5c8ea1c050d4c06f2b26f5e3a43508377c1bfc3c3702cb2dd88bc4178ee165c861c47ff17ce10b380b3a05cd81738173c0b9f02e801ca00e540e8e03a401db81e7c07b107cf83edd1f740c3e031117ce912765f6242b8010c00ab43c9803de22ab8a27251321e69232dd0ca57d0abea207de42180156871f00a2a5e4c017300f78d3b15e69227b809f00cba478fa3c3919555916be968556055701ef179308aea0f9307c9421817cf01f0c8ae71f64a194819d40d0e068d03ffc7be407bc443f0b85e899c225dab0632ea0eb2d5f4b5d30b2e47ff17c811676059e05ef839680e5c0e97074d01dc81e8e0f6b03ea03eec1f7edf25075bb6412d74d63e4b462855605570f2603df41001165c8ffe2f7821498149c0a4f029402cf80e380e3b073b839e80ec80f2a03d601ec01ecc8f6a2f7d17bed11b6093b2f8221558155c0f4e6c7ebc9882ad167f10fd0bbd21bc917bf01e9cd8fd56573dcca79555f7bde305702f78a236c12763dcc2a03a1568155c3c981e9d5ae91d4f0400459723ff8bd9a84a204a3812901c4e0e2a073301cd00ec20ec703b503b6c1dbe877102ad17b681d3ed5f5b20d3d9308fd5ed503b2a2ab808603dbfbda73c9845750ecf8218097b87ff033a80d2809a66af904d48200223b91ffc5ea54433810d010d60710038a01c681c74072403948395d1cb60404023c81568bd728aaeadf94bb124892f260bd543daf465ba32e90ca40caa0340834381a34066e1ea9b022c29a42168bd4e04300e250a2a4250cffa8200223b91ffc5e8d42260226811360711073381ce40e780e86074781d290e984bab02ad17a4512765e90901759060e6304301924a7291bd342cbd18748ffe2e0ba236c12765e7542fa02fa80c5c0c5e072f03a6c0fc0855a2c7c168c5155c0f7e66dd2de490d728d4603752b86851523ff8b8945a3142ab02ab8ac325d8b2f0403ded1c7e076607a7839f81efe8f2e07bb01730904a53b14218028ec09f0513a07772e4a0bc645e432f2721a841bce0e161c8ea1c050d4c06f20595a1659a6401ee6165e8dfe03810383854e605ee5f6c0dd885c12860505bf8619ab6797880bc7486a106ef837f80b2cb7620587de2b86f383858723a8701435301bc81656d3b90b2d0dba436f21a840d480de7070b01c01c8ec1ac01bbe5d95445f82cad0b2cd64129dca261d1c3486a60d8b04014597a10240a600a7a453fa1068bc2486a106ef837f8ac8205ee42e02e098597a36d81bce0e16029cae4750b800701480621a9aa0dc100511de8b2f461d23ff8bbd288270715839a81d8c0ed703b82205c168e0ee756f90b7940b9805ee45ef2d529904a05e2031d0d3380c64a302470b223f8163e06a172e308ef4515230e9bb18c62e2eea216000facbd195bb0217300a4206f2480621a98086005e00380944e823eab7620ef304014477b18e10b985dca44870102810342c1f1602d58d8477a30e9bb2489fb027f027fc1cec04810483818a814548430289d0ee941dd4c5f8427c176b876d05db52ed25cbb8597a36e90dbc86a103520379c0e00faea08028b2f4535814d8508686a103500379c0828bb5e16ad040142a1029f914f48530052f976550d4206a006df81b881bce041442a08109519fc355c1afc06c6436504014477af261ba74089f0228dd3d821853a58200a28a91ffc04442eb201cb01d2c077003d083d9c0fa40f7b56f90b7d80860531342908415c1f2c8b1a0535148691656a88c42a80377d0de286a1035201b880d545d6542e213645084a0866420a89ac690f54a213724100511dedc802eaaa104410dc043804870243c0814081a071fab014583e55b5ab1b5d46473d83cac1eb60f4f56fb0aee50d5286aa47ab21a840d480b1a035c01bc69f7c100511dedd33444f81144090a0486073f374e80e828b1a0535056e8374a1ba90d420d4606ff01bd01c2eae0a11de8c3a6e91216081eecb76046efa1bc50d4206a4035001b881bce06de084789b91a5103e3e11de8c3a6e52a27ec09fc09fe04ff81204120e062a07973739d0ae2079a43cc229a816345cf202a1010c09b065d074350836fc0dc40541290905548200a28a90a840d5706bf01b181b360dba06ef81be81bfc0a7e453d22c9d16568bde441b8297c0acc05650290d65582a10423d0de88dea4218035180d480dc6037001504b8b21552080285422e5e3731d172c05c80847a47d41bce86f446f5237ad0f3484300350835180d480d4f053502c68ae9a0dba06e301ba80dc00d4e0593a29ed0a82053002b20ed6420a42cbd0f348a6a058d0ecc40860574d2b8c229f91b74dc481b775caa1ca681e690a840444053502c6872e286a10357036fc0dc406e4037481504156e05545dac84428847a379d0f3486a1058d39719e4c1725c0f7085710218170689b6c4d831e518237d08e0d6b02b5c1584ae0c42cb90f72843026c19720cad9e0eee6e04362b0087833372c50adb850b30454344ab82eac19b4b3e143293d2285cb01720a814423e08028b2f4413838ac1cd40ec6076b8205c081c0b4703b32b7d80ed08a6a058d171bd086171720a8404442e332de490d7086a1035481b600a64aeca11de84440595b486951188ddf45e381a840d5c4d1272dd5c581bc91486910ed70220a8406b8435ca35d90d420d4603530377c1b8c06e10593a1504699c85e2154f05702e2238f88350835181bce3eb9772b5c376cfda19450ca88cae4329032a8195e0d2e069b01a407a82b337b8313d416e0d170a1666e868e468fa1a410ca40caa0657819800ccc0cae0200370744774100111dccbef4329019440cc8068e2e0c21a65195e0cc7046fa11c108a957ba0d34865297df36e3835f04ce2df232eb8080288ef451536de90aac0aae2e03221b808700e26471fa1286c46d360caed8223eb7fa5bfb039901d700eb40754075783a9879303aaa1cd459060ea104014477a28a90a840444025096419104c0485024301d241d36081b0241039f942708dfe435081ab81b7e06e2022101505608c3ff80e580e96075b36f74b6f48556b3090ffea6030ffe07ff83eb81f5e07d843ec81f681c9c0e4f03a281d180ed80eda03ce03ce80f5c0f5e07cd81f38b71a8fff042d16df511b62ef94328a32990ca88cab465721948194e0caa032b032bc19f4068a069701a7019ee0666069b033bc0d2038e52dd6a2abadbe43ffc1eeed6272b110b07c72023f102dd183ffcaec968aa1454861c47ff817100b98108f47db2379d6dc606a12048835a8b66684f604f783c790f0ccd95678b9421515cc8b070c4d0b2e61d1228bc71cada53433221999a27486520655033680ce40d1f1accb0e90666f389608601d621ffe4397b5e70a2a47ff03ffcb49c5af32d9383ebc0fb087d903ed01d181db40f3a07af01f380eb08f775ec916cb4b6c00fb6427c9589cb1e24c9102e63b438477228a90c388fff199b9589c0fd0d8f12b1113244583e39012af6afc4042ea905a177ca1a900ca28ca6432a232ad0e1806520653832a80cac2b82467d034b80d380cf70333034d819de0de75c728db8c0d420d6a2d99a13d813de0f1e678e87868200b6b3408ec8a7e453fa14d912f428a90a44052421cb21c31ac4e7ef214548ffe02a116bf00fc00e9603b801e841ece07d203ee03ad91ef684a128b7a1488a27e8c9a0327038591c2e870c470d2386da626d6270350835180d4806a606a78216855fc0d6a06dd0375c1bbe0dc606fd0351c0dc20d7702a0d2d48477a28a90ca0532d2d7a03aa90ab22ddd0fd15627b20d0a2a47ff03ffc152c5ae8474d81f810fb4875c43280156ac83428a91ffe5ad742910f76db5a0865003ec8f648b59cb8e54332219990ca40caa066d019526d7c3ff8b5145a8f2d6783efc1d6ccf3d27405313ad5e13a029d8423bd1ffe0b960847a379d1bd6944d43508353c1ad406d806dd0353808ec87c848a8811a0244c28a9b56e874903ad21286d28c28a9b5668ea64250da5e8477a28a9165eda924290829180942093e025001cc80ea80eaf075b812257b24055a035c21ae9727e06a1035203ae91b740dfe06f50ccdc211e1d9345ef217b910b40a7e50b58a7f82ad15f347b2568da1ffe0e6a076d21d41a23f641a1ffe09371c72a19910ccc86520655032dc19b40654068f969d1b4f28e6a076d21d41a23f5efa1ffe5a6f43a483ebdb4a21d6a1ffc0fbf075b33cf45df34c4e1ffe5a6b43eca156abe6c28a91ffe5a5e2d3183d78b4b484de177e877aad3096982d2d4156ac78c39ecb4a21d521ffe0e76079d34c5075343ffcb4a0074603e70bbe4b4a6d286a27541a542e2419b82ad57be977c9642a9bb4100514548ffe07ff810401c9e872c4397019407b245a3a5c72a19910ccc86520655033680ca82ef91e4e5376ad1b038fd0ab258f1ab195a3427405932999b821f8b20f067211b6093b2cf1a1848b456872eb3f15a29b36f3ed614fd0a2a6d12214880ca00430a6270c3a6d0ea2f7c0c5c0c5e1ef9167a87bf430e9b42c8c5f031803eec7be459ea1ef50ffe2d0721f490fa8055a03f42b7e0b3d43dda1ffc5a0607df83a580ee007a107b3810c2959d68111e8f67e2b4048e9ab3f159f602180dd70b3fa5274b3250f6bb389598f0fd10400442f0216c204410c07b254b0214548a46028f01480137604de1e8e16798b3d456272cf4b56b03f4410c295d5589c0fd0adf861bf0f6b02ad0f7c986fc28a9165c8ffe07ff8f76cb3848bdf039703a681ed607d407dd816640b340fbf43ecb671909bc0efa42180d555498c0cb7465d2194819540651034902e39802c10c07b24599242ad554787ff03ffcb370072c03d081f480fb0d3a55ef913a007bdd66d808614ec214548b2f461d366750b520be702fa0316c0c5c0c5e072f03a6c0b4405a50627831581f8cd9a3426f473d9ef9015680b980f7e42180f64aa34c10c0a27459332b1381fa1b32c5615b3250a2a426f14c785bf03bbaac4e07e86aa455bf87ff166081f7e0f6628a0966111276598529d2b3a01907564b990743ff8b20c3ada1454d9012c91a236c1276592d2cba03df81e5c0f7a2af7965d509bcc2e6086157b6165c861c6c9aa2f7c0be20be603b903d1c1ed607d407dd818780c42087e0515210c07b7e3cd2465ba32e9197686520655019580ca20664067b0198819fc0d3f07cbb6535a84a3d412b21a29180a3c0520026f30b5851523ff81ffe07e25c750325cac868a460290013781df4b00569d7017100f248c1b061b238390e1086a1035201bc41656d3200b2d592e02180dd70a27237a66625144eac89c10c2c8641001165c8a4e0527814a0100e040607a72f730a7f8de9ab206d91f4753b57dec8352eb8b20c0eb7043f144b07b245907289c93128a2745376044ba32dd19768652032b0337c0d340cfeaa09375c1edf8ccdc3b1ece9979393da75df30a2a4250d7be82bb0f9783b3157c6ac0c2a58b1f887ac16cea2ba83d5563dd0fa82d9d45750f97857507cc96fc32eb97b240430049d94b01c7c428a91ffe09b60523014700a3c052004dd81378b1c258da439201c980e8807ce6bdf8eaf87ff81c701c760e7a03d723a9dabf15efa080288ef47ff96021103e041002088219c086c086e021c024380e220e3603928393d0e540e560397039780814081a0240024181c4c8e2e47e3a3f5d975c58896c489360cb15833372c50a255c09808cda466da1948194e066406730e39487488a076dc3068e468fadc590ca40caa049d0281c0ce40cfa069b1324c447cd669666e0cda466da19b90ca40ca70655019900d340ce6033f0e3946dc636e16664888f977cb6025155c0e3f472328b05163434c70dc50b2e4597a18710e60d31e442d0bbe50ca28ca6432a232ad195c85cc03290329c1954065606579172c0ce406780342034a819d60d06069b033bc0d2008eb423b21148b0128aae0222838fd0a8007e447e7a3f690fdc8fdf43f8b61080e42d81c6c1d21a841fd686e203720379c1fdca2c11cd9815700ff08b5643fd22d5c1fec8ff7059fa3fe80fd2896b246881fa90c4c8abb02af017582a4c2ae8117c0e2f425501404139c84ca61d214bf859722cbd0c38d81c4350835980d9806e206f39604d458239b303f92236916ac8fe6427602d5c0fe809bf059fa3f3912d648d10270218996f028c66038421a92b0b415080d600dd706ef8383808c28596461ba17f82c4c2cb9165e86c103710379c73660b56425d02d5c29f21f9a9cfec7e21ffe58012bff2396c1d3607da6bdf875c87ff83b69975cde361ffe57c52be595fc90e20071a071d039390e520712472fa15f0a38c3ffcafae0faf03ec81d140e8c079c079d03d781f360fb643ac21de9a274aef958f0819450ca885cc21748194819540f77465b81998155c087e7b4331e12bea34c7039955ef8ac54075a075701d480ea80ea6aeb90e9a2bdf0eb787ff81ca00e900fae43acb4ef6bdf43ffcaf7a872803a403eb90eb28af726f5d11d8200a3ffcaeb057a34413011300e740e8703a321d241d343d36039931cfd0e6c8d6a43508379c211e57a8454b4c42873f22ab810fc2f161948bda087ff95e7d1f5ed7500eb50fff02a115d8c0fb2074503ce03ce81ebc0f9b03ac21de9aec81ee543520357c0d7406e006e381504aeda885a177ca32b9195e0690199b95e081eee8aaea1930fff03e42111014d45776053f2423d17ac144d4555211a808d0110a080288ef46dd236f90d4206a60350035b87b5a23aea760893a1c72adc580cc886664329032a819b54b061fff0e5eac545750075701d480ea80ea625d70f260a68e8aae178b30df87ff81c400e340e3a072721ca40e24cbaf9d1d0a2a425082bde993423bd187488db049d81338ae528582039201210136e572c1f6822cbd1bbe86f2435081a980d5c06e206f381c04acea108f05ef3360c79463cd202382237d1eecd6b01cd98fae43bcc28a909bc57160ef30a2a6b89226d809bc57182b8f21c59986c491245570ca3e71054ae8ae348aea261b0eef9e4c15c5877741c681dd4cd831e51811c1ad60237e1374570f438d56978200223b9adea843404358101008f2088f465ba32e90ca40caa065f01a040d3406621b718237dadf64bb192250aae0597211997b54d41945bb8534ab4f830e9ad428aea2b219360c79460470446fb5ac01ddcd6b8199b95b49172c05c80847a47d41bce8dea435081a901aae06c606eb81ae80d88070c1bc90261c790854120595b08391636dcc6ad9e07b8422a36e18597a30e9ad7c86a106ff0f0dd17bc85ee5dcb217640bb006ba46bba1a901a9e0dea070dce13835c038586f243c84437921a9aa7dc10010d20b716465782298195c088f4210840882002223d084256a843482dc59195e08a64ff30400599b90b086dc2897f5a1a87dec66d5360c79a41ee6152c3c98661b0f505ac243ca3023821151b77c23bd1874854204fd827f813fe04810483818a8136e3ca326c1811c179a404520797359ed0d4256442b392423d0de88dea46a301a901abc0dc60370567782a101ab81b7e06e202a095919080284440212844286ab835f80d8c0d9b06dd037381bbe06fa06ff02f790bdc85e02b32086d1cb8c100514548b2f42a11594c0f348a6a058d149ed14f48b274290820dc16d4056505db213a50d942cbd0d4a8d4e43530353c0dcc0deb05ab22da80b680a7a42b5229a82ae48b043cd4198aa1142ba83cd42ab86eb9551e165e8542057782cad0b2cd3b94587038590e1886a10352037380df40dfe0372837a80ab8108f1f6a82f79176c8a5f02da056a851521cc5abe755fe1ffc0fff18cb8ddc50ab01f620d7086ba46bba1a840d480d4f06ff037a81c36ae0a14548ffe2b0987dc82a14aec87ff9508c7d7c1941c725360c666e868e4329019a00d080d26020023ff8666e85c6068fa1a416e2c8caa0657824e80b080d0606570223d0a80043c02042296c115edc5215ee3a9e1d4e85760f5505761d9f05760f930af70e630a1e177d0eaa42bb07b9857507b99c4f047e87ff956fd126e049c049d8146471caa1f31bae019910ccc8cce4329032a80cac0684032a0341c0a8055c503ec8393c0e8c0eda07af01f381eee87585c808b07c20b44c912ae42171012fe84c060c79f62853fa2f790a58f392ab86d3340ea1558c0477b4cb05bf15606080288ef6ad0b567dab6084100208821b808700e3f4847a39190de8a2c146a30dc6aad6a1dc8137551aaab56adf81e9f55a65bb02377d0d420de7211f09ba1bae0f7c80f7c0e7eab0b55732acf026ea9d85566d0e4c2df81eed09ba1bae1565d1cf6d2b60802d58842080102810340e3f56028b07cab1888db1cca0e46851523899094204ce4517532b2aa4955f8ab0288dbaab90caa03315425851523aa909434c9a1874ade516f9017b951e205e203192386d1a9e0d771bc93c9087ff81cb81d34077207b581f500fb287be5dd8ab7945be405d402f7226dc112ecc4a02f001788196eb5bf432902c180d046bf6a8d455482aa4828a95bf052c0289d11785774a4e09427c027b81e0c8f1a52630a1ed0968050c2073897b96fc0766a47c0f2e8477a30e9152c3dbf289c8f349a2640cb7432e232e9197686520653832a80cac065103320337c0d020d1a034d019a419cc06800342819881a2c06920697833f8aa1089fb027f027f813fe0ec607a381204120e062a062d0f2700f4c85cc03d32ee940f3488ee451523ffcaa1884f804f701e011e2ed42242b9211586d84eebe1454ba474292ade09f29551fca9f03c9c289d01308165c887e0ec7afcb90b742f23459fa2d6e9d4c1c040bdcd48b17bd0b2e430e217c00be2077202cc816680c420400451523ff8a9c407e245c70ee949c12897f4260213e013dc07895ee587928597a30e91f2ed42503e2b529d6f2486b8435ca1ae91aeeb9330350835180d480d4f0354836e81bbe06fa06ff037e81a8e0dea070d821f80bdc8bde45db817509c2a04014597b52d416acae8d053702c9d14fc8a7a42c5020dc153c8414421005348597a30e9088805a005b502f3d14f48a7f4323029bc10cc8b27420a82c19812c23b9786ebc84435081bc91bce0e16035301c040bdc8bde45db81750722a087e2a4583be96114b0054280013250994897704ab093901356cc4b5812047e861d217640bb0063245df82cbd16ac91f506f522cad0d48058e21370b2e430e21710833885f002f881dc83ccc85cc02e402e581bd487e248fa81a900c2c8571035d03e5d0f8ab792790905c483393dbf1e69232dd0ca406511e4e03f198e06861947072383d0e1087094350835180d4806a6035c01bf00db206ec036b01bc40e000dbe1bc901659165685ee458301628176e54471ef90f7e8477223bd14548a961e69344c8179e8cb7432e21948194e06640334950c1161e048942490144808fcd3b303c52141809f01496080288ee42a1016250914047e421f02a7914cc0a7a4f650a7e82b88e271c5541569c724100111be847042320231c11543d3f081106f229dc8b2b865ba32e90ca40caa034701a681a5f365611de8a2a42a1014200a12048942c481638595447d41bd4c3c579090400459722938149e0528071d83ca80f580f5f03da026ea9f8c23b9196e8cba69ea219481954043e0687019881534892711bf3df229e50f4e9bc90b2b847721871112e8cb7432e232ed0ca40ca7032b019901a1c069a033481a1419fc3d5a054722a3d7a0e3d4c03132f041122c0a07246c21905f7a423b9196e865c465d21948194e0caa080321a140cc4faf20c38887e044b232dd0cb886520653834380d340685054da17787a0e189a0fbc857c0eb34e21426e077e8477a30e9161c0b0f031921640244c229c0a041232904b38261ffe07d9874508ee4286027790a3488c7a281061c689ba28787a1a189a1ffc0fbf03f001cb01d2c077003d083d9c0fa40fb703ee01f85a6f00eb644dd14e4ca71453911ef70a2a4290d31387ff0f7c90aac105708460acb84dbd49f6155c3eb3443d14c4d14548ffe04f7013e00f2287884232026e8096c3dbf1e69225ed196e895a7e150a2a427cd313851523ff8126e093b028c8e3950cc88652065b94da4a62687e1427c8eb68200a23bda642534142ab14d1da64a533429ab94c99113c089f0242812180e920e9b074f21732471c100511de8a2a420882438121e0e56072f0102809000730471fb4c790b9804f9026f43ab83ae03a980eb40754075781d42345d4cd80eb80ea603ad01d501c4c0eaf03a801cc81d548559792153252998a38ac1cd44deb0ecd08ef58cb94ca8a64c848502430f7c873f428a9a63c84de0267212ea6f5d10e839501d200f624dc20f790aae9c2d0b1b02c74dd08397144e8717423bd090a048603a483a798e7e855a02e645cb82ad511687ff03ffc1f7e07e0039603a580ee007a003d083d981ece07d103e903edc0fb807d8698023ffa8a0c15d87cb428a90a845210430914acd0a480c9a0327144fd1c2c8e174386238691c3686a106a301a900d4c0d4f06b5036e81bae0ddf06e3037e81a8e0dea0370835dc0a8209b707ff14afc1ef6d2c842ab14b501d6c893b26c183ff8111e8f96443b22c18200a2cbd20b4516d023b29b91a2c40414429b0f70815548b7e179d375c29602127071caa1f30333232a80ca8f272666f0672155c3dbf1bae14ae512764d8379a50ffe075b2432d20b43337275d514787ff149bca5428937049d024ec0a3238e5475b345bc0cccd11d47bda32a80aac3dbf1bbd8347de4e426e81ffc05422942ade490d7086b9435d235d90d420d46035201a981b740dc606a3837a80dc20541293c21558155c0f7b537223e590802d279458333377b7b0ffe293c21558155c0f7b48460acb820ae26e447cb21005a4348a6a50530ffe1bae0f7c81ef6bdbf1e69232dd0ca4065179390a2a42a101710a44e8937051f0291809403792435c21ae50d748d764350835180d4806a606ab81b180df20dc606f501b140dc2054104dd01001165e8ffe291403ded7be48556291e81df11f2c8b1a053508b05154e887605bf0223d16ac8cba45ab832a84d40866e020135998597a3ff8a46609871dc8a2d9817348a6b05bf09a68553c3ff81f2c8b2f458d029a845828aa745bf0135816ac8b6677230aae83390ffe04dd148441ef6b19728b7a24ec9b07487aa425486a1ffc088f47cb221d80a840b1a0595a377d0d420dbf037101505160c21d8447c2aba894428a91ffc3ddb03f0b45cd098851f5075b212849bd60f7b45570facd10f451fa428b0146471cad1390667219580ce2db12136e3dbf1bae02cb9a3cb067214548b2e47ff024ec099c09b728e6a2918a3a651e107bda2ab87b7e1d935f59add707e5c896a02dd1449c4bdc3ff8155e2b2e28ed21a900e105196186f06f1038602cad0b2c8b1e058f92aba1d7c3ff80b881d9307bda9b79632e42321ffc51c642e209b793b260f7b58cbadf28200228a90c388c3a47ff14618a34086a4036b01c309d40855618cbaf93d112e887a289c81008196eb76f03290337c0d3404c228d22285c134c89aa425c017780f228626428883198319428a91ffc052568ad4d9687ff01b780e100c37461b21818a3248556055703ded1f2c8b2f5e94229a960843ff87c9e8897465ba194819ec0f96460d81e450970050c023209df851522cbd18748542051f012806f2486b846bb21a840d4c0d57036301be81c1c06c5061ba261ca2e0ee461ffc4d98426e077c82da513b87ff137ac75b41005165eb197082d09b9108ecd162020a3024d0a6c515b5be108ef42a1022dc08bc048942c482c7c2ca42d9c53dc23b911de8a2a461d21ae80d7c06d60386014950a0005080284812250c648492063d0164008fcd126777704c044bfa1e219d364d9d4234879185750f968503847e8515230e91934064e0c650c6f0bb504c497550cea68980ceb8477214580a1c1f90112d058c0a9d0d0e4687a1948194e0cb70332bda89ed393e945df23dbf79393d929d3d05ae167f08ee430e33e707b5e8626465ba1614f3443ff80ab41dc20802d116441383b781dcc076645572ef687ff144390ec20ec703b503b6c1dbe8771a0190a2a4597a30e91ffc506342d482f7c17ce05f405f502fac0c5c0c5e03a603d181ed40fa707dd016880b4a0c4f03f023df9155c09ba1ec9141b0a1c2885a082d2f6fc0d4086a106cd838380c340fc6599b93ae80980bdbd03c5212a41df6850609d108ef683f82cad0b2c8b06286703f190c348e0e4384a1c290d4206a606a781a801b7c0d6f0475a53a423b428a9666e50c8426f03bed10fcf68208028a2a42a1142090d4806ba036b03768a152078a6857079b13cca05256714216250a0c0d6b445f035181afe06ce06e7813a90ad4883e096508ef4515228d809341015403708ef675d210b85df28651465321951195686520653832a80cac0cfa069701a70197e0cd7067b819981a6c0cef1c728db8ca10a0f265beca35a90d420d9f28442126810fc046527d308ef4f36224bc4f3418719e2e4f120c4d08ef4865a24bc8b8c1bc10de2cfa366d7035180d4805c402e6136380db206b6036f0432d1f8c8f26423b211489ec44f580f1508ee45152187109f209ef027b03f190f14cf311e4d0ffe282da2ab81ef40f4f07bb03cb8a0183dee11de8a2a461d23ff81ffe05422808a122009f409fb027f01ce41e540f2b079b83cf81e7e07a147a381204120e062a0797226e87b24502228132148009f209ef027b1405d265207a6478babbe516568596599b819450ca89fcf4329032a80d48068a0697034d81bb436e302c4b365515742b9a14549ee5435201b5a80dc28a910b4105a435021a841b5450170292a137813762f1662050a2a427c827bc0f4c8780599bcebaa7f593fbd9fe84ffc267c028a99d1ccffa42900416926520d4746a722cad0b2c86a406a7885a40e184e2a46f5908f85cd81e7a785c28a99d1c8520051b827bc09ed3fca0f2807b19fc913290595b3fb02cb43ff80f400fb79fc94e7e18750a2a461d23ff80e780e86074793c103a543ff89e160fbf07b303d9c0fa207d203ee03ded9e7a4f8903f0b3f2520b486a046a3a35390d4206a406a78377c1c1c070c06f582cad0b2ca6de875f4fc50595a16599f253f061bbecfa343508379d36f423bd1874cfb346270164047684f96435081ae01bce0489536f024788b9611da11de8c3a4319216209f52a6de46f5251350d48092f440908ef61d7b172c9ee92aba0d1cbda51a3f04014378a431d0d4806de0865a215c53f41a691a6e86520657832dc199ef6861ad40dba0475a453023b438590e188e1b435081a901a9e0d6a06a3835dd793423bd187489ba1ec90ccdc9edc86a4035d01bc40e180b2b42cb33a7910b44f73031933dc50b1006a10244a35a8125e23ae1ffc0b1b1f2d0ffe26e8216387cb43ff81a8e06b6036d01b782196905a023b211489ec4078867ac4d9f8200a2cbd0a844d9d445d822f810ae0a7b453f22d9c299418719d74aef94328a32990ca88cab43290329c19540656033c033e81a5c0cf70333034d819de38e51b7193c5c0c4c85f805030185109ca89da0a3508ee4515218711ffc04f904f7813d80fc2878843c8a26e87b243337275d2bbe50ca28ca6432a232ad0ca40ca706550195819f40d2e034e033dc0ccc0d3606778e3946dc64f170313228189e24851a42c2bd2a85972303c835c861444b73ed98597217e0140c061446372182017542cfe14548c3a677f93b8d0a4c07ac03d813a390a400a3704f7813da732c28a918748f6b03ea03eec9d1c8520051b827bc09ec13290595a165942d22175435201ae80d880d8f06cb037781bee0dfb0386138a93ccc85c805cb4e538200a28a9165eceae4294814a81eb40f5b03d903d3d13743d92275c8ef389d6c8f6f44f7813d8666e078243c633ae910b42ef9453da1945194c8654436f21948194e0caa035201a700d3c0d36037882cad0b2c858a05831fe79edfce988515213789d261dda779c4ea047b7a1a90666e06de053da216a74f53a20145489ba2750a3e781ef4b8e45ec9021f809bc3da7177c8f6fca87533e2747423bd9c2230ea7b7e04c0674a097fa0c7b06891274ddee26029fa71bbda24e844bc25ae712421f87b4e2ef91edf8f2725d5428a93dca86a42744a137a3554f52e205c28a90a400a3704f7813d871c81f7127328c3a977ca21f9ed3c85a442ea86a4035d01b101b1e0d9606ef037dc1bf6070c271521720172c108f46f3a1bd10d420d460358035a81afc0dba06b3836de722c4ca41656859650b4885d50d4806ba03620363c1b2c0dde06fb837ec0e184e2a42e402e58211e8de7437a237ad0d420d4606a781ac01ad40d7e06dd0359c1b6e0d4e082d1390c130e8652080288ef461d2f5e49c6e04894593224780c8c0474446d2215899bc100511de8c3a447f01640125e0632423a22c3808c28409020f014e453dc30e97780426e11de88fe7b934baa1cd71f63167f4c4a04b507bb6625d2ea83bf421f808928cb7465d219481954068e03370d66912ae130210fcf6be0bb205d8031922efc5ab41ae80de2070c0595a16597970849a7983087e7b0f440b4352037a80e1138121f4d3112165e8c37461b337c09bf20b2b42cb30ebd1c2c86a106ff3951861d2377d0de486a10353038580e02063246378bde861d21910190e0b2b480405ee8200a2cbd1ffc0a9626e1214a814ac0a57079583d6c0f640f6743db020780ab20a2a5a56b374913760bd61252a2c7c16568aa7652e8ddfa6e607f00595c23bd187486b8070b104a86efa1a840d5c06e2037483d5908883d431eb081109160c2cbd18748ffe26d3217d017d407e042ac81f3116342b8466218b2b869721a610ca40656032881a3819bc2ef979390ddf4378a1a840d4806a0035b01b7820b491961ffc4d7c03b801e840fa407dc18cbcd9483c8a3ffa6c7c10051a8e06b6020a222ec23b43ff897541df20a0c1e22832630ba565c108c082bcd85858d029a958d423587cb423bd1bbe86f1435081a900d7006b60244a233c475d2b0520b4ac76196e8cba4329032a80ca2068e03373c9c8200a23b914548b2f42ac934b50944094e04a78399c0ec40ec603b203b581dae076e076f01dc8102e040e1bc6a87980a400a37027c827bc09ec09ba0773a3af91d7ebdf2669c0143009684d4b442d022385df2a2f34328a1951092406520655033e80ccc0d3620b2847ea6a1025fd49c205c4199ba17b91a3c8d1f45dbc0dc866d219b90ca40caa033201a680cfc47271b7190591b9842f1c400009af4364a1b290d420d4606ef82cad0b2c8b1e6d2309ba051522cbd187484ce267ba21689a2285d205d30e3910a402b630200a23bd08880b2b46efa1bc50d4206a4035701b8821968aa74555a215c092c110a11de8c3a6648933e0792084810315086d908028a2a42a10148009bc1ee5435201b801b8e0dda0378837dc0a82059642c4a8de4470edc76998828aa14548b2f461d33321173605d102e90317c0c600e8f076d81e780f600f9e07dd818a071c88520026f03bdd9754cce042e215028200333608cde897f426021a4112d4095646090cda466da19b90ca40ca70655019900d1c069a0673019f88e4636e30ab92db858639069a1454cc9126600f2416ec09f714378a1480fde423bd14548c3a4244013e813f604fe04ff027fc0e720761079503cdc1e7c0f4702408241c0c540c5a265301e9909f205cc22fc213789754bbf21454861210db332210a4004de199babbf10d1c8d1f5b8b219481954093a0503819c819f40d360ab92db8c8638146a1bfc8700435081a900d400de7036f04168211e9b9208028a2a42a1086d90a4004de0f72abbf10d4806e006e3837680de20df702a082cad0b2c8b1a02c4b31b11bce8deb43508353c1ad40dba06a7041691c042cbd211e371d42d008de514be105a421881a810d4486a106a3035a81b740d67036101b400e0a0a7a425d030780aa204f202f62f6ed1e2e85d4045f012d00f00897f425501404e114fa0420041a110d0a86520653819900cb8f6a297541de27a10377e080288ef451522278113e0e7e439921d05163404a1047529a88595c15c261943ff80fa285590f750400447732eac979a4c1c421a011f011f40aef057b81c810e24893b0447a32dd19748652065501a380d340d2f1b71c08ca5e912ec0893a4bae65f20f50597de8652033201a080d10068e034d01500156c340f047722cb908fcb8aa0447ae3d9124c092a024a022ac14b64bd1446fa2c1c0cc28cc74653832bc0cb20685034481a300d3249eb02b12dbad167e8c2602dd45938200223b9196e06600447a11c111be88ab022a01084124c4052080088ee428c0db8d87d4869a469b234dd0ca40caa0657819800ca80ccf02382237d084209267ba50aea1f1d0a5b0455811c14ee81586155d2f2e15ee3aba97600897465ba1971197486520653832a80ca20d0e03428198897624bac04772187115ee4bb542bf02bfc1d5cc959151d4bae42382f50508a8e2aa15d41c8a12772eba15ee1c4a15d40af70ead3cdb7ba10aea0e8108ee430e23ff87bb648cf44fb01400145e051805158281c0a02050424cb326c90aac0aae25c592e3508980711073381ce40e780e86074781d290e984b8c901749bc97130af60e9d0e5f457b49129c7c023b91454861c47ff12b6096b6072c074b01dc00f420f6703e901f700fc28f7b43c42b7c895ac84f8136f12af9194c86544655a1948194e0caa032b032dc19ee0666069b033bc111e847e4313226f8124c0492063d12ab8186cb7810303027783c8c28a9165e8c3a659522d3c0b5005d102e902e9818be0630072b01d240b480c5707df23de971c88f0f42e6029180a4005ec46ff21c010e0286a1035201a980d4006b8037101c100d6c07080379030d9186e85964595a1800160c2f2602c502c7c16340f8743ad2e000308c23b911de8a2a430e230e98c5c4ae94244013f81c6e0e76076301204120e062a03d323cb90f0085cc027c117b095d44af207533293c111e8cb7432e232e90ca40ca706550199019ac0cea034101a380d34068503310345808fc85400313218711ffe4a1b02372237d1256864004d5215c9131c0abe055f854982a10ca643dca8c374352018001bb406f1481d4ada11dd0a2a6570238ac1cd40ed70773a3af90b9804f8891108ee656eb2b6c3eb423b98c70caa44328adb2432a43ff8890a1f8214548ffe255201cb01d2c07d207bda1e215be42df6027c09b78957c8652065b83368111ecac1075b221ec94a423ba145484a1082bb292847722cbd0c388ffe033201a6808fc86264249031e8955c0c36461ba2ffc16ac860c1f2d0e0e4707a1c210d420d46035201ae06d2206f11bc905968200a28a90a8405cc24f312a1d0e4c074407bb2dd810f0ac9e046efa1bc10de284f80350835180d4806a006f381b640dbc07081372230dd106e060005ff85328200a23b911de861c652092950111e8cb7432e232e90ca40ca706550199019ac0cea0677033d80d04069a0342819881a2c047e44df015000c4c892b4320031f813bc3497252e221b808700e3f4717a1c611c8cb7815160a38390d421b8a1ffe49e142372237d0ae48abe02a4a26384d5423b9949d292e08fc866646554a0384772dc5890fa887b3cd308ee451531bdc8d16c9e1427c838fd0878087b1b8b4a2e8200223b9145484622506a38fd1c5e84f8233e229188b963716250d91a2d11d484522516a1084124c1e698b21040045972223d196e865c465d21948194e0caa0675019640cdc43c0059fa255c0830097b42110408859732840111e8cb7465d2194819540cea033710f008a862cfe11dc89260f34c87d84773278594048926023f219910ccc86520655033681a3f21f6080088ee45972223d196e865c465d21948194e0caa0332033a80d04068e032c81a140d18066e023f21500118c040861e0a3ffc175604ae02a4a6dc420c5272c165cb716059fadcc1f5b52740515428a9165e8f765bb021e151bbe86f1427c01a840d480de7036f01c2014f48c374535b343a37b91a2d901284f922e5c73f820022cb912d6373004bda25fd098a082f02dd0269d08108cea421e01948196e223e1ffc0afb039283a1c1dac0f3707ad03e780fa28fa78e0b0897465ba1971197486520653832a80ca20cb6065f0199019ac0cee067b01a040d040d0e034701a681a760ce6034001a140d1806620337124a971f1264a1ffe0e4e03a283e6e1d14100111dc8a2a4597218711ffc493e04df1254915f6057e057f02bfc1c8e0725074383b581e6e0f5a07cf01f451f4e08f607d5a1e1191c08a8e42ad0173009f005d405d592094167ec80902dc83ab992b2c968023722afc105c297a165cc9624533816f816f604ee08cd040042a622a69176e042102f621021734c0a5b0f83040042382237d105c040842108211a46e4100111dc8b2e430e21899928884340435021ac928a0b3f42ee1022c54dcf538597423b908fc8b16021f024ad0bbd06e2080088ee47ff011301134089b03888399c0e72073c074303a3c0e94874c03a7211b80ab405cc0398b2096404c18711ffe48ec03133247d0e220739074301d150e9cc8e50e7d0fff248dae3e01c9d0e8a11dc8b2e64890150008fcc9040547a2eac91f22cfe1ffc0fff043381c400e28071a071d01c901c9c8729072ba396c1c7cb197793108ee423f323e4165c8fff059faf48917560a5a043b81618d82523dd442c38dd6eec100111dc8b2e45bb816e80b780b761eab032190810b8f691c90fff057d81c941e6e0f9b47d5a1ee915ecf7ca124e109214548937049dc6818477218710afc0aff0a9108ee430e22bf815fe2a6a11dc861c4313211f909188a862413854c85dd028784d5c3ff81ffe485b03f00395c0e58074a074b01dc00f4007a107b381f440fa407dc03ec21f8571e648ba42ab122a58cbc28a91ffc48ab42908de490d7086ba46bba1a840d480d4f0707037a81c3626de7bb948a245570facd10f43daf465ba19480cc838e579110ffe07bdab7d85be43df2482b89b784dc8905a075b224ec87d484006442010f09116040844ab0263d133c486844bda6434332419450ca886520655033680ccc43bb90ed0672467321948194e065103470336c08008b2e421e1150c08108b3f44ab3f86859723ff88748087b021e12184167e85b904b5921a1721007c45aeb24549cefc10018f0e8408432ca2558194e0cdb12f7068e434821948195e0658065747878200223b9165c861c47ff9209090028867021a021a810d6047c047d01c400e28071a071d01c901c9c8729072d8397d0ab40af602e61209490120712449d8223d196e865c465da1948194e0656068701a380d340ce6067f0f5740992862645d582cfd90563c981c7d061c4557017700a9c8642031f051aa4070a2a8200223b914548fff02260226811360711073381ce40e780e8603a2a3a3c0e98074e42ad02bd80b9848082405b20350a43121a9012480a0e633c980e7d0aae4cd3480414550a2a449b824ec0e6284f90a38a26ededa43ffc8fc60faf03ed0393c0e8c0eda03ce03ce81ebc0f9b03e703ed9874485cc049b824ec71ca875858f0819910ca40cb723f3215580ab02f056ee30fff21748e1947bbc28a98e788cda466da19b90ca40ca70655019440cc8068e032c819a419cc0cba23e0a38ac1cd40762076303b581dae0ede077303b9d8cc0472702ad01730112e888f6244213e48f0e1d4271f00a2a4597a30e98e7a47a445a7817440ba40c5f0318039580e92079e07cf018a01f7cc72302ad01730112e888f5c72217b1148c0520038021a908f0f1c0a8f388937049d91e7c0ab51e760f280f5a71cb38658e410a2a624e8225d111e85560557118b810ec478b451d028f80a420a46049f012807a3245ec8c7146f1238b118e18efa84004477221ec0878047e420422558114c04ca42a204188200223b911de8a2a461d215080b98475e471b839d80902062a079723a99653204f9061ba7b950d48087b021e037680de2047e420421659160c0589424621800115c1e02080088ee451522cb91874c68b427c9172c8e7e468e471fa21ec087843a4023f21021167ebd5b04ab016e40e4284ca5cd30f6c50ba806a402f621bc40e1805e2116605968200b1c00477c156a242d1b7d0d1c8d1f43482194819540caf065b819a00ce40666065711c4d126e093b18f091c8c8e4e472547a303e9dc72c1d881dace39670ca31978e43079e07cf38e5a38f11c718d141f5a0f28462e8d4b47161c72a13e81c6c073a1e480796839283a1c1e6f107e893a08974447a1558155c4703237f22bec0e4a0e87076b03cdc1eb40f9e03dd2e3e1e4c4e42e242c1d6929f0432e113c089f11d50400421e0db310810c32a44ab026784bdc28a90a420a460250919f00e64edd2080084014477a30e90b020582039301d106ec08f7646efa1a840d4006e202aa214d80828843c238f055a05153199d126e093b028b0c784890a46d34773ade3509f21d428cde0a2a636203dbc1d3c07d603d301cc088128eba4290028dc147609ef027b13c28515217308d7684fa071b01ce80f280f3623563dd0a351a2ab88d4a468a2358a3cdc71ca86644329032ddaaac28a98d528725074383ab909f23cb644dd94719c72a19910ca40cb75e0b0f5a1aaa38e5a350239ec1e56d2b68d14469d479bc696851531a2d09f24696439283a1c6b4e1eea71ca86644332a1948194e0cb70339033ae33bc28a9796c89bb8ce307328cfd08ef4515230e90c62072603a2012101d5e84f928850732427c9172c4754389879203aaa080288ef420501200875638fe165cc3a4150322cfd088c096b874d3c900a388eaa851522cbd169e0e5603a48e3910eb485202a1d449d22d28225d111e8aae043b0e3e232fc2bd8773d12148caa4648457d81c941d0e0f3707ad03e7879301eea14548e2b073503b181dae0ede0773a1730891089ee027c03afd876a3afa165e8c3a631da17440ba40ba607df23de90b9805ec46ff21a840dc4e2ae8c5c463703eb01e9a2f0c23bd8c64848802e611426315d18c10b9914268bd485cc8a790e7b07958eef87b7c23bd1874854222f5227ec09fc0e37073b01204120e062a03d323cb90b9845ec021e021ec8c060ea64f72aca640d480c3743700371c1bb406f1038001504736605964595a162573be8bfe02b281a8477160dba103c05ec820022cb98a864541059fa25ac12f684a904ab0d29572101022145485420292aed081b568dae42cb235180d4c06ec03808e7c02c4c28a9148cfae21454c5e0451d028f8148c04a1049f0128077300e9e87af45dd074f01cc2277c100511de8a2a42e6116bd113c089f02280205811fe0e7e61d5a14780878087b22e5823a88b801cca1ad486b646b7a1a840d480d4f070b01bc40e14059661d78b2b820022cb98a824543073722cfd12d6097b425482558139e840843672e4201a8c0e7f4707bdd38200a23bd1454c5a64205012001c7ec3ab44ddc5988267455b865ba1971197686520653819580ca20664067501a080d340669067344a2a2ada38fd89c2088f421e4590830e21a681a76f426165cc588059fa2eac12ae3eb6026030c904bdc1001165c896b1270825ed12fe8e2f44ab016e816ec04084328a32990ca88cab43290329c19540656033901a1019d60cf70683034d819de431c02a0026f809dc09a7438c213186f0287084384a1a900d4c06f10816836f80b2c8a7a4583014b02a4c100111dc8b2e5e481138428e20eaa4447a10f010f64543059fa25ac12f6897f44ab010210ca286544329032a80ccc047e5a62347c84ab8d02026042cb949c29be042de0d02059fc100511de8a2a4597a30e90b020582031881c980e880f5b0242018b00facb7605e8cb13841bbe86f145230147013763cd20447a1a840d48144207bb221d80d400d66036081b301b3e06e206f381c100dbc0708137221551736622c105ab230d9186e884f0308a2ffc097408d777c70a2a4597214800a4244fc43eb2ede113dc04f805ab81e390f0ac3f2167f04014597b13d50a52052a073d83cade8a513b81d3c07a603981138479a43c901eff0a2a427c827b809f044e6227221e01876a3c5e1cdcc3b50e7144cf4717b0ed438c432dd0cb88cbb43290329c0cac06510332033a80d04069a0334833980d000685069d033f81a7f114e08008b2e625aa19c919cc8ce743290329c19540651032e019e879a43c9021fe03aa91e0c8f1a459fa12a82602a4e145ad012d8139c88aa08110b2e61d202cfd87f88aae044baf558196e865c465daddbc0ca40ca7032b0194419d40682034d019a40d000685069d033f81a7f126e11dc88fb7a090a2a45972e3e0890a44534715839a81d8c0ed7076f03b9d0b984488427c03af9874813015270a16f059fc28a93ca68a4676e904014477a28a9165e8c3a42a1016a417ce05f4062d818b818bc0e5e074d816880b4a0c4f062b03f190b98061947072383d0e1087094350835180d4806a6035c01bf00db20df6037881c001b7c379205db0165916568bde42f6226ec179e8b1f02a88122514f48a7e45879eca820022cb988848f9e07df213380b9843a4059fa25ac12f6897f44ab0ca4508108aae021e43eaa21ea39ec1e560f6f5ddf3c888515218711ffc0fff220622bec0e4a0e87079b830fc188c0fab464b81730885689ee028d2143078dc28a9165cc3a4059fa16e4883c8a4604dd825ac12feb29145570f2403dd42cbd1874b93f2205a1a901bd4070805ab230dd0a34bb6f05fd016d0142e05964595a797c7f3c18ca87d7100211de86f179630a2a474f01e980e600eba4250851c513763cce7b690b2e42a010e9087e22cfe1454852104f7013e087e8bc90438c30fc8717c3c191e34896e49c3040061ea025ac8786897b421e300185573c888447a32dd0cb88cba43290329c19540664067501a080d1c069a0334833980d000685069d019b80a810f561efe8730793143c345170100111dc861c42870287808fc862642c28175818dcc088426521525082d01060d4806ba6f250b2e61d202cfd165cc3b404b587dad0b7426ae14548ffe04f7013e00f228788425a24e18597225ac12ac09ab42dd097e861d230d9186e86447a530b2f5da10ed0d76aa85a0751b09ab42dd097f85d58255c26543ff81ffe0faf03ec21f681c9e0746076d03ce81ebc07ce87290aee0f910a2a60d40c3a8200228a91ffe432943472347d0d20b75c4329032a8195e05560557032dc0cd00cda0339033e80d080d260333034181a6c0cae07bba15008676077a426f013386e2c848a0447a21d808781048420a90cfc6dec4368028d2123109a4041612f70401451521871187485420222014000a0a0626463d10d0c098085c420c6a326c0c648e16470ba1c311c3486a106a301a900d4c0d570363037181a8e06c50370810e40828898702a0814d8133485e91555040047ff0256c105edb161ffe06491b7190a3a0d2c1310111e88ee47ff810f010f6431c0824211f9140e051a5b7183ed90b98431a2195226784bfd0ba020041338851a84c4218c2171218dc23b910f6087e04cf0cf848364847e4f338672a172861c98a9a1558155cd0c611dc8a2a430e23ffc85c48a460523906713b2642c204bfa15581eee8cda466da19b90ca40ca70655019440cc8069a0334833981974067e0447a10f010f61048423f2f56c12ac0a0703e121329131eb34202eb013400eb08626428d215e80c940fb642e60ca6596841325131e85457d7b0a1e02680f574313423b91ffe1d931442a3ddd0aac42c204bfa336919b6866e43290329c195406510332033981974067e0447a10f010f61048423f22558140e098f4268014690c922c1f1c80c2b48597225ac167e895705d58130119b6866e4653832a819cc0cba026422678447c100511dc8fff04bfa336919b6866e43290329c19540651033201a680cd20ce6065d019f8111e843c043d8412108fc841504ab0281c7ab6041444c7acd080f848536026801d610a34905a02bd0db8c14fc85cc1f6d0a2a47ff815080ef484de211c106713b26055607bbb0984834ab90120e08423d0b980b9604c38379d0de88dea47db21a841a8c06a406ab81b181b8c06ba03700150484d6426a6108c1f784b3c23584bfa33690cdc865206550194419741048421e088f8200a23bd14548b2f461d2150808880a3f1eeba193019360632470b2385d0e188e1a4350835180d4806a606ab81b181abc0dc606f501b140dc2098702a0908390bd205d805ab229ac73668aa7443b012640884842920f6c1c582e210635666ef75e14548b2e47ff8150883da41a560ce2764c12d4096b025a015581eee8b3f45ab8423d0b98390120e08379d0de88dea47db2261c0d420d4603520355c0d8c0dfe06e301ae80dc0070c02a090831581e85e802848ee450914db86165c8c3a45eda17640c648c7a20fb841210ca28ca6432a21948194e0caa066d034b80d2c0d3602602db8c0b61068e080288ef420a810516dc28536024502a9d1554849909130a2a461d215080c980c9b03192385d0e188e1a46a301a900d4c0dc6037701be01bd406e102a0823bd165c8b2f47ff8764c12d604b420ce23ddd167e8f1e42ab02d5c16acac0f08478e6cd14d60b874553a18380932164a12fe866e4655032e8447c361d0d8886c5435081a900d4c0dfe06f5038695c141001165c8c86454f22dec108c14d2165c85ac02d704c882b8b6eb86078286c09dc8614428d227184df41930193618ca140e146a1ffe418d0ef506090c2908975edf832dd098086520328c18f8ec7a87b9c72a19910ccc86520655033680ca80d1f83253ecf185f097f5f0a025a88244100124942cba810c8400451523ffc81aa415c4347234791a3e86905b8b2dd710ca40ca70655032bc12740aae065b819a019b40cfa0675819c01a6c0cae0447a3ddd0984043c1c808102182c684b4026903c7913dc09eb07db21e196dc605020a35040044bdb0441082c0a2b05170dbd8246428a91ffe414920a9025fd666e410147db224ec09f21d621ffe0cda526321948155c066407bbae394720304b608008a2a47ff825a812d604b41e9723c7913dc04f604f583ed90eb08786599b817e812b404c0466d2336d0ca40ca70328833b80cf2040844df822a8273423b91454861c47ff9040412fe8cda466da1948194e065103320337c19d4069a0334813088220850e050f0143008fc8626478f3022109ec09eb03ac2229c3c3410010802854204d32269d10ec043c05db810210bdc841506ff210510d42053671d10a2a459723ffc666e0fb6427c813e013dc075843c323c790a1840e704bda336d6e608ca70453814080cd20679069590220139cb8ad05ad0bf7820022cb90b5c04ac059fa16e816ec40d70204232990ca88ca70655033ac0ce004c2134f0464021e15798200228a91ffe055602ac0dd701eeebdbf20578225d196e865c43290329c0ca20cb60342902958172b3370fd3813010f0c89eb078f212d812dc1eed08110a2a47ff83ed909f204f804f701d610f0c8f1e425b3e98851523ffc1274093b1bbd81d6113de04f903c32d5447db428a9165c8fff04bfa25ed666e05ae07db22cfd09f204f804f71022c0eb08786478f212b0772641220a6c044015550fff02b8015e863c287c2599bb6eb859722ddc0b7c25fe0b0a050509190fff0267100481eee8aae043f0dd7080f8407b45dbbf2e8fc538e5830e2225d196e865c465da1948194e065603320335819be0cea067701a680cd20679034001a141a740cfe0261101880c4c8a1e02ef09aa851523ffc806007864283023b90c38c0534515818d818d6050504d3226a9804011fa0c38c03f2026214380a3489a6601089aa8200223b908fc8585024621529105c3f966020831b9145cdb0e165c8b5f609908ee430e2175018ce0bda428d237f91bfe850e03508351808fc8d87035603639f86423b9165c8a062013811f980328baa059fa2eedf97418710a1c051a44d3226a918ce063405dd810010a90854a454b8f489084424ae0b0a36c21f84812310a9489bf04573c2f8200a23bd14548b2f461d215087f3a8a360284014180a123fd842ab0fe8c0bdcac1f1c80837f91bfe86a106a301ae00d820d8703660367c1b7e06e206f381c101c2c0e1f06c701bd8091289870270015040c6485910555a1921154eab8e043f8125814d40b56420a2176012be05310266216e1083226e4425d018612bdc100511de8b2e4597a30e91ffe054212630dd700ab02c1f1c808fe8c0bdc8dfe46ffa1a841a8c06b806c3836fc0dc40de7070b0387c1b1c06f60244a261c0a82063242c882aad0c90ab8e043f82d5908288b5702ec0105412be0531059fafe59099885b8425c810644dc8861804bfaccdc7db430e90bc42c0f4319217607dea385a7f0a24c61bae0fe540ab02c1f1c80bf6a9f23904896f60fcbd165c8b57059fafc490d420d8704c38fe1c132e8d8e46a3037fdf88c12a412d625ee11de8b2f461d21558583e39011fb5217887df085d805ef237f91bfe86a106a30361c1c2c06ac06c701c38130e063244cbaee4513348b6e048f863c8200a2cbd1874854202f7237f91bfe87014350835180d4c0d8706df81b881bb60de706f7838581b1c06d906d70261c0a823f4742ec817600c648b5655c72191014d639b345c3a16440852925a080288ef451522cbd187485421dcaa265d133488fe041d0246808288525429b0a0d9154e8aaa464781649084a0574029f22dbc29941561f7c423b9165c861c443f0225d196e865c43290329c0cc80cdf067501a680d0a04c204d5213510a1c0a1e04b5825a83b1e847e431322cfd7a44058502d6054a86ff015605ef423bd1454849e049f848984c381229dc8c1949f60c21f8112e8cb7432e232ed0ca40ca7032b0337c19d4069a0342833f81a7e04c21f72adb8df79c2cbd0bc03c9b581f1b1e17bd36e30a35061c47ff03ffc0a183ee544d52269918f60c974633818d0177604b81e91054a830e214301354851a44d321778177604b803132f4880c6c0c6b0a9505fa167f3d3456043ed5853507c88597a17b917bc85d802f08b569e9ab760859721871181e0608031322fb859fc23b91ffe066003420345c08e08548448b05868597232d80d1c378a0849041609190470448b0a8e9d998b5682ec0b56851521285dcc42cb916b605b109810a2a47ff03ffc1f7e07e0072b81cb00e940e9603b801e800f420f6607b381f440fa40fb703ee01f610fc2be85427c813e01d6c8788449d826e808008fff044ba32dd0cb88cba43290329c19540651032c819881a2c04084455012b008e08418452d85729f27a26d86eb8390c7d013e4708110ffe1f3e8f7c87bdcf6fc08008b2e5f23821f80810bdaf465ba19711976be1443290329c0cac0664066f833a80d020682068701a680cd20ce6034001a141a740cfe1c728c47409842f234515828b80a1c10105b7b01231082c082e04bda152912d605ac167f0b2f5e9421681ed8c1001136e24c61bae0f91c0810b90c1f083e418328a19510ca40caa065b81999ed4428a91ffc3e151f0a2f7c81ef6887e1ed7a32dd0cb88cbb43290329c0cac0664066f833a80d020682068701a680cb20669067301a000d0a0d3a067f0e3947bf2311d03be213085e468a170515828b80a1c05254808214186dec07884457048c82e202cb912fe84c044b59d808200224dc6f2486b8435d235dd112e86a103520353c196e865c4707037a81c3606520653819440cb204085ef7a17103b1edd4a1b5486d6435081a901bce0e1603843def854b0c65c58821fa2165e8c3a47ff030dd186cbde403192182816acbdb105ffbde187ff02fec0bfc07c443c42296c08b204ac08313d4a1f2d0ffe07ff8c8340fb08a2a47ff81940193c3eda0c0030de08fc88a6081108ee447d81d491276f41208603a9e096c04ac081108ef42a102cad0b2c892f02c4a22f847541005084a042811d721f3421f37899442a24e9edbc100511d48476421308da9ed0210f85254dd9a0ab41ee543523d238597a37a9cd0411250a32112208ec846802351fec868703469ea9ce39444bc19450ca886520655032dc0ccc38e508953d975c72a19910ccc86520655032dc0ca82ef90893044a5442a32dd3ca8bbe6140e263e0d1c8d1f43482194819540caf065b81998195c38e5177c8897820022cb9149c0a4f029403bad09b83d6b424e0e3950cca8ca706878346dea9c23bd1874855a0847a4ca477a40b2b42cb237a91636058e0352012250e18877608948cb7432e21948194e0d0e068d01a680d0a3d4c7aa70b1a05e3815643f7ef42e0a0805d609930a07722108ee5ea602a390b0811fa165ca88544ab2933830e23ffc15348a9b4320058c85d587c34264410f885141569e6742cbd18748c36461ba1830182c3b9716ad046802c7056e857782ba83e0423b90ca286544329032a80cc0066602382229c23f42bdc39942ba87c7c30e90e00070c02f722f79178cdcc6165c8fff07d701f6459fc286823f418e031942cbd1bd4070805ab2183061b4f44851541001165c86510347010210a5c2cfe1ffe0eda42ad1e5387ff83d6c0f9c87d642ad395f838f0ef387b7c1bc416568596484da1449e5c42ea80b0a152a178e0559154f0c860c4d06a10dd3061c4547a31a8547423b91454861c47ff03ffc09f409f604fb813f013f40e36039d01d800ec40f2703ca03cd80f388f3b03cf01e810f440f46023c011e80c400c4703280f2a00ea484a102ad3ce382ea0a8f85152f3750a403c8c455707a403cb4f30179b485760f330a2a5e68a27bc1dfe89ba0fd387e500f2c8aae112f08ef5e670f2ccf72c23bd18749ee549948423d289a86a402cb22cad125e06ba0386079b1191e412a145487a5427c815f0795807964557026e9e3cc48550b2079b211de9ee542e604ca40d4805964595a426d09340590242b2de51d998ed0d0b94419211b63c8703cb2156477a6f2620cc08cc64329019580ca2068e066f0ccddb784176416ac9ee417bd0a2a56f90b7d85bca3c8d45230de4945b2ae0a5be42df616f28415db9b428a9136c04de03ba2c54d442c2ab878e289ba79010b2b42cb2163816368b7e78f28897465da195819fc051a46139d9387ff03ffc112e8cbb432b033f81a7e0c970a353be20797a28a978d289b6026f01dd162a6764e08008a2a5e1d01e9572143ba51e24a100878b284f8077fa26e8095808aa044ba61704e3c28a90ab405cc1df3811c111543c0c077fa1dd10c0005061e1f830dd1656859645873bad9c8faf1150ca409ba71df040046750401910f4042204db89a683792edbc23ea86a60380bb819df38237d785611c218748ddf06ff02cad0b2c85ee43230163916fc2cb914bc85b105af84e49e012138810fc3c22045b21979194e065c04db8896820022cb91ffc0fff0201020b878180448432e2329c0d0a068c0693826dc0b0c054a45d7216b0ec9c3ffc0d0a068c02c30a8e820021370112e8cb7432e21948194e10064673010584c7c1001165c8eff44550efa90ca406781df4221e808108ca646572329c195e0cbf067b81a4077de3bed167f05fa04ad04e482332182012dc13ba200c887a04dd2b858331232a8197409ba112f04e009e309ba044ba32dd197486520655033a80cc40400446fa11c111561006443d010884d342ba83ccc1ae9726686a406f5108f861d2de100b980a7a46dd21b790d4206a4070b01bc40e00109b4595a165917bc85903f2d0556055701731a56c229c091886694653819700cc204484237221d808c424da0ab22de517bd047e4463846e8515230e91c1c8708435081a901c2c06d625950a2a451d028f80a42093e02500ee610e3c0e7b079583d6c721c3784727f055a763f0bfa0c650f76726906ac06c73b91843d01190212410050a84044404cd2265d107410e6165e8c3a42a102d591bce86a1037d03838176c8c6f186f0b2f461d217b917bc8bbf05bf81764186cb9a80c650c3a42a1018a433d4dd826f2486b84350837f81c1ce4e6165e86f1437921a900d4c07080380bb359daf015080888376242ec037fd1a8c06ac06c7010e44cd4dd890bb0095f06ffa7bb84cbc10050a70056e421405548597a30e90a843b4346ff237fd0e00b9a60350835180d480de7070b01bb00e100b56461ba2fe95fece6e461d42cbd1bbe86f1437921a840d4806a606f381c200e023b3305ab21728186e85b417bd0b8f02f005ee8200a2cbd0a84044402f0017b91bfc86a1035701b241b7e06e202a082aad154e842a05c3026bc2214100511deb8f81caf8173075ce890e02050206876288a9673ff0b2f42220ec210b403a8d02f722dfc744e8c364384a1a981aac219a165e84441d7c238390e108709435081a900d4c0de70380035581b7c0b5645ef22da954f42cbd18748c37461b2ebc40bdcbac017bd0b2f46ff21c01734c06a10352036d81bce06de1d660b568200a23bd165eb9ff454b02ab874f2889e044f81144090a0816040d8ea98758e8dfe43802e6980d4206a406db0379c0dbc070805ab230dd186c85b605fd029e9742e8c160a730b2f461d217b917bcbabd061ba30d90b680c6f0643ac0b8597a30e90a840e0e4707a1c210d420d4603520379c0df80e1606e781bb00de20b565c8a82ebc0b680b6a05e7a15a80c8ce502165e85a01d46817b917bc8bbf02e002dfc186c8e0e4707a1c210d420d46035201ba41bb60de7070b037d80de20ade1c8e82c985d1a2c9e165e8c3a42a1037f91bfe87004350835180d480e16036c81b780e100c37461b218280b840632453d22fec299423bd165e8c3a5c9fa27f813fe062a062d0e91d74aeba5d46ff21c010e0286a1035201a981bb606de038401bc8186e8c3642e10183014f48b2602b28b278597a17b9176e0b7f1d14ae69c61b42cbd0a8439a602f722f79176e3a2943508355c1afc06c606dd01be81c1c0c3742da39e28200a2cbd0a843a1702f722f79176e3a29435081b180db00dba037d0383872e28c37461b216d016fe0bb645ab2a12c0de8853206a3029fd14f48db7042782b5c29cc367c0df8e882165e85c005bf829f9186c8dbe435307098597a26e8743085c105bf813c81e2e887e3a7704ce179f0b2f42a1037f91bfe87004380a1a841a8c06a403530376c1bce06ec036f01c200de40589061ba30d9164e8b26430602b5c58202d5a732639c502e6023bd1874b9ce44ff839d80c54079847972e7c1734c85e00535a83682a1017b917bc85e01cefa1a841aae0d7e0363036e80df40e0e061ba2ff80c000bb65425a1b28200a2cbd0d4006e406f382d5914be0bfe061ba383d0e128d4603530373c1b7c0a7f5ae20a7a8200a1110727e8816040d839f91cfeac1f1602b9ba8200a23bd0888090e0205020680e428e3f560f8b0140b980866733b0bde5cd8aa3c518de0de75cd38c3782f0029ac55542cbd187485ee45ef21788581e85b40319230dd1c2c86a11c1d0b2f46ff21c010d4206a406f381c2016ac8bfe186f0b2f453fa29f914be0a6b160e82d59581e1a241bcf044472c304014477a11101574398944870102810340e465cb20e3f8200a23bd1874854202220e5ad13fe0e76031501e691e5c85cc1ca6829a816343971435081ab81b7e06e21cb721504458284280885054206eb8377dca041b900dd20ab70add040142220e4fd102c081b073f21d050b982c1f1602829a810cc29fa165eb76042e60377d0de286f2435081a900d4c0de7038401c04186e8c3642f722f790b680b7f16ad054205e3817b93f4c04d946ffa1c05506c855206a301a980dd806f202c48b279bc921ae10d420dfe070701730187485ee461ba30d9190ed4e61cfcde4a0d7086ba46bba1a840d480d4f06ff037a81c3605ee5c8a8bde835c21ae91aee86a103520353c1bfc0dea070db91d84dd0a76c46fc2cbd1874b76205ab217300bdc8bde45dfb7318597a30e9178c05e11476863282c2022bc24643dbd15d63d5a1ffce3c615ec3f1a0f4a85781e5f08ee4328a19510ca40caa033401999c7a41a811a8e8d4e435081a901a9e0dfe0386037ad5c142bd815d43e6a0800a84f11dd38ad08fd0ffe057b07e183f0a2bac7cb43ff81ffe0cfa069f0325cf8641f8915d63e5e1b7e06e202a08aaa9baa08ee8597a30e9169e05a805cd817440ba40ba605d38317c0c600729072b03a3c0e920edb03cf01ec01f3c0fbb02d0816900c500c5708baa47d41bfc8dff438021c050d420d46035201a980d4006ae06b301ae00d8206c903660367c1b4e06e2038201ab01afe0d8e06d301bb00d6c070806d70de487136e26a0b080454091922c10f9504004477232dd197486520655019440cc80662023f2237d08e088c604558408822a0470857507ca85152165916568b0602c50e0500f20b858451d8e1e56f8008ef4244a247c13340ef7426e0e02d145484f904f783ef91e1e84aa177ca12d00ca28cae4329032bc19b40690199b84be8477a28a970c8075a427c827bc1f7c8f0f44dd07e9c70ce048942450247c13340ef74280812a9ab1c2c7c1ef48aae5e0b093b1be0023bd0912848a048f82c3c13340f87477ba13700a18e11e11deb8181c1a81d69127637c00244a79d50914091f024802c3c142e099a07c3a3bdd09b83845455737bf84772225d196e8cba4329032a80cc80cd60331011f9118e092b446fa11b9087c0abf49d508ef451521508704c88fe024d024bc0b1285254475222f808bc0a165743025982664100511de84440244a79d5123c0514423b223a9084c08da458d025d8110c136211de885a021806bf03ad428a96f4809b71bef03ef913dc380a442d0df6408601d6a11deb7c00244a79d509140b0f050b83e1d70001fc60eb5093b1bfa8225d111e8aae043b010f010f60f7a52a9214d85554100111dc8cb7432e21948194e06510332033580d100689023f221ec125688c6020421f29156c0a5b04558306c158c85f60c350a2a43090df540eb484f63f8d08ef4475a11d9119e4056127637b30218023bd6f7c0f0f5be581225091437166dc508ef451521268163e052547bd21418155c1d93477ba1711948c16383e54ad8c7bd423bd09c404e01bdc01225161ede5211de849a049781638183c279a11de8a2a44f583c3d08601fa71b5d0daec1f0e8b0f0244a2c7c1ef48aae043f08968477a28a9143e04d95bc82126413d609ee027b012251e1e8fbe43ad226e8161e043007c3adae9b5dc23bd6f0a28aa11de9e75424c8b2b851521d410942794e14ce2cfe0cdca1f3465501271448424f9bb1c3ffc0ab43d7a0d481b5a18748c36461ba305c1834334b653508ee4328a19510ca40caa065b8199808fc849c021f089687ff8c65c7bbc10010cc886664329032a8196e0654044b221e8204423b910f4043e20f904a0091305d802e50bde8477a30e90b000581164f08ee43472347d0ca40caa065b81998112e849c049d047e844ba32dd0cb88652065381a080d1c068502a002cb9112ea885065ba1971197486520653832a80ca2068203360349c0cdc04c0498087c454d7c059812bd0a2a5b97a1480211e28f14c6905d90c6533b211dd36b3451522cbd1874908f1b88ad3716a94b71c026f018e016568b1e0319238590d4206fa1b800ba351bec28a91874b4dc5aa5213780c70dbfa1a3ea54a6ddd048c42a4a14145d7428a9165e8c3a48478d65169b88638026f0dbf81656b5d6058f018c91c2c86a10381030190b6805b64cad0c3a46efa1bc10d420d46070b037d8658018ca11dc861c42c28245c0c4c8a1e0a3536d0080136cc6dc308ee423f21271b6642cb90c388c2f4617217e417de0b3f4607062696ff061c999b8db690ca40cb7066d0dafd6b34895b098104004477219440cc8047e443d8223d19748caa03370d6690980897f44ad9f15847721a391a3e86520655032dc0cccceb2175c15260984096a134d050202c201160246423b9111eb5a6043d847e849daac78330233190ca40656032881a3819bcd54614548b2f4f478423c2088885a1af48d8c40b2c8b2b458302c7816340b1f1b2fa1780178e0a9f02a882d5914f4b5ec029602da80a620bde44db0147809bc3668061b8d9dc1f34b68f1e0f08ef524d8c3a9b3d0bbf11d3e0759038903a9c0e6235a70755ad6a01d6e04aa028082fd86ac6893a022c027390918867a4655066a849d81f010ae29de211de8c3a5b37a1620123c063244ebad2b870b423bd091286b8435081ac01b36046013af0e0e4707a1a841a8c06b80371038580dec070e6bfd04014477a28a9165e8c3a42f6217b90ba8063a04db0147809bc0632520aa3859123c06a106cd81be85d1ab5ec05b50275c14f4884f020a210541e0e87220777a1d000a0204004597212a809948672467321948194e0651066d825ed0948096a03d504088200a23bd14548b2f461d2150808880ddf43782d35c0d420d46035701ae00d8206cc06cf836fc0dc40704070b0387c0d9c06f60387015045704851c028f026ec6bfc05ec5ad8a109408848496020a22c7c106c041a14462275c14d40a6b027002d59097404f105d7818400c9018ca080288ef4597a30e90bc405e002f5018c916acb59d42c401225163e35ec02dc229d80a6227710aa904014597a20d95ce428a91874b5d646efa1bc10d420d46070b01c385704851e04dd813786bae85e202f5018c9699c18f26ba617b20b2c8b2b458f34ce8200a2cbd0a840ddf43782d6bd0d420d46058701b901b9e0df605db29bd916d4084f0535010510ab8041a0ad508ef451522cbd1874a8f105ab218c940aa0e1b42cb2353c127c04a006bb84898555229ad29a4d6b1163e35aa51191044548fa29a814ecd31a3d1e1d4a3d1e3aba0800866443332194819540cb7032a0223d08781022187485ec431e2b7e92640b2e8200219501a3e0408599b9cae8200a28a9165e8c3a42220d54069b88a46028e014780a4009bb026f016591bbe86f04378a1a841a8c06a406b301b300e080e16035e037d80d5432c00319231bc0bd885e005ab218080b6c04e00f478411114f48536043322a9814d40419020d030780922283f02363494847727e9c6abc047e424e1c468332219990ca40caa066d019c81a3e24e1583004c092632a0683322a8190ca432de666e4c061454b54c42f10bb702f7428a96a8230ea08028a2a4597a30e96a1834fe42530253c6a60b5390f29a16590a400ddf45ef21a8418deacb211de8a2a461d22918127c04a005ef2122518de8b6a11de8a2a5a7d228a918748ddf437821bc50d420d460352038581b1c07080319230dd0a400a3b027c827b809f00bde4b2c01d411d7e8ebe42ea01d790a0204aa04dd010c0099484b4067326075270c28a90bc40b1e02f722c9d0a4004de037821bc51a8c06a406fb01c20658030de11de8a2a5a740d3cc0b2c8521049f01280186e848948ae0e0e8515230e91bbe86f1435081a901c2c07080319230dd0a40a3c614548b2f461d2d371148c059646efa1a841c2c0632463782fe91bdc2cbd0bdc8bde5478816d1607c28a91bbe86f1435081a901c2c070815c12148061bc2c3814548c3a516fa18c9127c0b1f4adb115216570ddf5a5906f0820023ffc196e0668066d01a28111e897b421e0255808108cae465781a40666e347e0246216102b941a841a8c06e406e798c383508d9b8200a2cbd0a52052a038f03d6c1e9eadf614f508ef4515230e913f609fe03c021e990f3084f80300013a1186e86ce46a30e0f8515227b809f03bfa11de8a2a4597ab7945be40b565a44a2918127c2b82516c84898477a28a90b2c8ddf502aa1a840a3806b806bd81225163e24da1ffe04540ae50400447722cb90c38b4594329032dc0cc00cda0339033fc0d08088f4238210f0122c08a6022a0102114bc0ca6432a232b9194e0caa0657833ac1a0c0d36034801500167eb06002a4a16e96b0c1001165c861c4328833a80d04068e034d01500666e0b3f42dd025ac686a0408421e0223d1356865c465d228b8143c0ca70655018990d0a0d2b069d019880cdc05d602c2831b908e0a4e119bd854984ab0229812f69baa08e10a2a459723ff81ffe0fae07d781f610fb40e4e072781d140e8c0eda03ce03ce81ebc0f9b03e703ddd66408430199b0ccdc1f6c8c9e1a0402cfd67968b7704b5815c00af233b643e12281c08a805840238212310cc28ca70cd30b2e44ab82eac16b633e119fda1948196e0cda03390223d12f6899e09910400447723ffc0ca206640341011f90a80087b0447a197119748ca706550196419cc06850346019b80994854944bda14100b0c896a133384088200223b9140e04ca43392339919ce867443290329c19540caf032881a080cb8065a034301500111e8549421e0245967ec28a9165c8fff059fa16e416ee05ba04b58ced9140e339b44f7013e01e3c878642550938566848cda421e011914ca423b96756895604bda33690cdc865206550199019741c4608fd040044772ce8d0ca40cb70447a10f010f6405211dc8651065b019902090847e421e0231821241871140e337a421e0223d196e865c465d21948194e0caa067501a080d3406690342834ac1a74066e04d5a13510a80097b5270828b8143c04c603132161418dc85494246215802fe410010c388c3a47ff8cd09095204aa04ab01e1908108651432a2194819540668067f81a101a0c0d3602a00cd2c66b80632463d018990bac058502a4a123108a8297a14548b2f42ff0283c186e8e0e4707a1a841a8c0de7036701c3816ac89d745d781148633a1232165e8e16438621a840d480e0e06f5030dd17fe2d5a12f68cda466da1948194e0651033483398209084ca44531bcf89818b2e847721a391a3e86904329032a8195e0658065b819a019b406720333032b8111e843c043d8412108fc895605038c0344bdc28a918748fff03ac2cc5065f0852202920193019361ee553170632847722cb91ffe31e142bd017180b8a07c2459fa1a391a3e86904329032a8195e0658065b81998195c2ef90447a10f010f61048423f2255814b608af083108ef45152ca6465d68a46049f81278091286b8435d21a840d480dfe42eb08ee459723ffc65a00fb642e301714167e868e468fa1a410ca40caa0657832dc19b406720333032b85df2088f421e021ec2090847e44ab0281d4cb428a9187484f9061b230dd3dca86a4035d035e81bee070003860cb000c64b2b94637a37a8597a30e90a840c4e02f1017b10b682eda11de8b2f461d218c9654a0bfa031c818e017f6048945ab2379d1bd686a106a781b601b740d4e11270416853fc2cbd1874863245fd02d590de8944d46a30233c08d007050c2305fe0c650e0e4384a1a840d4c06a006f3836f820b49b92651e3273647f0400447722cb90c3884340435021ac08f808fa039401129196e865c43290329c19d4068e034d033980d0a28b242eb02eac0c4c8b3f450f016e812d626ae080088ee451523ff81ffe044c044d0226c089c0711073381ce40e780745474703a3c0e94874c0328028a90ab407e859240b7e00e7c887e0225232dd197486520655033d80cc432490398a128428e29572427b012f01cde850c13b7043008dd0b2e42b802bd815ee074e4398a17180b8a269d11bd0b2e430e2c54d10b40430177ca25e80ca2865446572194819540caf065b819a00ce406840333034181a6c06900225221d810f6087e1911a17380ba01322165cb21c45d582d6c0b8c0a8f58b38540859722cfd0b8a316702a00c78463e8b19703f42c8346420075263190a2a4250b20987ff3207851523ff80ca00c9f0fc30ffe190281cb05bba3dee1454a33a428e014780a401e5318fc0b7741cfc0f7e07bd01e581e9ec40a080288ef440f824192a4c23b91454861c47ff03ffc0fb0879c07db211f9193c048a050381329131e85d402eb0130463b68c7a0c4d0fff18ee81d6115f43eda15ee0af61d750a2a47ff0c6f514740a3e0290829186394893e0250838980e640ea6075b23abc6172855957f508ef451523ff81ffe07d8472781d181e7407ce03ac23ddd093c055836410a2a461d23ff81ffe319807d781f610fb40e4f03a303b681e740f5e03e701d611eee8fb642ac013e43dca86a4038001c301c3c0bde431921478633a0a8e4246214b008a450521ffe0b0602c2018f117f61f0a63288ffe02ad02abc7bdc3ff80fd0b18c58c401cb00f4207d216208f7b871303a981d5e2c41617304014477a28a962e8881f020801044086c043804870243c1cac0e5e0205024181c7ea117428e014780a40952611deb16f424281218588239fa1454adf807bfa3cb81efc0f7a03b303d3d8aa428a91ffc0fff039283a1c1dac0f3707ad03e6d1f3c07d147d381ee91d5c8fab43280156009420af7027c9471820022cb90c388897465ba1971197486520653832a80ca20664067501a040d040d0e034701a680cd20ce6034001a141a74066e1899210f00810895604bda25ac133c04c842e72f48847722cb90c38b124188ea15f815fe054845d582cfd0b74096b04bda131826a42cb90c3885ce05cf0174013548a2b099308ee459721871621c896b183022cfd13ec0a2b028202eac16b606264547abfd02a0423b9165c861c44bda16b8167e85ba04d5a939013ee0a2b182e847e847722cb961be8f47079723ba910fc044a465ba1971197486520653832a80ca206640675034381a34068e034d019640cd20ce6033c81a141a56066e177c854c41d4cb0054dc8a14100bacc30211dc8b2e4a388c2e510fc30b543ea01de51d5e84300225293183722a885465ba19710a0805d603290329c0ca206640675034381a34068e034d019640cd20ce603428c180099485ae059fa16e849c8304b08fd0b2e43df03bb95af03aaa080088ee45972187161140eee477d0bbf1086024c6044b2764d196e865c465da1948194e065603288199019be0cea034701a680cd2066c0342833f809842f23451581438143c047e431321614091888a704530102112d4097b42d7095e847721129196e865c465d232ed0ca40ca70655019580ca20cbe03320335819d406810341034381a34068e034d019640cd20ce6034001a140d120d3a0331019b80d240d2f067f0bbe4600a85c417ff2124808fc8a07181f0c175165c896b04bbb00085972187112f6895604ab87c210b7409ab426a228b8143c04c60313216140a948c6e42462158052f42cb90c388fff1806825ed12ae1f0856b3a2ddc0b741b91454f230ec2c64100111dc8b2e430e23ff80be005f102cc816680c4207be475ba2e39601a10ae44ab01021602e04c9581201469184e0470448b0115014bc152a080088ee47ff828b809a2061542b88163014bc0a9e42a522118122c11ba0ba804c6026a22edc0bd8870147cba1a980b1c06f21657040044b5025dc081084ca4453010610a8c12320800897f4260225a812ac1022167e8bab09950b2e430e230e95f7a8c4e06330bf9c0c4c8a1e16b5a23b9165c85de04d5a25ac12d40977059fa2eac09948a07023f22c597bac23bd165c8b2f430e230e91ffc05f002f8817c80b32059a03df23add171caf970244a1ae10d7286ba4350835180d480ddf06ff01ba80ddc0dfa0372816591656a2df031d02c990f8a8ab702f6215c4179e8b7f046fa170008c42b7a080288ef459722cbd0c388c3a47ff0bd890be005f102f9016640b3407be475ba2e395f2e0489520aabd1d0d7086b946bba168014be06a106a30353c1b740ddf06db8386c14fe8a7a4595a18c9109e0b1b0a73040044772122808fc850e17c48269912f689560262810210a3488c6061388df8200223b90a84044404b5025dc0810841517b78bdd00b2c86f046a301ab00d78043a0248a114808dc8927029a0a9e858302c3c0f8a88ab052d8ac685db8267c131e84c8428c017500c2a85ec42b881c050f8a86a60587a9ea85972b5ad11dc861c57aaa122808fc850e179e212d05e6224e442ef06268477a2cb90912af47435c22d5c0d420b3f46ef82ddc0b740b2b42c50a9e85d58b3f8477a30e9091286b846bba1a841a9e0ddf070d82cad359018ca0800861c42870bcc40c4c9b91058b01778125689ab42110465859723ff80a0805d6028d21329192c097702d702e390b74939211de90cb482d1afb859721871134c89aa45bd01778167e862645ad816b00a948634031b051a847723ff80938093a049d811f90cc886664329032a8196e0cda032a0bc101ecc0f7b577c821f8224c28a909bc2efc577ea39e81e5414711d4f2ef9540d0eea039b051c43a8c100110be042e08110401451522cbd1ffc04a2025302538129e04a8038a0399c1cd40762076301d901dac0ed703b701dc10ee40817020702d1c0b4c0766576d229180a40794e11dc8a2a44dd0b9dd0b882e7c0f29a28ec099c087e1764a12485d3e893a049d814585d82baaa11deae9d435081ae00912848a17608bac43af423b91454ae82424e024ec08fc87504332213d813de0652075fa3af919b404b4025504be8477228a909882e9f424e024ec0a2c047e43a821995199c84f60653819581d7e8ceb0338812d0be4411295d00764e11de8c3a46ab81b181bbe06fa06ff016591656ae8604cb0ba285d1a0bdb45e7a92706fd430e90a84063a176d0c3a42a1031380c8c55ee11de854202220247c21cca2150894885f0217032dd3ca8429614548937025081d410860764e11de8a2a572fa24dc14740521049f01284094007504244a10c00d7086b94350835181bfc0d5e036501b401bf405ee56fe875145e7c23bd14548c3a4f29a28ec099c087e1704a1a840d700db6037e038585c6e05ee4806237fd0e00870146a301a900d4c06d9036f01bc81656ae3f0319216203da0848942c705398477a150816360590029c8122514f48b0f0a6508ee461d2150808880bb705e7a31380c8c0b2b437821bc91a8c06a60356036381bec070105ef22ed909880996421ca12285c2c044a465ba19480cc80cdf0675011f90984050e135508ee45152127012760516023f21d410cca84f6065383afd19d604b413570c3a46ef837f854e60b2b42f721918179e863246fd2351870bc192911bc28a908880a3a049f022184d742a581374b77611de8a2a46dd2b785597423bd5bd428aa165e8c3a42f301795605c17640bb0b03e1bd49ebf4352024f80940881211de8a2a46ff287990d42093e025001ae0244c23bd165e8c3a47ff0b67515f6058002c081c901d0c074403b503b5c1e6c07ac07ad83e7c0fa007d243ea03ea80c520b2746efa1bc10de286f24350835180d4806a603500379c1bec06de03808423c4dc8885a16d602f790bdc85d405db8178016ac8b5702ec0b3c03bcc28a90a8404de03bca931850f6aa06465ba194819d4068e034d0b59d16ae0bb646fb08ef451522cb918748ffe1620a13e813f604fe04ff027fc0e340739073b01d841d8c0f2a079583cdc1e7c0f3f03d0a3d1c0f4804810483818a818b42d5d452301480137604de0775295241d4c893b021809318112ea87b465ba19710ca40ca7067501a080d1c069a0342815005ace8b5b05d58a8f859721871167e85ba04b58b3c112f685d602630a2cc3134b1f008028a2a4597a150808882cae45db82f1c0bc02cf1446d824ec086024c6169702d591bce86f446f5a1a841a8c0d4f06ab835f80d8c0dba037d037f80da00d4e05ef22ed950960414421c886c90a6c0996453f212a4084c084e04bda12d01e2e89eb09e304004200a2cbd0a84044405ab8b3d017bc8dfe46ffa1c010d420d46035201a800d5c0dbf037101ab00d620d8e036701b780a822cfc4210010240a6c0439053d2225d1334052c052f816d816de0cb7432e23ba908c0079844eb01948194e078043288196409540456020c04088200a111008288442029888b0414f4855159ad05d402ec0b3c07754b134515423b9165ca4c61503232dd0cb886520653819900d04068e067301a000d0a0540059fa1521151e896b1272011f912740a0702c2013293eb8297a08028a2a42a1037f91bfe87004380a1a841a8c06a4035301a800dc80de706c701b381b9e06ec036f01bc80828855c137222cad164ea84b029882168083408360290816251dd4a4c604e7815a9540c878045ff07e9c3d34100108028a2a459722cbd0bdca83646ff237fd0e008536053581a841a8c06a403500379c1b1c06ce036f0105116aca6e4420a8a12c16ae085a082d010681dd48ea6449d8225d510a8cb7465d21948195406510347019b808108b3f42e2825bc0f4ca4e103c022ffc09f013a60802854202e20423d0b980b9602e40379d0de88dea46f5a47d40d420d4603520353c0d8c0dba037d037f81abc0d67036101b280da00dc6038281b801a9c0541162822f1c09b28bdb422002ed90828a8461629829ed4d68a11e14d40552060f2c4b85152a1ed08600ea64250a28b85152111016568aab429081284088488d704d7aa23c4bb4100514548ffe15bea24dc14740a3e029082918127c04a102500afe908240826022601c400e68073a073d03a1c0e900749074b23a681d360816040d81cc9580a2c1f1603a17100860a1ee1b74ac030dbd0b2f461d229ac16ac91f506f3a1a841bfc05ee45ef215440c742c9e45821d060b6c29ea165e8c3a42f1017800c648b56438621a906f54111010ccaffa0d5286aa435081a901bce0e1603802b8294f48a7e831921624163c2c9e080288ef4597a3ff80a8404440244a1ae10d7286ba46bb235dd0d420d46035201a981a9e06a906ab81b180db00dba06eb8377c1bfc06d006e301ba81a8e0dea03708386c57722bb1425101298129c094f025401c501cce076403b703b780ee0877207730205c081c0b4703a8210e4132c075e4433010c0510a85c4053fa29f90bdc9d4502992154445be2c9e08028b2f4222014a40a54040c040f0219853dc3ff80a842b8c07df81f801cae074a076f81e801ecc07d107db81f701d6c854102180a8bc4dc8a94f15cca319952e42dbc0828853614f50b2f461d215080c648b1e0593a1625571c0b56452f899f053d429ac0bc82a9e165e8c3a48ba8ae090be80bea15c207cc8fd38896858d029a856dc30e9211e05ee54788178831942cbd18748ffe15a0a2d38169e05a805cd817440ba40ba6039483a3c0e920edb03cf01ec01f3c07dc47dd8ad880bd88701435301bc816568b1a0f9504004477228a90b88287b4218010b810be075a4204219450ca884ce119d219481954051c028f0148009bc0cb703330910509240b1f023f22cad12740ddf422521a8410ec06e2155704014597aacad0a4c05290295038e80e780e7b076381e501eb407b107b581ed8565c0a7b453d21711596ca4a52df4216943dc3858319430e91ffc28e446278319855e8885a158a03a580ee01ebf082b8a4a44dc88ffe158a899ec165e8a7b544622d9c16fc2d5a1ffc9a6a56082b0515858ac3c52524112080288ef444f0227d57b41ad91adc86a40353040b41b7c29fa560228aa1454aafe0847a794d0a4004304e6904014477a379d3d7e86a1044f0227c1ad40474021807328200228a9165c8ffe14880ab15149c0528073d01d901ecc9ebf082b887985252108f1478a9b910a3c105a0753a24ec112e865c465d2329c19540685033102a3d151c85d4058308df50b2c86f046a301c380c78860105fd018080f508f6e43c0a15c408ac11c208028ffe15298a968553a8e67073501d881dac076e03b821dc8102e040e139a28798525208db049d8a8bc1874844405ef217500c7405964378a1a90112e86aa065ba19710ca40ca7034101a140a800a8f42960219853fc10051ffc2a6e422601ce81d0e0748074b23a68102c081b15178a9cd0d4206c106f38a3c50e008701435201a980d5406b6036f01bc80b2c8b2b45830a9fd0a5893da14548444053d229fd14d6055102a90956510cc8a37027b080290dcc30e91bbe0dfe02cb218e85ef43ff83d7e105710f30a4a452620ffe13722a3c420b40fbf03a501e800fa20fb7075b224ec529e0b2e47ff295e87ff012880e680edf4f5f88798211ea3c61454851e02900794c54988e6603b4a62d8200a23bd14548ffe14f421130113c0450039d03a1c0e900e96474d020581036048204dd813780e6ca4c61503232dd0cb88652065381a080d0a054015172171143dca8911bce8dea435081a900d520d6a06dd040b44ab229fa165e8c3a42a10111053f2a9e906dd236ed0dbc86a106a301a900d5c0dbf0371035fc0d9c06f6037881c000884054105552165952e405e002f5018e016ac84e9403908ee444ba880c0892893a0517811f94ee0866444ab0194812f68672532b0cb7432e21948194e068203428150053d20a7a42960a5c949d48701458301a980de4165a14d41d06080088ee451527afc20ae21e614948a4c84dc8905a14b4213784cdaa76a3948225e4bdc08ee4597218715372857e057f83e980ef08eae449d8225d510a8cb7432e21948194e068e034282a390a90852c05ad8175014f48b3f51bea40b50b8a06a407d5a1c2017f430de53582992444ba32dd0cb88652065381a080d0a054014b9029e914d43e5e11dc849c049d024ec145e075203a8a931808fc86644667219480cac0cb7033901a101a4c0d070224a15004ee0a6be04bda26784c7c1948196c109208008401447722cbd0c388897465ba19710ca40ca70328833a80d04069a03428150052e40a7a429b029ac08288b56420a82ebc081085ec421e025a8176e09ab44fb8287831342cbd0a5824ea4547a2c180ba8059651bea1bc10b6ca44a165c8ffe07df81d280f4007d107db83ad91276294f143da99f014f4852c044ba32dd0cb88652065381a080d0a0d2702a002a3d0b582eba0800840145972a2154cf80897453d232dd0cb88cba4296020dc0ca40ca70655010510ca20682034701a140cdc042002a002a3d08108bab04ab02cfd0b7825ee1ffc05c4084783efc0e9407a003e883edd43dc87cce57423bd1b7486de435081a900d7006f102cb22cad0b109dca0802854206efa1bc50d4206a406df81b880dbc0541055529b91084a92961a8c070e0c7904004477218711ffc080e0407810d010d4086b023e023e80e20071403940395d1cb404494f5f88798196e865c484781948194e0cea034701a6819cc068503132a3b0165e85ee45ef21780175e2d5a145484de038b2a2c9143c05d404d522edc2f64100111dc8a2a4597218711ffc28aa44070203c0868086a0435811f011f40710038a01ca01cae8e5a072d895e84b7c263d082b8423c4c68a6e4426f021680e2c8449465ba19710ca40ca7067501a380d340ce603428a2c90ba80bab02eb017b1167e862645db825ac143c269e165c8a8f4264213250b620a2b059fa25ac4d342cbd18748ffe13b6216a817be0be702fa02fac0e980e9b03b883d181ed40fa707dd016880b4a0c5603f02a1410b882869143f22f1c3fd4a2361974225a14548a1f13cd1ff602a102cad1bbe86a106df81b880a822a9e112e8cba4655019b80980895704ab26a0943da10c046741d720800a4c60260225fd0968096a0fb12880d196e865c43290329c0ca2068203428349c081085404d7d0a2a44dd813780a38051e029002f581df6a85b03ae2924950aa8b1f043fa001849d810c0498c08974a7f29a6c65bc23bd49248b1f1000a1258ba5c7fa941e419440cc80408443b847e8200aa11814fe883e041d89968200a20d80832265a1bbe0dfe0595a15442f741b041b3e04ba09e50a2a54130a0d80bdc89bb13bfa7b98200a15081bfc8700435081a900d400dbf037101b780a820aaa453f229e9084a0837082908ef459721508176e0bc713bf893184f7227f846dd236ed0dbc8dbe4350835180d4806a6035c0361c1b1c0df6037881c000e12098702cb22cad17bc8619058302c7c176c8fc64244a67c0161e091f04cb21f190952097b4260225ac0b8c24c2167f0cae08110401453f229e90a58083713f721a841bbe0596458324f682002100511dc88ef451522cb90a8406a0035c0367c1b4e0dbf0371041680828854103ae21080084a042604270155112760b1f0244a122833e027c5451b827a81e4c84b404bfa939012f6847e42d7019993eb80caa032a040885152150813ce05140f36214950d480daf436d0353c0a648de6478304014515213780a3c052013cc829f914f4852c041b893d9160c059646efa1bc10de286a106a301a900d400d7f036701c2020b404b2030c81d7109d00fc6449d81e293f4e225e11de8dba46dda1b791b7c86a106a301a900d4c06b8036701bc42a40070902cb22cad0eb88619058f824ec1f8c8489444ba24783f4e04e90f150a2a442d010c014fc875c4811a148119d42fd808ac04704563a1985194e1a26163e1226084a1052080088ee5101810f080a4100514548ffe12bd096f84c7a273242510399c0ec80ed603b701dc10ee4081702070794d0a402734446d824ec187484440218064384e9a0a7e42f7221990bc4263f0d5305c402e603b9d112e8a2a465ba197119749fa703290329c19540ebe432881a080d0a0d270337027ac0a8004c044bfa3afd4d7c04b6214b07504267233a8597a9b7510b427274847829fd14fc8a6b12b882d5916d417b2165c8b2f47ff015081f7e074a074b03b7c0f400f6603e883edc20ae26e442e209b780fc2843002170217c1d6c90a94328a1951195c86520655032bc0d220d2e069b01a404cf80a7b429602d9c16ac85b905bf02cfd4dde26f64350835a81bae0ddf1232811d93404165a1874854206df81b881c2c0541131b0aa78515218711ffc09ef027b01e210f22895a02fd016c917547fca08028b2f453fa29f90a6c0a6b207526d1165f0ffe133d03efc0e940e9603d003d980fa20fb7082b89a650b889b3e0b920b9716ad26b8465ba1971197486520653832a80ca2068203428349c0cdc05400260225fd4d7c096a21530400430e23ff8105e095b04ab1f2792630880c12fe84b43ec50401441f020d853dc28a91ffc0cb7465d21948195406510347019b82152930104bfa1e21096c09eb0f2306f1435206b68597232dd3ed69a720cc08b3f4329068e858d0f96830e230e91ffc267c053f229e920b4052c075b224ec112e8cb7432e293a90ca40ca7058301a080d34068502cb21500151e8ddf463501a840c4c8e16063d063287ff029a87cb428a9211e263444dd814804ca826661338a113131ac100111dc9e8f131aa226811360731449d8225d394811ba1156106211dc861c42bf02bfc1d0e1e8f0757224ec112e865c465381a14151c854842960175014f4a5710bd904004597230e9149c0528073d07a3c1d4e893b044ba1971194e06850547a2a390ba80b0602f6216590bc40ddf431921a8470b430e91bce8dea435081a901bbe070c4ae70b1e0c65262d4c4f0c3a42f7217800bc406325040a1a9038641001165c8947025201d80498c25ee08028b2f52f7097d014fc8a7a4296020dc4c3a85a04bbd04014477a150808882606439d0206c090424f64583016591bbe86f04350835180d5c0dbf03710379c0db2044202a088cfc2994100514548b2f42a107afc20ae041445ab28df5084a05e002f72946909bc054145db236fd0d421bea165e8a6b0816a96dc0d480dea16ad0b2e430e21738173e07480f4781d6512760897432e2329c0d0a0a8f4296029e914d41f2611de8a2a4597a30e90a8425b7053d214b016d40a5f02f622f790bc404de028e014780c648e1643508375c1bbe05964595a2c180b128b1f127b293a811fe254903a9224ec44bc30e91b7486de435081a901c2c06f14ae704014477a28a9165e8c3a42a1029a80a6c1fcc0816a95c40d4805ee42f62351c0d5406b606cd036780da206de037281ba00e0c0708028e0147816d40b6b02da012e84ad68a7f461b82c184ab20596420a215701bbe86f0420d010640ad206a106a30275c1b7e0e16070f81af009c005410319212444a688b1e032429055092c04f10c210c3a46ff21c050d4206a6070b01bc80c648b1e16570c3a42f1015440c648b2b48a90e16820021005165e85d405b506c1114fe843c12ac81051082a04084328a19510ca40caa034203418d7ec100511de8444044f0227c102c08ea10cd04004200a23b911de84144244a1054091440521954199a080288ef5260a104410ce086e021c02438121e07110715038d81c7607250395039580e5c0e5e071fa949114d4391a165e8c3a46efa1bc90d4206a603710379c1c2c07010555a423c16ac8b1e02f622ebc3194946917ac251b442d029f91b7486a1037108b0472349319286430e9155486e246e321a841a8c0ddf06ff01bd01c2e05964595a423c163c4096165e8c3a42f00178817ac05ea1270029e90a5824f64583016591bbe86f04350835181bce0e16038702d590c6485b60c7908ee52750880c112e893a023f21991199c8652032b01a101a0e81ba196e865c43290329c0d04068540dd087b028706b2d101c12a84bdc2cb9165e8c3a46dd21b791b7c86a1035201a981bce0e16037881c2416ac863242cb22d5c161c0638058301c85186e24c2039822cfd0b8a7d760cdca1f34655032e9101c82cc2004100511de8b2f461d292490a52052a052b03cac1eb607b203db020781e9ea4a542f102f5814f48dba436f21a840d4806b8070b01bc40912863242c405968477a30e9492c86a106ef8165916568b1e124ca35180d720e172095044406af03719249c11100d5c06e202210aaa9246892241e5c0f7e07bd1471861d218c40fa00faa28e308ef4597a30e948828be705f58316c18bc05a202d28313c18ac2450081188ed0479624155232a35ad0d6c8d46035201aa01afe06d9037885481479a859645eb022dc123e245f500d814e8096220fe11de84764475a247822a2a4170b2d040142a1011101ad48d6b4350835180d5c0dbf037101b640a8223cd4555210242214150808880431082d21a891a8e8d460352035781b8c06e00a90211080a820bd648450b2f461d21110475485d102e902e980c600729074783b6c0f3c07b007cf03eec0b4205a403140315c48428431082d21a810d4486a106a3037f81abc0dc602f62110814ee2aaa11de902311da08f2c481aa415448f022dc0b2ca3cd43782351836cc23bd0a840489435c21a841bae0ddf02c4859682002100511dc88ef4222011d91ad48d6b435b21a841a8c06a4035701ae00d8206cc06cf81b880e0806a806bf81b641c0c06f10380012250b2c8b2b42f621228123e058a058d017100b980c1e060308f35081204150221012e81554853a041fa12a40962a01b4270a13b009e8a0a94231010b808108ca6432a2329c19540cd70333011f90938087b27c1040142a11fef8477a8f0008ec8d6a435b21a840d4806b8037881225161e165a080288ef422f022e808288489429b01ae114f686a102b30377c2cb423bd0d408d47435081a901ad40ddf035d011d9202a165a080288ef461d215083d1e9ee5427d027f80e34073903b083ca81e6e0f3e07a3812040c540eea43520357c0dc00dc706ed01bc41bee070002a08165916568b0602c4a8d8846f20bb611bea379d1bd686a106a7835a81b740d4e023b2159808bc7fba165e908f05ab217802f641005172c0a5f053fa50511b748dbb445f02b3808bc06a106a301a801bce0d7f037b0105128fa84b0029b010a00b7085ea15550b2f4222021680862105a422101a811a9c86a106a78366c1b740e0e06f58423c467e0a7a45358154416ac85ec45ab82dac0b6805d40274030dc3608878043d3221ec0954206d50f9812d04bdc2cbd14be0a7605ab217805554100108028a2a459722cbd45168827025101298129c094f038a038ac1cce0e6a03b103b180ec80ed6076b81db81dbc077207730205c081c0b4703b32794d3dc4a1e6027b013e4147609ef0773a3af9096807e6515f88bcd10b41fa71101887cc12f6897f44ad012b00b8a1f8f459fa10f00d20840846578cae861d215080bdc909b42f101a900c6486da036f038590a640a7a4350815441bbe2cae11de8c3a51658165916568b1a058f08b5c45ca048942c4018c91c2ca2e31c2f06b8435ca1a841a8c0d6a06b3a1b38477a30e9161e0b0e0244a18c91aee8d4f1c3708ef461d22478091286b846bba1a841a9e06b0070d81185161c18ca0a84044406efa1a840d5c0dbf0371011080a820768458d029a82aa423bd1ffe054202220124811fc0b1f0595a377d0de086a106a3036fc0d580d8e02a0810e4132c075e4255014041f8e87e547eba1fb11fb68fde43f821fc91fcc8fe747f521fd9452286520341034680a800fcf47f7a1fe51fec87fc47fda1ff8162e3f5a19b40672025f213290b8805d417bd04014477a2cbd187485421097088090b520be705f50316c0c5c0c5e074d816880b4a0c4f07bf289200b2c8ddf437821bc50d420d46035201a801acc06b806df81b880d7806d906e781b7820b40541112ea2c7c3fd40a7b42aa2125810fe132c420f04148200a23bd1454848948b8a13d8147622491127029ed14d40536046d01051116e4cb2080285420299222dc10761246117415a611de85421102a1a840d4006ae035c0361c1b7e06e2082d0261c0a82222d447f024783fd488da192c189a3fec0401422202cad0aa886f1422121a9008504cb211de85420244a2c7c165686f04378a1bc91a8c06a4035301ab01afe0d8e06e781bb01bec06de038081625441ca21302aa229ed092c056626590401429d014d80ad4845e08290a2a42a102f7914fe90e145db214c0147609ef43650ddf3fef06ba0913049c3cef04014597a7f3843b885290295029581c74073c073d83b1c0f280f5a07a7a7f010f8c33693cce7e5616568ddf4378a1a840d4806e2036f0155114f68876042d1f928477a30e91bfc8701435081a980d700e160379104e82c406328200a23bd14548b2f461d215084372863003a4816840c50117547bd27f1926520dfe46ffa1c0109ec05964595a1a841a8c06a4058d02c7c0d400d66035c01b640dd806de10092122520b47fd6435c8e76079724ca416568b1a0f3508da08e905420222010e412cc265a1874a156073f04ca40b2c8b2b50b4885d50d4806ba03620363c1bee0dfb03860261c42f68b9602e40423d1bce86f44350835181afc0d6710c882f6d0c8c2f3e080288ef4515230e90a84063a031922ed9191e0590058d879b1091284f6051d827bc123c091f04cb24cd912cc840911b50c3a42f722f7921368646031d10b38597a351c0dbc0dea082d0423c14fc8a7f42f722f790b800b6a16ad08ef4515237f90e0086a1035201a800d701ee5482d013d813de2159447f0247826d04cda11de9392449784898200a23bd14549f94422602278113e0710039a01ce81cf40e8703a403a6842708700435201ad811d48474427b013e413de085a039c23a791cdc84b40fd387ee444bc84c50d480dea0847817b90bc405e0410306f10595a2c683a0c100511de881f02088219c086c086e0437810e0121c090f0388838a81c7607250395039580e5c0e5e020501200120c0e3f50318837c421e85e202f0083fc410286a440990c3a4fdf82aa915568a6b058f083fc0bdc8bdb45cb0423d23ea0dea42cb21a900c747ae2165e8c3a46ff237fd0e0087014350835180d4806a603660379c1c2c06b1036701ad80dbc06f2084782d590c6484764475a165914fe9b11463b818e0161c0461493182dbc27441001165c8b2f461d22168414a1fbf055522aad14d60a76053b82c780bdc902d4806237f90e0286a4058301a840d4c0dea06f701c201b4e0e1605ab218c916ae0baf0d88a18e0161c051442dc230dc0e4284ec025481cc1415285c5059fa1a390d20a0744329032bc14b60cb70657010210878112609809f62433721270f9a42cb918748bb702f10178040ee208143520363c0da806f10386016590c648b06090aa31dc0c740a17028a2266817bc84ec0717217103ec4849c043d8225d36088cb745d58194819d4068e0a7c89ab8597a1b781bd4108f05ab22f7940aa0b6a0595a154453d41c050d4c06f24097068e468fa19481954068406830150054742cb93f4e0449444ba21ec12741fb94f59a25ac3f76199a14548b2f427b028ec13de204942f101780409886a406f50423c16aca04b461d2377d0de486a10353038580e02063245d78bde837882cad1634391a18749fbf055522aad14d60b1e1019080f50d4806f1038001c30ff4c2cbd0d6406b6036f037a826d00474484782d5908c28a5f14ff0b2f461d229dc14ec100c4816a17b90d480dfe46ffa1b001bd40dee03508351816ac8e1606c7018c90c74063804cd012c02dc428a913de04e946cda1b390d420d460350035aca134100511de8542020a223682658891e022f05898200a15080d920dbf0371013690a820aaa4216097682a11ffd82a102c7c08820b2b46efa1a841b7e06e202a08aab8595a2c683e642c3c0812053627af062646078192830a414c80828853614f70414445b8489853507cc82cb27e585edc187118748700038607f6417b68bb70323018c918cc06264607819281436321a0c388c3a42ea018e80c648c7a0313232580bf00a0618dd136827250744076b9f718361236191a8c06a4037a0423c816c2cbd18748b4f0318018a02a0245d616343d5a187486e24fcf8dc683521ee586550347c59fc23b90938093a023f219910ccc8cce4329032a80cac0cda0342019501a3e0d070980a25ed0b8a7c4626162cba0d9286ca4350835181bfc06f4084785ee8350835181bbe0dfe070b8165916568bdb458f018e831947a8c4774415c3d7e7de611dc9f8d27bf1e68196f08ee4fc4212701274047e433221948f3b42cb93ef80896465ba32e90ca40caa032881a380cdc0b3f42e3130182e29f3c83290194420444ca420b4108f0595a4111163e06de4352109b8477a30e90b00072607ad84ca42cb41001196e8cba4329032a80ca2066e0204225bc4bfc7ab43e489f3f0fa907d6012d625fe112e8956032e27cf4f99c336939d48652049b824e80cc87c5214548ffe07ff82bec0e4a0e87076b03cdc1eb40f9b47cf01f451f4e0f1b43dd23ab90ca0055a02509eae849d825ace75c329c342c100139d4097f44b7810210ca28652065b889786551e9f8200218711ffc082f044ba32dd0cb88652065381a081a4e05400547a2a3918d42eba08009efc465ba1971197486520653832a80ca2068e0342819b80980897f4f76825a8204423b920209e8d08fd0b2e459fa150016bc05b1151f08ee430e227d813ee146a11dc8b2e430e2255c167e85ce05cf817400c4a05484264a245c23f47add0ca40cda03420130112fe8897449d07b253d66866646550347c3dda7b021a8c363a08008b2e430e2256c105e0b3f42e702e7c547c4fc0865c37f90d42379e08028a2a4597a3ffc104e094f0254038ac1cd40eda43b70205c0b4c0750475fa156415ee04f635e5040142a10403114fc8a7a4587020dc29942cb91ffc0fb708082199919540d1f059fa256c12d441ba14548c3a46f5242310d480c9a032701c3031941990112e893a0808223b914548fff049b824ecf4f413d8f484100111dc8b2e44a381d800ed2080602028130120dc066e423f232a812740cba112f1e8d023f22bec0e4a0e87076b03cdc1eb40f9b47cf03e9c1e3687ba4f3f8eae857b8415c211879e614548fff027d038d80e74076203ca03cd80f38879e07a301d490f2c8f16432802bdc0ab410570846013d820b4108f2071087b112d0cb7089308ef4515237f90e0286a1035301ae01b5c06f23b2508ef435d07994244c336908fc86520cc90f6b211f08ef451521b580de20525424805968477a28a918748c5602c80191833c6048942f721240ed5432dd0ca4194608028b2f47ff03ffc104e04a2025302538129e04a8038a038ac1cce0e6a03b103b180ec80ed6076b83b690edc0ede03b821dc81dcc0817020702d1c0b4c1af203a8224ec39d204300515230e90a841d320ee3a26d8137604de028f01d793bec0b2b46efa1bc10de286f24350835180d4806a603570367c1b7e06e2070b037d80e10070102a0818c9176c1dff02f6269c90bc40c87050381d9909e40c36055706e451d7e8ee7444ba32580a180cbb428d2195867f423bd088805c405eb0764c0ecc9ba84555a23f8221423bd18749dd742e20764c0ecc8b1e058f818c91c2c8e17470da1a841a8c0d4f06cd8377c0da00d7702cb21225161e091e024503b39139e0ebe42808115837c09b2c388d16dd061d21508088806324d5f23859091406a10d3901aa40db00dba02cb22198161e664e11de8a2a461d226e83afe9da70cf1876c80c648e16470ba1a841a8c0daa06ff037e80a4a85ee4cf8012253a746aae11de8a2a461d216400c8c048942f7267c00e02852543530dae82e2023bd14548c3a4eca818c91c2c8e1b43508353c1b540ddf06bb814950b2c84900244a2c7ceca42c780ecc8aae3b1f052542cb21240244c1001165c887e044b232dd197486520655019440d1c066e0260225fd12d4096b2491095b167f0a2a461d22cad1bbe86f04379237990d420d4603530353c1b3e0e160356036381bec070106d7818c90a4a85000ea2a17103ac68508050701d7938983afa0a840444021c830e90a841d5505db02f6d176e05e2064381d9909e40aae35eb0a2a4283013311d7c85e80dd401d99155c0897465ba32e90ca40caa032881a380cdc4c06187485ee45db81788190e07664279021f8155c0ebf4d6688968477a30e90b2004990319226b91c2e8d460d950a2a451b01470344409ba0477a30e90a841d0a4647818c91c2c8e1b43508353c0d8c0d9b06ef81be81bfc0d7702cb21225123c091f04e7826581d7c875e45db0140417bc85c402550130119b69ca346538175819cc132a14548c3a42a10111016568ddf4379237992ef486a103530353c0d5c0dbf0371038580e020daf02a0818c9191c0a26028886be508840ebf42e202aac0ecc84b40557025fd2e5a225e080088ee4477a28a91874854202220313818cc1bc70e002285c146c04300e43a171039268ddf437821a841a8c06ae06df81b880d5806bc06c7015043330075e421d0137038c288fe024501620092284520e50a19480ca206640675011f939461b9103b3272b40884087b0555a223d176e0cba44d5a32a812d4066e020422558260428a9143e0bc7075fa2aad118e087602372223d2b04198a37241b910ecd08ee465b8198019b408974447a11b90980897f455702498108e0956084507668477a2cad0b2c9b1d02c407185091284dc035c21d790d4206c62cb108ef4e320187118748d9e0384026e838c2858802cb21bc10de48d460353036380e02199805ef21d790ba80c6f061b813a01dce8ebe4280812a809948672467321948194e069a067d8649431341a900de218ee213708ef461d27114165685964d8e818e00c740489435c21a840d8c0d9b06ff0666009d00bde43af23af90b880501025506f810980866e4655032e810f6223e11de8a2a461d215081bbe86f0437921a841a8c06a6035c036fc0dc40d8e036701c04091285410ccc0124809340510024c01d791d7e9c1f05ef2175018de04b4027403af90a0204aa04bda132919b68ca719cd040044772171009681b9104bfa1d9919b48cdb433722aad0ca40ca7065502edc0ca206640675019640cd20cba04d5a11f9112e843c05038102112ac08a6020c22a1c246423bd14548542022206c30362286a606ad81b200e020bde42e206f280872157503af21370379c86a1035c0122509241b1d0595a37991a9e0daf0292a1400141e0ebe4218023b9095404c0466d2336d0cdc86520653832a80cc806690673032e808fc84ca444ba229c0a8a123214548c3a46d50377cd86c28a90a140588361108ef451521508088809b604dd813780a38051e03af210c0372207664dc9a171017ac1bab447f016200b2c8ddf435081ab81b7e06e202210150437242aae37246ea219bc8656198d08ef42a102cad1bbe86a1035c0367c1b7e06e20244a150415568876024b0223d09e20cba475fa32a80968066e12ff1b5a36e10b1a0ed104004597218711ffe0aae043f0225d196e865c43290329c0ca20cea034701a680cb20685034601899143c05de04d5a25a812d60408459fa25581756052e020c21529114c08ab0b0d08ef42a10111036c20b2b42cb22c7c161c0489435c21a840d5206d806dd02198cc9c11100de286a4035501b7810cc190e14fd08ee47ff815080888048a02c4016591bbe86f04378a1a841a8c06a406cf81ab00d7806d9038701aa80dbc043a04330124508a41b2c044ba223d155c087b023f229fd0cc88cce4296014c9159e0652032b02ae80c788684068b8341c0b0c05d402a005498477232dd197486520655019900cc4047e423721188118e04f11d7f048948ae8bde83508dfe8477a1264163e049a0d8606c450d4c0d97037f01c04135c0bcf17b70a2a461d236b80de418ac0a4b0a2a461d231d80c74052542cb236bd1a9e379a08928cb7432e21948194e06820342815002a4423ad08ec892f202b0a2a461d217b933e068d61d7e8897443f1acd8515230e90a8418bd0cec86878349e89b604dd813780a381aaa0d5f26b2016568ddf437821bc934e486a106a301a9812740d9f06fb01c04176c05ec45db81788190e0766427902ab810fc0ebf4225212d00a180cb744d5a1948675423bd1874854202c801918091286b8435081be81bfc69ce11de8c3a42a1018c91c2c8e17470da1a841a8c0d4f06ef81be81bfc0dfa06bb82cad176c048942f622c7c5e7c23bd187485420245069c81656859642c502c3c123c1a8d0319238591c2e86a106a3035a80db00dba037d037f81b6e08ea429902ed814f485ec42b60154429cc23b918748646058f01d99155c087e0d3d023a908ec8462042d01125196e865203320335808fc849c27c1054206b5a1ad91a8c06a406fb01c00176c17b211dc8c3a42a10377d0de086f24350835180d4c0d9f070b037d80e02063245db017b1176e05e2064381d9909e40aae043f03afd0968050c04d5a33a919d686520653832dc0cca044a424e047e8477a28a9187499e30d110426d091286a4035a01ad80da206da036e01b7834688ddf4379237990d4206a606a7838580e020daf0319217b9191c149611de8c3a42a102cad0b2c8b0f048f014c811d48a7a4af6815b00c648539470b215440d420dfe0bdd08ef447f05d9c2ef42cae11de8a2a461d215080a3c0a360cf1867c009129a010595a1659125e0590058f81638242a86324352038590d6c06dc036f01a8411d4853906eb829e90acc16261874844406efa1bc90d4206a60357035ec1c2c07010319217b90b200bc602f10221c2af424da11de8a2a42a1012400a100596437821bc91a8c06a606fb01c04176c2f7a187486b846bba1a841a9e0ddf06ff0386c165690900bdd0a2a461d2313832f619d3428f18c28515215080888199242c4016591bbe86f04378a1bc90d420d46035201a981b3e06fc038201ab00d780d8e036c81b780e1007010ccc01d79087404dc0248a114808b808ba0ccb03af91d9c85320280829e9095419a202f622f79308289bb028e030d9179e84f105350611861d2175018de04ca461b8339d1dce8caa05fb019e84e7428a909bc59620a840471045d014c853fc23bd187485420244a1ae10d7286a106a301b601b740ddf06ff061690ddc0b2b42cb22c380c74053202f6229e90aa2056c164d08ef451521508092408fe0c7d226d8137604de028e014780ebc992402cb2377d0de086f1437921a841a8c06a4035301ab81af60d9f06db01bf00d6206ce036c81ad80dbc07010abd013c411d488eb475fa21680968193e049b22c7c0b1c0766429c82f3c155c087e053d217b10892853242ea01971117c0ca7075f233980a0204aa099508ee4222021d8110e992d445f03af90954097b466d219b90ca40caa0332032e808fc893a111f0c3a42a1014c808c28a7a427422a9818de17b20c94146a187485420587018e832180b2b46efa1bc10de286f24350835180d4806a6037e01b640dbc07010299017b114f48bcf4535076883290cda8477a1508125e0b1f02c7061690d420db6037e014e4179e05ec46ffa1c011a8c06a4036c81b78a27423bd14548c3a4c61063b50c740bde4380a1a981b5c06f20292a1268595c23bd14548c3a42a10165920188ddf437821bc50de48de64350835180d4806a606a7836fc0dc406e4037e01ac40d9c0dcf035b01c041b5e054105ef2149518de092e024d012600a2404e80475223ad179e846142aa229d814d4055c0ad10c3a463b831d80b2c900817bd08ef461d217100b980ee744dd05bac30128c4e06330614111fc18620c55a1a841bbe185a463b85968515230e90a8406c906cf836fc0dc406e4037481bf00e0805410c44228d818ee0a0f031c813c40b2c8c1f037821bc51a8c06a403588373c0d6c08ea4475a11850a780a7702b4215710b1c2b7e11de8a2a461d261e016568596458f812640934063a04d701495179e0dae45eda1a98380c23bd145486f146f321a901a9e06b606d7823ad0a4a885a053b812680930051002aa03afd0ecc84b40557021f82b0825fe145489bb028e02f582e96858e0ed1065c46538679861d21ac01ad40d9b06ef823a90b2c86380587013a0230c23bd1454983d426f0147817ae184142c4012250d7086a10358035a81b3607022d5105964b4721bc11a8c381a11de8a2a4c0e2162816568ddf437821bc50d420d46035201ae01b1c06b60244a23a911d6850a0229011701174085a0b2c03af91d9c875e45fb012a80a0209ce4260219e5194e336e11de980d435081ae00912858802cb21bc10de28d46035201ac40d9c0e06035b167c8358035a81b3607022cf908ef4515230e90a8417174bdd21478146c048e0bf4812250d7086b946bba1a841a8c0d4f06b501b481bae0ddf03680386c11d68b2b42cb213c40c64885a02c4a3afd163c5f52187485420be3818c91c2c8e174350835181ad406d206eb8377c0da008eb4595a165909e2085a058f816251d7e8766445f0285910fc04b402860131012fe8cda43290337c19d404c2134d044402c802cad1bbe86a10357035ec0d9209364bdda2f180bc4221e135e5d2e11de8a2a461d215082f1c059646efa1bc10de286f246f321a841a8c06a403530353c0d5c06b806df81b881c2c0d8e06fb01ad80e020daf02a0818c911d6885a053b85e5111fc0590051385de913760bd62e9708ef4244a117012360ebe4afa95818477a30e90a840444048f05d782ef40b2b4bb3812250d708d7743508353c1aae06c606d501be81bfc0e1b2ed30c3a42a1011101bbe86f04379237990d420d4603530353c1c2c06ac06c7037d80e020daf0319210e4ac0c23bd14548c3a42c8012680c648525470b21a846d5428a91874854204dd813780a380bd603af25cb12e9685900b9d218c909540e16475f21a84117c0dd70b130542022202cad1bbe86f1435081a900d5c0d7b06df81b880d6c093642a0823ad110e8a77154f0c3a458f816400ecc86324557021f81c2c86a106b5023ad10b41584098115820cdd08ef42a1012250d7086b946bb21a841a8c06a606b50375c1abc0dc60370823ad0b128541042d029dc117c15f51d7d08ef461d2150811d48d6a46b5a1ad91adc86a106a301a900d4c06ae035c036d81b7e06e2070b036380d9c06d906fb01b580de2070006df015040c648b2b42cb21640163c0b1b0244a14e409200b0f048f8273c2b028532075f257d510b429ee11de8c3a423105b710d4806ba037881c30165685964497812250b100632458d87688477a28a90a840444035901ad00d6c0d9e036881b680db806de037281ba01bac0e070abd0589d18cc16a80b3e2162816568ddf437821a841a8c06b8035601af01b1c048942c4014282cb0075e421d05a39092285d402290117011740ebe4767212a80a020bf602652273919ce8caa0cf508ef4515230e90a8404de028f02f5c2d1c8588031c02c38091284e8035ca35d908c20ebe46a301a9808ec8d5e06e301b8410b40a7702a095f58477a15080888059646efa1bc10d420d46035c01ab00d78070e0244a10e80c788491422e022e8302423bd1454854202220595c0b2c8ddf437821a841a8c06b8035601af01b1c070e0244a14282cb0075e421d0124508a4045c045d03af91d9c860402550140417ec063c44e7217500cf484ca46550ce782ec89978477a28a90c388c3a42a1011100b1006380587031dc0c740489427403b390d708461075f22fd80d42047646ab81b181b540dfe042d010e42aea052545eda1d79142e0bb702550140409808cda466da1948194e0cee034d034ec0cf20626427221928137e8c0f190d08ee4477a28a9187485420af4216282bda0632470b2385d1c348e1b4350835180d4c0d4f0363036a81bbe0d5e06e301b841aee059642a081225123c0490048f8122808ec89cf042d029dc1d7c95f504cb014950ebc8a1702550130119b4865203320335808fc849c043d892b851521110137604de05eb011080ebc8aaa2b130c3a464782c6c0c8804f211b508ef4515230e90a8404440595a377d0de086f246f321a841a8c06a606a781ab80d700dbf0371038581c3e06ac035e036381bec070106d7812250a8206324acd056ed08e208ba048d812380a641581453da26ec0a380bd602210192115560ada0a730a2a461d2150808ec853c053b856a50a3c0a36050701420180e0bb6056b02f6d156e0c870279159b8515230e90a84044404e781245180e043a456b01378156e052542888191415b6236a11de8a2a4222024780920091f023b2273c10b40ebe4ac0a26ec09bc0bd6022101d79155604aa03b321301155c087e033721125195432ea14548c3a42a101495132c0c8e05db0bdb8234076884efa26ad0cf88caa0ced0a2a426f017642664100514548b2e4597a4f7d136c09bb026f01480111e8cb7432e232e90ca40ca70655019440cc80cd60347019a419cc06790695819b82a6285260294814a81c74073c03ca03cac1eb40f5b03d883dac0eec954a0a7e8a7a8477223bd1b7486de46df21a840d4806a6035c01bc41adc0b2b42cb22c182a6808ea42290247809128492023f2281c246423bd08c4092f27d304014597a30e92a1c14e845ef818b818bc0f6a07dd016880b4a0c4f062b03bed29fc113d02a101ae80de20df706fd81c001656859645db023bd0bd88bcf458f8154409128b0f0a2a8408c53f42cbd18748b9b02e88174818be063003d803eec0c500ef74a7f017b10e0094f8035210cb8597217100980897f44ab825ac59fc23bd1bfc87004380a1a840d4806a6035001ad80dbc06f2082d011d9165685964497914c8477a30e90a8414714244027f81e8e04810483818a818b40eea4a4924fc10d480dda06ef01bc41bee07000595a16590b128aba0a590532408ec8d6a43508379c211e52fa08a408be03c0212a80a02138b4265227390c240bab02eb0bf78597a150808ec941446b72297c0d4c0bb605ab236f80bd885c014fd105a4219011c40d4086a546a721a840d4c0d4f06bf0366c1b740dce070701b981bd6108f0a4e2297c0aca04b20275147e8597a29e90ad80b2642ae0154414d6056a42f6216d05ab415082196944d03520423c1bb406f106fb81c000b2c85894a3ea41690d4086a106b50383811d488be0567030dc9c5c2cbd0a8408eb46b721a981b7c0a7f453f2297c176c0b5642e005ec8477a2cbd1874944242420511c219686a40378837ec0e00070c0595a1659163e0590031922c380c74144d0847817b1179e85c002d00515414fc941211d70542082d210c80d4086a1036c036e80a6429ea1bce8deb43508353c1ad40d4e217308ef49f8224bc0d4806f1165708ef461d2504127e086a4035d01bc41bee0700038602cad0b2c85810244a24780b100632458f02c6c0c8c14254847a379d1bd686a106a7835a81a9c105a08ed04014597a15080bd88bb642d002da82828905a421301a810d4486a106a3036e81b6e053914f50476453fa35b90d4c36fa11de8b2f461d21508219686a4035d01bc41bee0700038602cad0b2c85810244a24780b1008ea4319235a91adc8646035081a980d400de706df04168211e0a7f42f622da85db410051a8e06b6036f037a820b4108f226f08ee4477a1ae80de204894595a12280b14047e4287092b851524bfd09ec09ef027c828dc1476131527ad053214f70b2e44dd0223d196e8cba4329032a80ca2068e033704d9c271613c245ef8396c0e980f6a07dd03f1926081e2a080288ef461d21508088813290595a16590b021383447f024bc163e049902c804e490d480d5a03620363c1b2c0dfb038001c300c64863a05ef22f6d0b8805c80847a2f3d0980897f46f3a37ad0952096703508353c135c8d6a06a70261920b4099b423a2107021cc10051a8e06b2036f037a82658905a26eb0b2e438d01ce41e540f3e07a381e9926081e02080288ef49b884cd9123c08e70244a1ae10d7486a1035201ac01b740dea0847829fd0acc041e08c308ef42390239826d086a4035d012250b10091f26bf135a08030b2e45cd81ca41d1e07b007dd83ef926083c3e08029336447304d4d0d4806b4036f037a8211e0a7e442b815b046d410051874854203620363c1b2c0df7038001c302136863242e202e58211e8b1b03230130112fe86f445eda12a412ce0d4605db2359c132c88da44c3a10a026d44cb10d48109b4847a379d1bd686a106a7835a81a9c4caa1a8e06b6082d04748597a377d0de286f2435081a900d4c06a006f381b780e02105a08ba8423c0bdc8bde453fa29f90b800b6a23eb0b2e4293038e80e7807b107b581e091ede89ba0447a32dd197486520655019440d1c066e0980a17140b8c2cfe0980926912ff04014477a28a9165e8c3a4908214980a52052a052b838e80e780794079583d681eb607b103d903dac0f6c040c05a3026e8111e8cb7432e232e9197686520653832a80cac0651033201a380d340d3b0334819b81a5e0cfe092e84b210d4806ba036b01bc40e1804894595a16590b10049003192323c292c23bd14548b2e430e230e90a840444035b036681b3c06de0703829ed14f485c402e603dbd0980897f4254849a40f049292047521170117c0489435c21a841aae06c606d50375c1bbe0dfe021c82cad0b2c858a02c4a319818ee063a03132149517b6899b03250285c176e077646432255c181c2cfe11de8a2a461d2150808e212750595a165924f20489435c235dd0d420d4f06d501be81bfc0e1b093d21418141e0bb60319219185edc49ac515449880b100b0f060309d78477a28a91bbe8de643508353c0d700daf0244a49880a4a9263139f04004597212b012b4040844b78b3f827804e1851521420141c0776425507828200223b911de8b2e4249023f808fc924644978233c1656878c4378a1a900dbc0a7a42e20130112fe896e025b02cfd12b610220c38854202220485d1bbe86f04378a37990d420d4603520353c1b0e06ac06c70373c0d6c06de06d7810e411d48a7a4229017100b980f6f4260212a4243c048c4583016100b0a07a94313215a10c9405f6028d231fc30a428a90a000a070292a1dd90a240987132d0b2b42c70f568515230e90dac070c08fb05258477a28a91874914042e201720172c11b0448381210092408fe08f6847d4165685964497812680b2010cb435201b580e00070c0292a45d418ee18ca165e8ddf437921a840d4c0de70380845d45ab41001080288ee461d22f7c1cb6074c07a303da81f4e0fba0627826e8111e8cb7432e232e90ca40ca70655019440cc8068e032f019a40cdc047e4260225fd238c86a406a38432d119e08ce079321051096c0415081104004477a28a9165c8542036b037680de20b2b42cb21268160c05894292a2ae80a00048c420b0102108b4896f04ad0b3f8200223b911de8a2a4597a30e922e286a4035d01b580de207000386042e01656859642c0816280912848a02c40247809200525450b8323c22ea063245f382fac1cb6074c07a303da81f4e09ba0447a32dd197486520655019440cc80cd60337011f9125684c044bfa1188084404a90475210211ad684ac06a301e290d9c275a165e8c3a42e8817485edc23bd165e8c3a46a381ad80db406de06f50432d20b4047648a88456c16ac85d102e90317c0c600bdb4244a37f90d421ae211de8c3a431703178189e114c0244a16590d7086a11bbf040142a1022e8116e0532228304014477a1508123c0489435c21a841bae058942b301178226629ee0802910d089921a901a8e06b6036f0432d20b40a7f453f211d9083c0857082908ef451522cbd18748542035d01b580de20df70380042e01656859642f722f790b0205d205db818e821368489472d83d181f7405a2024802ed91374052542620223d142e0cb743290337c19d404c2135504004477223bd14548b2f461d2241c09080492087082cad0b2c892f024d01640219686a4036b01c000e18052542f7231dc0ba410b3431922ab81cb6074c07a303da81f4e0448465ba19710ca40ca70328819900cd20685023f2432821ba10220de290c7435202338865c100111de8a2a449781268219686a4036b01bc40e00052542cb22f790a000b0602ea01231105c152a1a8e42ea084010c7085d8b2b8200a377d0de286a1035201a800d6c06de082d0105108ec841e14ff058e0f9906b6082d08eb8477a28a9187489fb027f05258477a30e9120e0b1f07bf063284dd0223d19748caa0337097b820023ff81dbe0f6608110400425101d9020441871155c0a8e4547a2a6918d40b160c4d08ef461d21ae80de207000386012251656859642f7216200c8c18ca165e85c805cb0b568477a417061d423b90b900b96083f8420820f6876203b2107c8477238d81c7641f211dc873a073d041b823f423b911de8b2f461d241bc08fc906e429303ca80f5807b007b5105d83ca10648200219910ccc86520655033680ca804c044bfa2518204423bd165e8c3a427d03cd80f3c0f4605ab2379d20a637aa08028431021904148477a30e90d408d47435081a901bbe06ba038602cad0b2c8b1e058f818c90b10122608008fff03b601eb820441005165e8a7e453fa29ac0a6c102d43520351c1bd4041442988b568200a408c14fc8a7f429b040b50d480d47035b01051083c11da187486f1038001c3016568596458f015440c64863a0bd908ef46dd21b791b7c86a1035201a980d7006f106b702cad0b2c8476458f82478244c11f90810866646550654847723ff80f4007d108fd0a2a4328017b90b2c8701435306f28200223b90ca20664020423c9c1eae11fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20901 24996 == pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20901 24996 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 4 (by decide)), (sz.scIncC 12 4 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100)) (b6 : f 6 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b100 : f 100 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 17, 41, 47, 56, 65, 72, 77, 86, 168, 201] := by
    by_contra hno
    have : (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b8 b20 b23 b28 b32 b36 b38 b43 b84 b100

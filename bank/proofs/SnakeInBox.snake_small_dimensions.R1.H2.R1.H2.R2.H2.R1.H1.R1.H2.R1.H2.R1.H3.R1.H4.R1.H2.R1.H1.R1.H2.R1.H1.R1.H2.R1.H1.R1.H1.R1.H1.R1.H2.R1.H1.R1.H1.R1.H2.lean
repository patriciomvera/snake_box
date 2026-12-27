import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 118482109776551452418818180)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417976457)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325255864341) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702859460773) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 47834057990151) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901101244610)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 121509793849485) (leaf 121510062301381)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967755)))) (.fork (.fork (leaf 122609573945543) (leaf 131405666967751)) (.fork (leaf 114912858267791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192721)) (.fork (leaf 114912858316945) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 134705007239381)) (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (leaf 52232775720983))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 1777753)))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526963769369) (.fork (leaf 136903762043093) (leaf 136903762026649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))))) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 122609976598687))) (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 16309346531)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915945)) (.fork (leaf 136904835899561) (leaf 147497805479605312215908520))) (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129722695761)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69826975162455)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 136905775554777)) (.fork (leaf 136905775554745) (leaf 141303956300009))) (.fork (.fork (leaf 141303956299993) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (leaf 4227337))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4309359) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4407751)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407775) (leaf 4456927))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 483339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 1794187) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12215017526))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201489432)))) (.fork (.fork (leaf 11274616867) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1990819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 15771959336)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 109962706092076)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 109962840309806))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 12214558774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794243)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 1925339))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bd17e44d4a6539209fc9294c37d417fa16f306aa8c22419960a1b056d8381c100a1ff90bc982e4c188617c30571836143e060b0d047d8212c7e913fc985de827f25f930ca90705823ac2f961f8695e4cab44100133c99600823ea4793094106c04f7261c260d131ae4c7c0c2ec60e0a9ce4c385414c929c98fe485bcc1ad6098714c4832a26d9308010bb0833841b012ac999908290265930801047082d841b012cc9854c87a6410d124c9860082f242f920e611fe84832610960b0c9fa4c272c170e0e0a9ba4c7e2c1c152749853d8332c2ef62fb1162448d2613960e6a9ea4c205c1a092d49853d835ec4a930ccb06e585dec130e0b0719b84f926101217c89724c2bc42f913649860082c141a0a0a390bbc8290244930ca90f488360258930bfd04bd835ec13960dcb048d82c1c47113f8985fe85aac135609cb0be58246c2e0e23898ffc820142f260b930be18e62618861f0294c4c29f41c15318984d58d222431308010fe485dec11f60afb06658272c2f960aab0bb582f2c69130db105d88264417223bb09844c200417fa08cb0bbd8261c66e20d0704e58246c100a1ff9046c833641b023909843c87c0a52130a7b06bd8332c1b96177b04c382c1c5f6233709504c2b443f4a17450fa287ad415713409865485bc43d91380986ee87b22501308bd07054c0263d12200986ee85b227fe30c6906544bfc61052169904cc821a277e30c6904344afc6118a1e8d0ba248fc610720b049ef8c5e4c172608e305718e7c617fa16f307098344c7de31f030705823ec13960b869d78c5cf41bf92af18634821a4196208709e78c7f241bea17190f8c832a271e30d6b0bb5823ac199609cb0be58381c11f61f8719b84adc614d208e499b8c2ff42de6179305c98238c15c639718f818304c1c15317184e58246a42e30ccb050d820125ce30df5059a87d64161a2a71856d87b6c199609cb0bbd8246c5f620bf89c38c332c2d960b1b054d8fec63e0a0b8497d8c2ff41b46303093d8c5b2c16753bb18654837441b0133b1853d8d9441af53db184da82ba25b630bd3060a4d6c6120e25b19b888311273630bed04f68346263630dcb06bd486c61396097a9f58c7ef419512eb185fc85c84100926b185da87d127563086505824aac611960bcb066585f2c1c0e0afb1190492c61802210104144a2c6179209610b5387d1c104d2f318f798964415e60cf305698ccc62e660d0a9198c200417fa1fb90bdc87c0c1b022931857d8c4c62f960bca9098c200417fa0d81046582f2c199617cb07158286c15f61ee10f8183364100938318404828245c0130318bd187c0a406317c91fe8c382414812fd1841482f242f9208490ff8821a267a33711070d48f4619960e069ee8c2b441ae12dd18558825c26ba3080106fa82264161a0adb0f6d8332c139608cb048d87fe455a31f6105708360245a320d105fc8286c12360ccb04e585dec1a0e23209068c20047aa223210bbd82bec199617cb050d82f2c42a13d5184008381c1a0e0ccb04e58232c1236215186c082d043ff12e518665829ea6ca30ccb06e585dec160e23209928c38e414723c518541823e41481345184ed85e4c1b960b069428c5d1c158e1f470b6382edc12ee279192c8833ca7723259105794ae464b220e4c99c8c2c1c47230b0d06e58276a5b2308690458892824b231ef30fa585d2c1a1531919d0082cda432317fd05418e7844d2136918fa38289a4d2308290bfe82a0c62220d37059b85cc4198e16c7043887c5c10ce08d105228c2825e230e070bc94dc462d960a9a9388c9a8414813b118b6382cda5623082905138389c3e8e0cc70bd382c5c10d20bb505a24c446180217fd041c830e41482261185418371c178e17369908c300410520a9305be830142fce1fe7040b87d1c198e16c70ba38209c2f4e17170fe38259c124e09d71170829042e6231e09cf0c289c53c31f47049b4c78610e2097111b08234415a208690b8e87e241bda09609170c300410520a9305be85d444f82087106b882884156208b10b8e821a41b5a0bb505744cd86176a0cc491b0c20a410e21f25046885bd410d1396185008394252c31f0318b0c332c2ef5216184658332c1c552e6185c285e142dc60e509d30cdc846f412a619f808c98618020829049b82cdc2e6e1f470b6382f1c144e16a704338371c634137a18600820a42fce0817060b87d1c2d8e09c70ba385e9c124e0da718d0c2904179217c90fe08d2826d4317e7068249a862e8e3aa18fa385f9a554328410bfe4ca8610d222a186428319c138e09169a50c7fc45b8124a1841485e9c2e2e30a1843485bd412493f218fa385a9a5e431f470b8b4dc862fce3f810fa385e9a56430b7905414cc863f1208689190cf08417f93d2186fa8329416260bc49290c341418420a6105204c48611f20a829090c37d417fa1f0306e1821cc2f66095506694c886163a2d009110c381c17253c2185c985e4c14261f630f814e0861482282186bc8341260430a271010c7d1c2e8d3fc185fe8268c17461f0293e0c20a42ea20e21043887fc41162086896e0c21a41832087092e0c7f242de6083d061e87bf243830df505fe87c0c2f8617f90ffc829542fb132c18fe485bcc18160a0b06544d3063f920b7f059f832a2518317fd0ba1832e24183082906b8825c419a20b3104344ed062e8e0ac70fa385b1c144e16a7043382f242f92082906b8825c411d20c1904344d906123a16e30bc94e906180217fd18c087d1c2e8e17a7049b829047f02284185828c10614c60c6305414fe0618020829040b8305c2d8e09c704938369c179217c9063087e2410e208e904344c606180216a70bf382f24160a0c0506318298479020a409140c271c182d3c818bfe85d1c1b8e1f4705e385f9c2e6e0b051f80c298c15052f01860085d1c142e171705208221419f2173104924b4061802082904b8835c43e620cb11080c7d4419a22e018520821a4158e3a018b638219a54030c01041482244192208709600c272c2ed53401840087f2411960d6b06c0821fc1951) (ReplayFast.packedGroup 6 0x3cb5854982df41cda2f3506df8bfc410e20971056885c725e6b2635049f8bfc410e20ad111ca4ccd610521ef306b7896445fe217730438823441a8a08690726827d46c6b16d30685498d610520df50f798bb5415a20a71043882c741632098d17f882f54126a080f04a782afc14be0cdf06ef822fc3e8a0ca50fca829d416260b6306c988b54160e1f3511c84bb56185a28e51caa87d2c2da61772996ac332c18d522d5926a8f3c4542a34d591e8835aa49ab16f317aa8382c130e0ccb053d8ff225eab087d04fe829ec19960b1b0f4d8251c2e0a0a4b1e90828cc10bd395586fa85bcc4b2a0e6d11ca82f54101e094f052f8377c3e7e0ca50589829d4772a3f9504f9821f45a0a20559728827f27f2b327917cac27f41bfa0c7d143c4ee5615260b7d058c8d652472b0a9305be8bfc46b2b171d04b84965610521ef317f28ba54101e2be505874ba563de60b3f100a88a541b16173f068548a561bea0bfd0b7989b94542a31150f818b4545a8a0dbd04fe829ec19960987070585d8c1b260ca5072f4b4561bea0d5f057f832943ec60d92988ac5bcc2ef608fb06658272c14f60b871c724a8561bea0bfd06868f3c41b260b930bb58260c139608fb0f8148056494a25e513124bf9610521ef304a78333c57cb0d0b17f88b51410e2097d1af2c234410d125e58b7989b947aca176307058e6943f0e2fb91e7849b962de60e0705838332c1b960d6b04c3835ec79e238e591628382a51cb1fc90b79820f4187a0a3d055f85bfc15fa2ff1130285a4410e13d65931282cfc2e9e0df505fe891941632171906868f3c410e2179306b585a4417060ccb04bf834ec50f20aac9232c37d417fa39a51162829ec1cf60ccb0b65828ec3ff60b3b04168e314194a179305c188fa412fd39a586fa85bcc1c16098706c38332c2d960a7b0403827f4718a0dbd06528a514414a0afe9252c7bcc1b160d13052f8342a414b1fc90b798382c130e0d870bc38332c2d960dcb053d8266c100e089b04fe837f4718a1705143c87fa42fd20dc49312c2ff43e06177b0fbd823ec199616cb04e5829ec1156099b040385dac3e360b87059f85bcc2e0a39c5048982c4c1c16084f04af8f3c475e139c58400837d4718a0ca51cf888b142e321ff51e78837142e020a309162c27f41bfa0dbd0b9e8a51415fd38c58f798297c2e260d8b06854fd1616420d8097a2c25e41565374586008289c124e1f470b6385d1c102e257896a2c5ff4588a29450f9183412528b0c010bfe8c114588a0b050682820e415460a41060e8231c198e16d69622c2a4c3fce2385066387adc2fc530458bfe8c44415060b051d50824da4f0b0a7b070387bf412da0d9291c2c30042fce1fe7040b87d1c198e16c70ba382c5c124e0a410ba8820e462f13a8585fe85bcc1b26091305098382c50f21f031c42c360c3d152885860085ff4700a0a410ba387d1c2fce0b0506828c4441946173f14284b4162de60b1b0f4d8261c2e0a0e0b068982f127c0b0d1307054b816105a0ccb051d4981617fa0a7b073d8332c2d96177b059d87c0c3ec60cac9c02c20a43de61751041c82c143fce35f90663830d4126a0b1705a248fe6160a0d0505bc8c4426bf30c010bf38205c3e8e16c70ba385e9c124e24f89b7ccff041746177b066582f6c1a7608cd0b964b3e615e609c7043b493e614822ff10ba8821c261f30c010bfe87bcc14a60e530fcf823cc176e08770fa38271c2e8e0c1712bcc8fc4148139798520824e41505317986628263410e13e79849b82a0a5cf31f4705db4d9e65fe20870933cc36942f4a169e953cc2444195d32798b79829ec1af60ccb06e58261c160e3ae8943cc7f242de6173d0f9e8bf225f7317cb04754dee63f920bfd0f7e87cf419520d6b05b585dac199616cb04e587bec1c0e08bb047d8364c7f82098304968218c3d861f6c915cc2ff451721ec31d9c87db444320b6a945cc2ff43e0608630fbd826cc2d960d4705254ece617fa1ec30b618ff6414960cbb06e582d1a4a730bfd0f9d85dec72d21f6c909cc200417fa16f30f7e821f41ada0e0b06718364c120e16cb0bed82cec2e5a0cad05c1880e6198208cc9fecc7f243e7a092d065485fa43ed92bd98b7987bf418fa096d0656834ec1676173b066585b2c1b960d6b04c3827ec1c8e2b6907054ab663dfa096d0b9648b663f9216f306b58261c1c16173d0f7e831f412da0ca90b96835a42e761e8b06e58391a66b316c3052548d66177a1efc9eacc2fd43ed12d5984bc823d41a0a33a906924a56610021fc906fa82ff42de60d6b0f7587cec2ef60987134c8364c120e16cb057585f6c16762d99070585cf43dfa0aad063e82e0c19520ab50fb485b0411992d998fe4837d410fa09fd0f7e85bb43e7a0ca90bba835741031269985fe85bcc13060ce30f818382c3d86087d0b764926614761f3b0bbd87f344ad1209985fe85bcc142609130b4987c0c1c160b830b9e82ab27a3308010b79838ac15560d3b06d8827843e423c190f7e85cf41a5a0e0b04768361c443316cb045d4f0663f920bfd0b79831f412da0ca90bb5823ac139617cb047d87e1c3e060e0b05c188fa62e7a172c9ef4c7f242de632e9043e831f419520d6b04758332c2f960e070fc38eba61b262ae986718382a65d31efd0596834b41b260aed1274c92a41c0d38e984c382e1c199609cb055587b2c65920db093b4c32d42f093b698bba8292a56d31fc906fa832a475520ab51934837f24ad323a905fe4e5a63d861f0294b4c7f24172625a90bb687e1c3dfa17cb05b4823ac1951326985fe85a4c3d160bb306c18218a48d308010fe482f442fa222489034c5bcc1226176d0705822f43df93ba9858982ef415d933a99d5085c5a47530ced06c987b0c13061f0292d4c2ff42de60b930bc98284c122635c89754c7f241bfa26a984b487b2275531fc90b79835ac130e280906544b2a61bba3fc89a54c8ca4176124a9866587cea71530c650f8a4a2a66d9230a9846587b2c17960ccb04e585f2c1c0e0b87057d8cdc246530d2104d84f4a63f7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ea3053d839ec1af60ccb0b658372c11960d6b0f7585dec130e0b3b062387aac160e1f030705882642e7a0d91123485e44501a0d8106d8832a478320bf50590820625d470bfd0b798ac8c3e060b8306c18e88c19960aab069d8381c757a173d0f9e8a1e41c1617d104d88e3a41b223d189591c5dec3ef608fb066585b2c139609eb045d85dac170e2e83105e8d2f25c470a8312c887ccc19e53a238b798261c45b20e0b0b9e8af625847177b0fbd823ec199616cb04e58381c4d8609eb045d8351c2ed60b8706c987f241bea16f306718382c10fa2d990f7e87cf47fb20ca90bba8d40a4d873d8304fe821f47f2932c385de8dee245871f030f6182ef43f9216f30f7e8dee413fa27bd049682fa43eda22b9045d88fd41c15334387168b90c16323cf10bb58272c11f62fb1058f82b44780608709721c5ff42e7e177f187e8289c124e3c030fa385b1c163e0937053b87edc5f62177b06658964414f62f7d1ec1827f412260c7d1ad64f60e14f60dfd05fe85bcc17f60e0706c98260c66053e838f9982a0a5d072a830fe44da0e1a1625910699833ca550717d11034832a2450717fd05418c11441fa09369241c20a43de60a35049a8347c780626f506bc83414675209249581c331c19ad3303864587b8a46072fb114988db225a07087d1b014d40e12ba0a4a9281c7bcc126e0b370fa385b1c176e097715014d80e13fa0dfd063e8eaa254072591068582ccc19e53c0384938f9f46e8a16c7047c8f522500717fd0bd38219c641a1f470b6385f9c166e0b050682830e462413dfd86fa832642fa236fd07038332c11960d6b1b64891a4176136fd92d48261c170e0ccb04e5829ec3d9629691b6482ec249fb17fd06f185d0c2e8930fd85688d9e241fb1f4706bc8da825efb1edd15be89df615e63b7d84e982a0a56fb1ef30f6e833cc15e60d331b1a4d5f62ffa30411fde4e5f63e8e16c705138219c4db93e7d8bfe8289c124e1f470b63824dc102e276d05414f1f63de60d050bf387d1c2e2e0a770f92881f63dea0d0a9fdec2b446c7a0d79129e49ef61bea0bfd0b798364c6f720983049687c0c4ad216c3045d832ec2d960dcb06c382d1c76d20e0a9d5ec2ff44f0a0d930b968284c17061f029a5ec5bcc3dfa173d07058244c5b3120bd8555834ec14f609b10bc88f7a4142616931e0c48cf63e8e09c7053b821dc4f21253d868285f9c102e1f470b6385e9c124e26dc9b1ecc8346e8a26dc9d1ec2af413152a3d8bfe85bcc15260e5f06428a434168a1f45070587d0c161617e29feec5cf446b12fdd84fe821f418fa2aac9deec2ff42f2a0dd504ea82b543daa0caf058f85f7c2dbe2bc90ffc820143f7236dd8b6c87c0a4dbb360d17f8835fc10e232cd1116881b441da2fad17768fd7419960e071dae4fd7610520d6b051d87cec59d93b5d8fe4820a417fa16f30f798c474533a0b1304898284c1cbe0e0b0f81822c42e620b0b0bb1821a418d20bb50654835ac199608471cce896a43d462fb1058f8275447f217e7040b87d1c2d8e0a77072b8342c4b221ef507264e67674da2fec94cec7f24693a0bbd0f7e822f419520b6b0fb585b2c1b9608bb049d87f3415d9349d8414837d42de60e0b043e8edb43dfa0ccb0fdd82fec6a3a0ca5072f822c410d20c69065e4d47617fa25a906c98260c3dc5311d8414837d41b0e17870fc385b2c1b9617cb045d824ec11d61fcd1a60831a410d208b1072f8329416263aac97f6c37d42d4a0c0d058f87a2c13aa0d5305a985b7c2d7a0b090fec82ba4182a0d670b6382e5a5ddb08290fbd823ec2d9609cb045d85dac1c762ced9a6087f3418d2086904588eea41cbd20ed841485ba410d20bb5193649db618720b049db6c5bcc14761f3b04c387f341c1609130576495b63f760a7b13364a5b6120e0b070b658372c10f60d7b1336c32f43df93a6d859e889b254db1ea1040c4c9b62d7a226d971683774195d2c6d8bcb87e5c3e8e0cc7062b839dc5721206d8b5982ef479592fad8414829ec489a0ccb0589835ac1cbe34c104588efc26b5b16f30bbd823ec199609cb053d85dac170e0dfd14048d302755b256905c94aab61c0e3df506658eaa2795b1fc90414827f414f6244d066582c4c12260a1306b587bac15760dbb06438397c11620869063482ed419521f1d0b5e8b8b4195e3e2d9926837d25c5b0dd5060485f2415d21ea706638259a445b0df5044c8343479e20caf06b582dac2ed61f6b04758332c2d9609cb06e585f2c1c0e08bb047d824ec3f0e1fcd12d487a8c4ad22fb1058982c7c1cbe0dd50b988e98447f132cd86fa87b74499a08991a66c7f74195d24cd8fe4820a42de6218d04f98d13416260a13072f822c410d20c691fe4829ec19960d6b0f7582aec1b760c870654831f42d660df50f8e87f74195e324d85448206411ba0e7504994d1367f92244d8414837d414f60d7b06658372c1ad60a3b0f9d82c1c3f9a0aed063e8d30418d2086904588397c194a249905c9486362de6348d1fe4829ec19960a3b0f9d8261c3f9a0aed043e8382a691b1fc9041485bcc16260913072f8382c116209870fc3821a4199617cb0634829ec11d60ca9063e827f2721b0a89040c4a4361bea0d1305ba87f127c1b1fc91e9485bca6c1b097f0bbf85cfc541b2ff119104c836180217a7043387d1c2d8e17e70563895e2501b0bfd0bb18e2142f253ff58b798381c7bea0ccb0b9e8afd6130e0e0a99facf3c413f923f58b658361a7beb0e0705838332c1b960d6b06bd8f3c41bf921f586c4820627deb0d7f05588397a6deb2e790bd349bd619fe24f49d7ac37d41a1a3cf11a6a82e4a79eb09fd06fe85ef450f124f5860085ff42efe38051442829043dba1747046382b1c3e8e0cc70b6385f9c1a2e0c570f6b82edc2dae08670bab825dc160a0d0511fc8c4443fb20c390f5c87c8c3ef20cc3065182a8c666a2bb5050e8247414e20971056887cfc5fe12bb584148f2d44b6a2635049f8c6d43f7d25b58414836fc2ffe31b592c88bfc410e20ad1046883514185a08690726824641839) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8b1103cc3ac1b253c07873d88d62580f0bfd069d82cec199616cb0bbd8241c7ff71f0305098364a6ff7179305838372c1af6235899fdc32543ea923fb840082ff4129a0b4d0b96497ee3f920df50b7985f543faa0b0c9f7dc20042e5a0cc1065649bee14ee0d0a9d7dc20043f920b110f88832b279f71fb905dc87dd269f70df50f9a8239271f717a30b658241c2f2520fb90f58b1ec3ede256a9bbdc7f2418b617db059d8221c188e08cd0f4582ab456e208d29cbdc7bcc2e8e0ac70fa385b1c176e097706858964470e52a7b844e8367264f70c0107088204414812c7b9aad884ec50f61f6f1e1d4a1ee1bea16f30bfa87dbc5562315b119082d5414aa0e0704838332c2d961eeb0f9d8261c128e16fb04438daec7fba0e0a9b5dc20043f920bfd0b79827cc1226087d052587bf43e7a1f5306548e7ac1b020c3305ae825743e0608191fec85d343db20e429e9dc5a9c174e1f4705e3829dc18ee313b92c887dca42770d6b1cad85bcc1ad608eb066585f2c1c0e1f8714754f0ee3f920bfd15588c56c46420e070665835ac3dd61feb0f9d8251c75b61f0305098d76c19521f3d11ac4d76e1bea0bfd063e87bf42e7a2eeb0bba8e7ac1496082311684eb6e3f920df505fe87ff446b60ca9063e87bf42e7a2eeb048985dd473d60a4b1168828cc16ba0e7904188206246b71f3d0f7e821f442b5355b8bbd8cbac72b70ccb06718bc4262b73e5b10adcff745dd53e5b840087f241bea0bfd0b79827cc1226087d197582e4c3dfa0e0704838341c160e1f3d066585b2c13960dcb06b587bac3e760947041582d6c2df6088704958256c13b60ca90bba8292c73d60d81164d87d8c125a1f030fe187db25937249b16548826a49370bfd041987c0c2e9a2bea904dc20041bea0bfd1a8d87b0414660c330f81837643eaa37eb05864d46e1bea3a1b0586830cc17fa1f030ba68390c6fd61f65120d4e86e17fa0c330f8185d341c861f530bb28906e16ba095d040c87db42fa20d2d06f0827026fd71f530b5a827641c852beb86fa836cc3d660b0d07218376413b216b49cf5c20043fa22a6d0b76487ae13fa087d17ca4bbae2de632eb070588c8447a209869975c5bcc2ef608fb06658272c1c0e0b871475c2e4c61d709130705483ae100208050ffc821e43f720d81056c87d7a66d72bc90402894a42db216b49ab5caf241009256b840085bcc3d4636ab17d88368c2f46177b047d8332c13960c9b05ed834ec1c0e1f1b05c38aeac584609130b498382c2e7a2785156c880e419592bab86fa85bcc2dc60d9305898244c3e0a0e0b0b9e832d43dfa084506288f0626d570bfd0b798d5cc10260b1304898284c2d26256317ca87b745d96377305c18360c74460ccb069d8ab642e7a28790bbe8382c2dd20d870b65827ac10360e5b058f89dcc13aa0c01041485ff47e960e5904ac8356413ee0b8f05b787bbc1bde1fef0fd78241467a608650bf38305c3fa62d590fa38271c1cde17a706d38f62c5fe2086906178fb2e181217c89765c20042de63fc10bbd823ec199609cb069d82e1c1c16173d15ec89e1455b20cc11b7c4fd2e17fa16f30b598ddcc1d060b830bc18360c74460ccb07158326c1a762ad90b9e8a1e42efa0e0b06c382e1c2f0e16cb04e58372c145609eb040d82eec3d961ebb044d87c743e0a0b1f04ea85efc3e9e27730fbf8219453153d8b8400837d41cea0c5518794e62e166a178494c5c20041802388b170585cfc1cbe177f1605837744fe60caf06c08366474c20e411c104e22e180208290bfe832442f521fa9054785fdc72160ddd05bc82bdc15060d99049b8da445401390b86828f1f4182e1f4b0b698b3e25c1708010bfe87bcc1ca62a5306ee89fcc53e60d809605c5ff42e8e0dc7142887d1c178e17e70b9b834146fe70ca3054149fce10020a010fe885b341b120be106d085b7410320d15063c4a7ce10a21f8498f9c5ff42f4e0867053387d1c2d8e0bc705db82cdc1aee2e229e79c20041bea1795056a8387c1cea30f386448225410320ca1053c4ddce76e60bfc93b9cf5cc163d3b738f818218c2ef60ccb0f7d4f5ce59522a7896b9c377413f9357385fe8a9cc64260ccb0f7d8381c1b2616e304c18338c584622c29539c81cc3dfa0c7d19614f1ce16960d0a9639c274c133934738b69891ce176e0af29c39c5b4c15e5287384eb85b1c102d207385fe85bcc2e7a319316118aacc7f2a0e0b0bbe8261c1b0e1f871ac98332c2d9617cb0703822ec11d60d9304c18e5a47fb12ab386fa82ff410fa09fd1bdc87b742dd217751ac98274410623b9306658251c14961fd30b6187c0c1d060d9f058f899e452660ddd153c4a4ce426617bf1619484ce180217fd072c8256416de1eef06f787fbc1c0a09d519e94b0ce10523dd31869836a417520dcf0fe78313c13aa33d30682825e414660e4e99e9c5f9c467a0c169ee9c300410520a910f8782a3c2fee09d515698a804124e3e7d0b6382de47a912ad38bfe82934191a0cf305db87d1c2e2e093715908249261a709d515298ed4c74a61ebf12418297a76a71fff05af8f00c450626f5057c83414182e0ddd05198271c2d5e083f06d38366418920bc89d29c7dfc60a52a538bfe87bcc14a630f90baf823cc1af2087711408341260a7082914018f00c10d2379397f88234410e13b9385fe87bec1c0e0d9304c1824b44571359393de8cba41c0e0ccb14ac4c64e1bea16f30b718364c1c0e2fdd066585df4130e37b9070585dd410020bfd0b718364c1c0e090706838332c2d9609cb0465835ac3dd60b1b0f9d8251c15360dfb16cc8292c10621fd10b6187c141b0228b9042885e0c3f0932138fe485bcc1ad61eeb0f9d8261c77c60e0b0b9e87bf442720c7d14ac85e4419513be3843e8b6642fa237b891f1c20043f920df505fe829ec1cf60d7b193c8332c2d960dcb043e8232c1ad61f3b0bbd8261c128e0aeb0f5582c1c1b260983134c87c0c4a720bd10be8891a42d86092d06c0832a417620a4b06a08f5624ac708010fe4837d417fa16f304898284c2d26) (ReplayFast.packedGroup 6 0x2c8f072387a2a453f174f0fe4832a41ad6176b0475884ec199609cb0be58381c108e08fb0fc38ea12563f0c110bf082902463f08010fe48ac5c6fae23ef054083a0416e21771059485ca41bea3fef04068377457de0bfd06fe839ec510e29e719d885b2c1b060c470f454ffbe57de0ddd056489fbe1bfa3bef90d8839aa57df173d14f38b2a247df08010fe4837d417fa2c6f0514838a412521f3d12b7826043f320a5906808280c1a0620fb073d825ec1af629e70b658272c1b960ab506fd82c1c2f2616b31eb78218a56df0a110ff08290246df1ef104694f5be1bea0d551bbd4d5be13120ac892b7ca1bc41f6216f0f518cec242df0df505fe883ec510e29e719d882e0c1b0617a3055a8ec1a58df3b0f1837838fc10fe286f9b9b8b2a260df1fc905fe85bcc735e083d051e82bbc4b8233af99d8839ec510e16cb05c182cec2e5939af840082ff45c5e1f99042c831642dee096f06808280c1a0620fb073d825ec1af629e70b658272c1b96173d059582a6c2fb60b3b048d837ec160e3ba70bc98e4bc2d6608629297c7c747c59392f86fa835541bf216e105288ae9a5c5f1fc906fa85bcc649e0bd50bea87f54106a1ff706078353c197e16bf04df8ef3c123e0d55121b8c584606d3bcf86fa8973c18aa0b0d06ed85f2c16f62ca892e7c277c439e1ea319d88b2a2439f36cf062f82c4c559d36cf847a8369412f22cce9567c364c160e0dcb06bd8b2a2599f0df505fe8b2a41cf60b7b14438cec42d9617cb0bc182a6c1bb6178512fd87a7c1caa08df0fec87ad4140a17e7040b87d1c2d8e17a7053b8395c4b222ff107264c93e3f920df505fe85bcc751e20fb053d839ec510e33b114f38332c2d961ffd05c18360c3d4617a304f985cf41ad61eeb059d8ec1c64f20ca90b9682fd478320b6d1c864ea3e10021fc9058887c44411e2ca89647c5bcc3e76098707058244c10fa0aec9047c2ff4510e29e70ffe85cf44c093b0f840087f242f2a220f0440832042e221f110f94822a47c1e09d506fb4f83e541e173d1d7d82cec71f62c069507cc45c5f622c169107c93dc69ee30370665835ac3dd61feb052d85dec190e23f71efb825bc13be2437046a8247a47ef0ad50fef4f7de3f920ca9063e883ec1af60dcb058385e4c1b260b1304898284c65ee0ad505374cbde7f822fb104998275479e534f7856a82f7a49ef08010fe4837d413aa1ed510bb8260412de0aef04378c0dc41f60ccb05bd8a79c1ad617cb0f9a832a41bb62ca690bbcb1dc606e2337066587a8c1196177b161b8227c123e2fa6963bc20041bea0bfd0b79825341a9a0b4d071f821fc16021f01056f8dcdc43d628b70b9e85df44a2e0913143c8382c1cea0c8904c38361c199616cb069582b6c1a7609eb0586822b410320b350be882942516f23fb0f7e834ec18fa0ccb1a004dcde1cf629e70b6585cf4167623fa919bc37d417fa303706658232c2ef62c37044f8247c143e20fb14f38a21c6762173d0f9a82d4c17063b06961bcaf24506e243792fd8bec468a1283793a48bf5a606f0adb053d897ec5faf25c1107d4df5e17fa16f3058185c0c3f26085306298302c1416088f05e78200c1c0617f3194b87f245b2e0c290f9e8fd5a55af0c010bfe83694160a0d0505bc835e472f138d7849b8940c3e8e1f4b1a394fd5e1bea0bbd06ee8b2a47bea0a7b04bd85e4c199609cb06dd837ec11ba086304c4835544cae0c3e972bc29ec63ce08dc932bc28543f920df506ee8b2a47bea0a7b04bd82dec1b260ccb04e585f2c162608cb0fad839ac1bb61f7515e482c341cd21ec896cbcb2a414f60ccb06b5836ec65820c7d06ee82a2411b936978bd3821a24d2f0a970bcb839943d2932978fe4837d417ba17550fd985a1c3d0e0ccb04e5835ac12f609fd06fe831f43e7a0ca8958bc7f242de627a7041e85cf411fe2a16928bc364c49d21f6c948bcb324105131178b7985dec11f60ccb04e58381c170e2206950bc2cfc602d32178b698342c1b160e0a960bcb39c2f2534178f79831dc1aee3682940bc9f9c2ff930178ba78243c5fcd3fe786c882ec25fcf29e705df883ea4fcf174706e38e5ec50a21f4705e385d2c1a660bb70b9b89df253cf26e70b794c79e19960dba90f3c236415b216b49773c7e546dcf0b35058649b9e14f60d7b06658372c130e0b0711034b39e1c0e2eeb06658244c10fa1f3b05764839e2ffa174705638371c3e8e16c705e382edc12ee173712c88b99c19e6397b0579834cc76f921679e9d837227ccf086704344b99e608217fc9b33c5ff42d4e34a70fa38298c18c63e789e33c25dc62752c678bdc836e43ee92467860085ff474820b0505c08a9827f4f244706564be9e676220fa9bd3ca08447f127a78fb78ce9a774f276906fa4ae9e119a0aac99d3cdfec3d4629471e538e69c1baa1f2e9cd3c869c534f0dd504ea828ba434f17a311538a21c4b820dd50b47833dc165e256a9153c37543d5d3ca7847f89c9a594f0e7505864d29e2d4e0ba70fa382f1c14ee0c771dc84fc9e1bea1f591cc54dc9e6d920db09393cac9c46b13b278b638249a564f0df505fe85bcc14f60e7b04bd835ec16f60ccb0b658272c1b9617cb06b587bac130e0b2b059d8311c12561eab05838376c75f623fb06c9897ec510e0b13048985e8c1706172d055685f3416da096d07058a03417ea0ab50f9a832d4658e080105288958c1b62170104f04cb1e10021fc90480832a410320b89065787d3c1a1e08ef0bdf85cfc2efe0e5f06cf82c7c2dbe17df06d2824441b3209790fec8c842528f080106fa82ff4101a3847070082404160208ff1c4385d342f460d83059f8ec1a488f27b104834e11e780e16cb059582a6c16760d8706238ebec47f608ff0fe482ff42de6388705c18360c2f060aad0b9687a2c2f9a235906bd8372c160e0d9304898382c106a0e290bc287ac414a1388791ac8a21e17fa0a7b06bd8332c1b96177b05838ffea760f35070b9682cec2d960e7b12e08daaa6a0f16f30be689e144ad60ccb073d835ec130e16cb06e58311c160e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb0b658272c1b9608cb0fd5835ac3fd61f5b051d87cec15760dbb0bbd8321c130e0aeb07358246c1af608050ffc897043f32175933f08243cee2265e13208982441c061eaf2448835d41cea3009073c522463f920ca904b48e022c1231fc91d5487fa4dc215f118bf8836042db23908bb88c7f24802208ff3f088253c2d9e09cf0be7834a479f65d21066c85b642f1e0a4f0b6a87ad412120d990fd282f4c182a099706cb87d1c198e0a77052b8ae42fc2364110bbe9b84610021fc906fa82ff42de60e0b1d5485cf41aea0e7505f4827a43f9a1f1d2a0887ff41cf209a1047690582a823385f05fe5904610021fc90f7e87fa419522c6706c082b0411821f68a008c7f2413fa0dfd0ff4823fc2e9e3aa8abf0cec9c134d67e186fa85bcc2fe6178b062585dd416ea097504fe90784cbc25de185fe9c7843e060c23043c92782cbc308010fe482dc42ee208c90b47527861bba68e0b8f0c200417fa1ffd37705078610020b4933709bb861cf2170104d085a84c2c166e185fe8308c10f254e0ad70c30047682097105138249c3e8e16c70bd38269cd9c30bc917e883124148154e1840087f24d1c217710fb885b72d1c3178930b05238610021fc905fe85bcce8c21fd505df999841c0e0d07058397484199609cb06e58280c11961f5b055d836ec190e091b06bd820143ff225c10f6c836041b7217b904d085a8482c2178b0625985863e3a16dca0b0c7f243eea1fe9268087c7413ba09330b6e5998617fa16f30bc982e4c10962b7f3440897042d961f7b06c38382c2ec61f6f0f815d18610020df505fe85bccc9821ff30405827cce8426da11b2085b8c1c0e0907068382c1c199616cb04e58372c1676091b04ed82014161a1f9904c28c224129a0b4d04565b686177e1fc906fa82ff42de649212e9082e4c3f164ca104028286c12360ccb04e5835ac2ef61edb04bd87c0c161a1efd0f7b835bc2ede16ef06d7834d42ed20b3d065485ba41b32207ea650c20043f920df505fe87e644e921f030f7e85dec3ef608fb057d87cf4199616cb04e585f2c14360d5b056d827ac2ed60bcb0ffc82c34195221e706c0832842d420818ae90c200417fa0e0706838332c1396177b048d87c0c3f320804a490c7f241bea0bfd0fb185e4c1c0e0907068382c1c199616cb04e58372c14760b5b059d8246c13b6082d040282c34148616d90456835a42d6974218fe4837d417fa0bbf3f608280c4e9263c107038241c1a0e0b07066585b2c13960dcb184482d6c123609db040282c342db216b50bb485ef43df963c18fe4837d417fa16f30bc982e4c18861f8b040287bf41c36091b0b658272c10f651c18f6d82c3483831769065e5fb0610020df505fe85bccf08277010fcc820141c36091b0b658272c10f617fb0f6d8341c161a179305c987b8c3f1608b5133659306100216f337c09c5041be60bf332a08272c123608fb040287fe42f320bbf3ba0c7f241bea0bfd0b7987c0c4e9217630bc98381c160e0ccb06e5835ac13b60b0d0b4582ad47d621efcb2a0c37d42de61edb068382c3415161792b8a0c2ff42de668412720825bc15de0a0320205390617fa274912e09e104a4820ccb050d8381c100a0c430bc95490617fa16f30bbd8261c1c1625fb121b87b6c188609cb048d82012f0830bfd14b092402d0830bfd0b79838fc10fe0c032020c382c92025f8186658261adf03778105df97602ef03080105fe85bcc3f32096f0577820141436091b06658272c130e0d0736405760617fa16f313a489704b5021f030fb185e4c486e0e0704838341c199616cb04e5828ec130e0b3b048d820b41c1608050b9e8290c2e595a818b7985dec11f60ccb04e582b6c1c0e0b8712fd9b20655d21792a640c2014170a091b0f828272c3d8a0d0705c95a206100e0e1b04838c5faa10317a7043387d1c2d8e08370beb8a9ea9e030c850fa25dc061cf60d7b109f8d4fa8e030a4d06468a45c2f4e1fa7043387d1c198e16c705db87e5c2d2e5500a680c7f2456fe6900aa80c32cc132a1f7305e983992b2030d2305415a4063fd209fca480c37d414360adb05fd8381c100a0b0d0bc9836143dc5760187048302455916601972b827f28c031f890b5883462b4030c01041485ff4502e34ff0be482f241c120c09052087e2473fd740186008e0c4105164018bfe85a9c174e1f4705e3824dc14ee0c7712c8833cc5e6208b305414dffe10520a27049387d1c2d8e17a704d38f92410d135ff872685ed41a1539ff843485e9c10ce0a670fa385b1c178e0bb7059b835dc65ff2591117fc2bcc13a616d313bf4d3fe2ffa16a705d38d29c3e8e0bc704e985b4c126e277f9a0b82a0a76ff0ca106c04adfe14f6097b06bd8332c13960dcb0ffd8246c160e317f8ffc82e4c138a1712973fc25f41a31367f8bfe830242f9216a705d38d99c3e8e0bc704e985b4c126e0a8317338d05a40ff17e10600820a418220a410ba382b1c3e8e16c707338219c10d20c09125f4e6fe5cce280294dfc200414f60d7b06658372c3dd61eab040c826c4164223c8915fc339415ca0ac105ec4d2fe10d224bf846882ba2717f08010ffc82d0417f120bf848482f4c14920cb310b349cfe12120bd310738d99c64f617c89e9fc5b6c13b6353f8b658372c2ff60b070f7185e4a427f0df504bd835ec16f609cb06e585f2c12360b0706ed820142f260d8505864e0fe2d420d80941fc39241481303f975882002407f0df5118f85c643e320c99050682cfc10020bfd106f826043f320c590b7b8263c15de0bef06808280c79e20d6b0665834ac19360bdb069d8381c2f0a0d9305288244c50f22ba6906fc200462be0e0f05a7821fc14fe0b010f808d00419960d3b070388fec1b260913143c4c57e11fe0b3f132f4f97e182217e1140b829024cbf3b9f067e82dfc40be1793048385b2c16763afb114f4e17e3e060823061185b7240bf229f040087f242e221f1114cf4ee7e733e1fc905fe85bcc107a0c3d051e8cebc15f9399f848788a7a533f0bfd1d7d834ec2e762c0706658372c1b06) (ReplayFast.packedGroup 6 0x7d698b6f824242f916d698b798382cccd21fc90bde8a5b43dfa0dd50bb485f2413ca09090b6f585a62d4e09a70fa385b1c2f4e09270438827444db9666986fa827742f7a1f5314b685cd4161a08e504ba8299284d31fc90b7985d8c1c861f0b044587bf43ed23eb0a234c7d3c177e08010fe4837d417fa16f313a49d4c4a652179305c98204cc1520cc30ffe947242f860c1305098370c1c260bc3066587fe411960c2b0f95835ac1b360a5b0fad8386c123616cb04e58316c2ff61edb0f7182fcc2e160a8b06458f3c4161a1efd063a87fa43eea085d072e832a4142a1f15047783194895209e5056c8360412420da104e8950c2895308010fe4829a41be20bb106c0824c41b4160a986fa82ff48d927c0906218201414360e1b066585b2c1ad6087b29e485c643e3234c0a994c37d41c0e0d0705838332c13960dcb0465828ec123609db0fe6820143ff261290b8c87c648c1161298400897ec985246c92e90823bc2db21ed90fd2836642dbe0d810b6a836e42f720ca10bef8b23c1afe3ef5058e96b82985308010661821e43f720bb906c082b64fa6208ef0bef85b7c1b320ad1066a824242f9216a70f5387d1c198e0937058b9b622b7930d610fa7823bc939173c9a468835aaa7931fc906fa82ff42de6179305c98310cc9a208050fc58212c12361efd04e59470293930bbf13a492b22a3930bfd050d8381c3ff217c305c95bb2617fa3cf11d7a835ac2f865130a364c37d42de609f305f99fd2295930c0106fa85bcc3f4a0ad10bf0830441482174704638371c3e8e0cc705e38345c132e17372b44827cc17e64c493fa4da5242f260e0704838341c199616cb04e58232c1ad61feb0fad828ec3e760abb06dd85dec190e098705758246c79e208050ffc9dd0417ea7e10b4a4c37d417fa16f30bb182a2c19161f030bbd87dec11f60afb066585b2c139617cb06758286c15b608db0bb582f2c100a1ff91e789b126c8220b0ca624c7f241bea0bfd0b798330cdb12179305c982a2c191608130be18284c1c261ff9050d8246c199609cb06b587d6c3db63cf1058687bf418ea1fe90fba828541cbe3ef535e85b626100217fd07038341c199609cb04658246c100a1ff90bac821e41b020ad90b6f87dfc3d6a0a8306f183312ad1308013c8491c241c0e0d0705838332c13960dcb0465828ec123609db0fe6820143ff225fb0bac9fc24f812087906c082b642dbe09090f5a85b545b617f09840082ff43ffa1ed906c083284591e48e0a384c2ff42de6179305c99f4243ffa64d104058212ce8417d098b798f4fcf8121ee312fd8304c17f65f8107055e4261bea0bfd0b8c87c64cc127c09230485e4c17261ee30be185fec3ff216cb070d59826f4124609a9048381af4130bfd0bc98310c100a0a1b2904c332c1ad634c0a104c2ed410d17c0985fe87c0cba42177b0bc98332cca6164098b5e8b8b288130829045887bd410d20bb507265c02616fe0bbf3df8580262d1a0cc4a004db2c413f97ff1873d8d4fc1af56ff186fe8f7d41cf617930b6585fec3dc57bf18b7990dc413e60bf326789a7c4c7e31fc906fa85bcc1916168b0bc982c1c555a0dcb04ed835ecd2020b0cb4f8c200417fa0dfd1efa829ec12f627490bc982e4c199609cb0bb18232c15760dbb0bbd8246c3e061f1d0be18370c178638bf06c082c8419b94cf18400837d417fa17191d7a8f3c4555a0d6b05b585dac2f260ccb0b658272c2ec60a1b05dd87b2c3d7608fb0f8187c742f860dc305e183374717e3f450ffc50dc61bea16f3059f9f9c43e323af51e78835ac11d60ccb0be587eec14f61f87065e8382c3f160afcbf38c7f241bea0bfd0b79981c419960a1b056d87eec14f60bfb0703837f413fa179305c9832f43dc61f8b0bb487ff418860e0b058682fe41b0e09c50b658201ce1a1507195818389ac0e31fc906fa85bcc3fb60abb06dd85dec130e1f1d0705916c4b56209fd073d835ec16f616cb06e585f2c10f60b0706ed832f4172617691064516c617fa16f306fe8f7d412f6179305c9896a413961f8b05c58304c12361f0306218c0fc3d9a175cbd58c5b2c10f55ab18fe4837d42de60e0b14e487e2c1896176919c882e4ad96316f30bde87ef475522aad066585e4c17f63302b458c31b414da1eed0516542c618220870b058c30042ffa0a27071387d1c198e1747050b824dc162e0a41064282a0c2da2173906f18afc2c6630a7b331889d22fa630e5f04d28367ada630cbd066587eeaea630aab18b08fe22ca630bfb0f71514c6163a0ad10738564c6199609cb1d54825ec1bf951318665984c614361ff8a098c5ff43de60a9305298394c110656318731823cacc630ccb04658db22f4630c0105e482f041b914a31841487bcc126a0a5f04cf9f0c657e209a526185b0c6a8626dd0a618d3344e8631f47068b550c619fe1f7f060085ff41b3e097f072f8269499a21f47041b9af44198e08c705eb834dc1482089d054183824159a5dd0b5e8c279c3e2e54d0b9e8c5ff417ae0d37044e82a0cbba309d305ce5b7461052092f07178269499a21f47068b83314131a46d10f9285be413ce0de705f38331c2d8e09c70fd38239c154e5cd0a368c20a43e2e0897064b8331c2d8e09c70fd38329c19ce5cd18434835241a314cd18f7385c5ca9a316f90f925934617fa0c430bb182014a48248d186658286ae1a30bbd0b895434610020bfd0b798322c8ea21f9905f7820141c165f81050d51d462de663510ffc8286c19960987047f8382ac6a308010fe4837d417fa16f30be182714d8a20805050d8386c199616cb06b587fac16360a3b0f9d87fec130e0a9b0bfd85c4c1c16080331288cb041cea1fe905f4839e413425450b128c7f243e7a0b69264087b8ad8a30bfd0621823fcb72154518476824b43f99445184008360411960ccb06358e022e0a3080106b582dac2ed60ccb0b658272c18d608db0f658b19c1b020ac11c0456e4617fa3ef10b7952e46139608fab9c8c5b2477de09fcb1c8c2b041b0143918400837d417fa0e0704838341c160e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71c5864d82a6c199616cb073d9bb12bd8b0ae30f455bb1613fa1fbd04fe837f42f7a3aa8a362ca9e4163d7ac58fa38271c2e8e0c171b245cb1615c63ba6a962cbfc45a0162c5865a87a2a858b1fc906fa82ff42de61fbd0bde832a41c163aa9055a82b8c501a0d93056187c0aa18b1fc90f74827a4537e0db0afa2c20046d9221c10bfc95d1611820bb0b3a2c20041bea37271b6493be4c6614b458f7985f9c102e1f470b63829dc1cae25911aff535162de61fdb055d836ec2ef609870f8e896a41c1617bd3efc54516e40a3df4b0a2c2ff42de6179305c98322c2ec6170b06fe87c0c12f60dc304e59de12d48b7f8536228381c160e3df506658372c3e7a7f78b622c5bcc2f260b930fb19f9e418260e0b04c382e1c199609cb0f8385a1c11f62120bfc2c5bcc13e60ce31ffa85e4aef0b1e870bd955e1610021fc906fa85bcc699a0c55072a83554b10a7205058f85e4c172608653a028322c3f161fbd1f068382c7552287904b482da4170e0ccb04e587f2c18d60bdb0f65833243d120d81072099214d96239f10fa682a141382175906878397c2fbe08f504bc8bc0475420a04b242c2ff410860c4304e0562163f920bfd0b79837f47bea0a7b073d8b5242f260b93066585b2c16c674050409835ac15760dbb0bbd8261c15d60c4705de87e2c3f7a1f1d0705832a4501a1f03070982f0c1b863ef5066e87d243ed216912082c367c1cbe17df0b6f82c7cfa6208f504bc87ad43fb21f2506629d0c42e2d7205870382c1c19960dcb06bd827f42f7a1fbd1d545d01613fa0a7b073d8332c2d961fdb055d836ec2ef609870623896a4cff17ff9840087f243d220a6906c082284199167f985fe85bcc3e3a7df907058322c501a1f0331fcc2f0c1b86175cbefcc5bcc17160c130bae823743d121eccb2fcc7bcc2f2e0a77199882652d3f3173304598342c15063b1104bb507e62ffa34a72f7cc7b4c1ba6277ea77cc5fe410aa0ca1073c59be6130e5ab0a37cc37d42de60987168282dd41c1572f98b649ce4418d60e6b0fde85ef4b2616cf985418374c2ee574f992c8833cc15e609d338bc5e3e63f9216f305b482cb4c2f170f98b79827ccc7e160f98fa08360281f308c31bf95fde61af63528afbcc38e43ef20a82a7bcc20b484f17779840087f2443126d7919b88261c170e1f8706658272c2f960aab0f65823ac69116d79840087f241c0e1707066585f2c11960d6b18c45a5e6173a0bad06ce5c5e62ffa38d71f41585e619160cbca0bcc272cda717e7985fe85bcc3e065b910bbd87e2c40a9667984bc85a528cf30af306798328c76f96a798f7c9cee294f31f6306718e5c2a4f31f3d1f06589e67f4e1792a13cc7f241bea0bfd0b7993ee43ec60ce30f818382c18260b93048385b2c16761f2d0f9e96ac41952177506198292a9f7317931223822b2af7308010fe488c0c6e4e0bb11ff385e44776173b9871687f74b1721ea30fbf8366493716db98bd38219c14ce1f470b6382f1c176e0b3706bb91ae293735ab90600820a43f0208f106788375469fe0dc8a75cc2ff4177e34c119e487c0a8d7317fd06ea8cbfab57308ef355cdcae495730dd52d005cae618020dd51f2f58ae63de61747056387d1c2d8e0d17070b825dc190a0d0b05f187d12b173700905bf924e291730a23069187c92a17309f50685582e6176a0c092b9c5fce62de60e0b0f718261c19960bfaab9cc5af415d167398f79829dc3eee3c72ad9cd9504da716b398fe4837d4160e296d06e58276c1af6759905865b4e63f920df50f6d831ec12f60b0d20e087bf2b2730abd0fa389bea92735bc9223482efcc7d2179305c982d8c10265638a71cc5bcca7320e0aab1cc20041802082906fa82ff42ffa0b3f0fbf823bc3e9e6ad9058c8283479e20d6b0bb5823ac3f4a0ad106658272c2f960e2b050d8216c3d9608fb0fc3896a41afe322105138389c3e8e0cc70ba38209c142e1717049b85b9c162e66d90f5c827e42e4217c306c087c0c1c820d41074187e0c14822a0904f282a0c3e6209cd064285b7c3e4a09610b6a828646ffd66d985fc8e2fc2eb260092e0c5ab6617fa16f3224c949642ec60a8b06459d9643f4a0d990568985a4c6b20ccb0bbd8261c3e0625a90be18384c1afe3ef505fc82c746442091b05138272c3e8e097b0ba382b5c3dfa0dbd040e8375449916359840087f241bea0bfd06758286c15b60a7b05fc8c0fc161a1efd0be1836043fd21f0306a08250411f61f6904e585dac1951765985fe8232c17960ccb0be58286c15f60bf90be187c0aa4b30d99040082ff42de6559906658286c10b60adb053d82fec607e1ee30fc194e641c160b8704e587b2c1b020d410fd282b44c2d20dd506fa85f24121216df04f285cd47c1a256ca9ccc7f241bea16f3042587e2c161a256d3accc5da43df9559985fe85bcc3de6177b04c3896a41c160d7f06c58304c3f4a0ad130b482c7464421f0305138389c1d061f470663829dc2dce0b17066b8342c2f6a0abd0662829b4159a0ab9048485b542f914499840082ff42de60b4106219bc643dc60bfb066585dec130e3970b78cc200417fa16f305458322caa321efd053d8332c11960abb06dd85dec1b021f1d0f8187c8416420dc30b6e554661b320801060082ff41baa68190f818284c1c260d7f3e9896864199608cb06c0824841a420ad130b4983a440615a19871597062d4330c01041485d1c2f4e176705209180410d15c19860087ac415a26169058e87b842f923b4104908ff42d0331fc90bbd823ec15f60ccb04e585f2c1a560ceb0bb59950417961fe91b64832a412a21fa50568985a45c921f68b1f4c200418020e0704838341c160e0ccb0b658272c1b9608cb06b58366c2ef6098705758316c2df60887048d8276c1af60b3f0fbf823bc3e9e3cf10fd28366415a261693fb485d6416820d81049083484c1d20a41070482b341c4217c70fe387d1c198e17a7071389b72c1d317471cbe82b1afed3080105fe82fe4607e0d8106a085d0412826d69213487c0c3f720a650bef8d3ec19aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc914e487fa4ca815f7586fa85bcc15c608b510648382aceeb080105fe9f5d43f32085904b782bbc2ff26375bb9a955d286eb1ed1305c5f5d6bf6a6d74aebac278c13156d7585bf837d4167e7e74aabac5bcc1436091b06658272c12f60d0706fe827f48b4a1792a0bada4942f917e758b79919d41aaa274906fe827f4e1f27fd4a33ac37d417fa514505c985e4ca0ea0a7b04bd89d24199609cb042a82aec1b76177b04c38246c816a6ab50f8e87c0c3f7a63f8a83ac5bcc1bfa09fd06458f832bf6b1fc906fa830a41c5209290634920d42f2a0d55052a821543e9e34cd3b9a832bc2efe0cff2ada5b6d6149a29171b7a87dcaab6b173f042e85efc1a1e16df05e9824241052514505c985e4c2fbe0d99355a837f413fa0b3d06de82ef4a10277d506bf5aad610020bfd053d839ec52120ccb0b6587eac15760dbb0bbd8261c2fd61f1d205a87c0c43820dc305e1828042f120cdca05ac2ff42de61ffd0bb198cd41c157735850d8246c199609cb04c3825ec1a0e4b35acf282e4ae66b0a492380882fac66b16f328a29e8548c695d358600820a42ffa0e5905ac827dc16de0e6f063782f4c1212081504cb8365c3e8e0cc70bd387a9cbba94e35a8a282e4aec6b16df0bef83664417d4635840082ff4a28a17bd05c985e4c13fa0d130621829ec12f60ccb04e587fac1576091b0f8e85fe4cc0216a1073c520d62de6274906fe827f4117a7fd5b37c93054dfab0ccb0fc588882efab08690424833d419620dc91f9096f92d7ab16bd0fce52f561bea0c7505fa90e44172650d10bc957756522e0869042483722ebab080107358246c3d9216c9040287fe41582383eb8eadbb54b40151d586b58332c14360805382887fe2ddab6db9148b53b562d4e29e10bfe85a9c1b4e0ba71a5387d1c138e0bc7053b8305c18ee259105828341481f20cf2ba6ac300464a217fcb26ac5fa413f944d58b9083602f1ab0829191082c74144e09271da087d1c2d8e17a7056b8269c10d20bc912648306410394755843482f242f921f891fe852d56d9c20c00b9aac2bd41a1553558bfe93a54daaa3ab12fbc83412daab17e7040b87d1c2d8e17a704938a832f2ab08290f7985d1c158e0dc70fa385b1c178e0c5705db8219c12ee173704348bfc44b222e67067a85dcc94ab0e4d0b99949561b6a0d0ab12ac7f24d0aa0ca906b585dac199609cb0555831ac3d960bb121729c592d0ab1fc937ca827f4e7220d7b0f748372c3d567164b7cac7f241bd217e93a7255e563f7a0a89330051e5610ce16c7056382cdc8e4a39beb9cac5ff441ce4725274a8b99c932a2d0105138249c3e8e16c7053b8205c3f6e2591374a526562ffa0a4d17f885e9c3e8e17e705db9ba568cf20d04a74ac24dc166e56958fa385b1c144e0867150656a562ffa1ef3054985e9c3f4e0867053387d1c198e16c705e3822dc176e1f970b4b835dc4b221f7305e98350c2da60e6507318342c1a460af50f4a53c561bea0d5505fc55c561ae220c1298a51c5618021fa506b8825c42ea20b31052054c563ea20a40b18ac2754135d4315860085ff475620d05061c820e478a155158bde8382aca2b1f51141f514565fe24530bc8ac32c41039591586fa85d4c11a60ab5056c94594161941158f6c83602fc2b0bd30bf257856128e6dc4b70ac7d442e120e20bb0adace418ea4391359c51856105a1f2cbd0ac2e2c17255a15860085ff410ca3ab1290ac34143ef217791cbc5f056176e7ac5043b5b056174a0924a60ac5bcc1c16098705c38332c13960e07047d8bec4a3921793326896e42802b0df50f7885cd415ca4fe5846482454161957e58f7982edcb2727ea4bdf2c278c74795be5841485e9c2ece0d19043454f962fce0c170fa38271c14ee087712c885dcaebcb17470fa38309acbcb0bfd06c982b0c2f2559e58b79837f413fa08bd1ba4547962ed220c91d545079610020bb138b287a4411420d80bb72d76943f920dfd175482da41cd60bb104e585aaae5cb0df5062a839543ebd42e5840085b243d9208a1307c5339613060d92ba72dc5942d9223490b55513963f7a2d72bc72da2948d4a1fa30bd1823fc121e0b3f05df87dfc11de0b7f0b9f87dbc2e9e2fb10bbd87dec11f60afb066585b2c139617cb063582fac14360adb053d87c1c108e09eb046d82e1c17964165395c832bae2cb0d1d06d8545961bf239c90472505961bea0d552d32579961bea0c89073a82324161a0b6504f888cc416295a658fe490994be4a73a50f7488022c4cb0b65058a509963f920c2923d2951942efa6ba517545519610020df50b7995e94161a0c4b07058e0242de21ef111b7836043d162c67057185f641bf157a58fe4839a4701147a596b99ae941bba16fcb5d2c7f2411fa26a8b9d2c7f24be4a1fbd1c86827a440115da5853d835ec19960dcb046587aacf34945a586458a722f34b1fc906d882ec4fff20b6913f7546962fce52250579506963ef20a04bf52c2edc2f6e1f4706638375c186e089d04ce51a963efe08ef0b9f95294163d4aa58f649f2942d9152a58b7e82c342d160cbcbe52c200460120a8906c085bc4698154a5a3929929613aa20e6a252c7f2414d20d690f725a2961bea17190f8c82264be4a46c4a052c26bc1222082eaf92c5e8c1b4608ff048787dbc2e9e4eb8a392cadbc18017b258ff285f9415e217590f6482014c64b096b06e58346afa4b0ab12298574963e8e17473492534962d922ea906f4832a2ca4b0b9d0b5e87c22f24b0ddd04c49cbe2d24b2b1f060052496844a259137e29e0942ffa16a705db9c09415e6086705338374c3da616c705e382cdc4efd4a2586e382902e44b1f471239548963e8e0a7712c85089614ee097706bb87d1c2d8e0bc70b5382b1c14ce7024bc12c7d1c2f4e093735e29c0961802082905e485f241412080915645bf162ffa174706e387d1c178e0bb70b9b97be415e56bc585d382f1c83f173c58bbd823ec199609cb053d85dac67e96dc585fe82b0c66b175c585fe8260c2f061784a2e2c200417fa1f99062c834045cc1) (ReplayFast.packedGroup 6 0x507516548baa418d2176906bf831541caa08652bc285f7c2dbe0d7317339e5548e4a4e94bbeec37d417fa16f304f98322c151617630571837f41b3e0a7b05bd8332c2f961f5b055d836ec2ef6098706ed87c743e0625a93fce82f0c1b860d7f072f95e5419ba0ab1056882624820a1f75072a82c32f5bb4d250fe456b763df26addb3ba87b74167e1f6f05bf985b42efe0df504779de742f2a0d55052a82154195e173f0bef8343c3e9e17bf0b6f83664deb97f5d8bfe8320c82616f5d867f821743efe4b5cabaec5ff415261ea706d38f4ecf2ba6400a5aec5ff41526090905e99aae4e95a09b520ae9a4942f921ea706d38f4ecf2bb0cc704e3822cc186e0ab739e882d0c1cc5415d8ba382b1c3e8e16c705db980b478cd565d848482f4ce95a7a5d8668826d42d7a2e2d1ed89a49440420e66a12ec20a4176e17b70fa38331c2f4e0967043483344df39785d85138249c3e8e16c7053b87edc6275605dbe929cb342e497f9d85fe8f7242de56f9d85848f6c29f3b0cc707135de7610021fc913a4987b49ada0ca93d4e90274ad3a541d0f7e87fa418fa654104e587b2c123608fb040287fe4ee82087905dc87ee41b020ad90b6f832bc1a1e1f4f0b9f85f7c2daa7eccab4ed305414fa4d1d0f7e5ea761bea0bfd0b79883ec853a5d8104f99cfb2853b080105fe87ff4a3920ccb0465828ec105a411d06fa85df4a83a4c150bba9a87418260b92a04ec20043f920bfd268e87bf414fa0de90ff493054d5da50ed32a0820143ff208c904e582b043d9617ab047d97c429a3b0df505fe85df4a83a4c1514b685dd41726179335769f42418860804a08ec7bf4539260f506718272cc4f2091b040287fe41182087906c05a87617fa0e07068397484199609cb06098251c12360a4b041187fe2a83b0df50b79827cc1916168b25ea8ce442f25701d86008b8041051601d8bd393fb43e8e17510513835c29fdb0c010bd38219c3e8e16c7051382b1c12e21f3105205cfb62eea0a7d249087c0c994221710bbd5b7b6100a4ded8ffc85b6415b22330b2f6c20a4144e0e270fa38331c2f4e0b1719b0821a2c3db16f33a968c224100a0ccb066c8381ca3920b930bc98d90415c642ecb576c286c12360ccb04e5983d4b67142edadc88212cf0815ced860082a4c16fa08710b9882ac41482171d056683882d1db1f5f066c82364466150ed86fa831ac14d60e6b04b58332c2d9609cb06e58232c2ef617eb05ad87b6c1a0e6541068d82c341726080510f38cdac43814d6d86b5823ac199617cb070387e1c17267ff50bc9525b615620e70b8b6c7e9411a20b44b0b6c7f241bea0c29063494b342f2a0d55052a82154a4d9466d8bfe87bcc126e0a77054185f4c1a15526d841487bccc0da0e3d049e85c3c3d9e1eef063f85abc3dbe0bd30484836641b3a083732d6830dac0db7fad05c79c0b2ff5b1f4f23d695eb4935a67ad066f55eb61a5e67ad85e996eb28f5b0d3f24d6822bab75b08290f799a6b4186a0e35050785cbc19be090906cc87f94132e0d9732d6c7d1c198e17470f53905d2d35b0caf24d6c20a42ffa1ef329568294c1ca6095305478220c19060a3f231687d1c2f4e17970434833d410920994a956dbf342f7e0d0f0bef87dfc99596cad851d820b2995b16df3a56c5ff415266a2d0484832cc1166712d239687d1c2d4e0997045b82edcc05a0dc906c682a5415e6662d040a51cb6105217fd0bd3824dc10d20a830424837243d4e6401066382d0c186e73d0ba96c286c12360ccb04e585dec130e0d0719b8524b617c64dccb896c5ff41526098d148b85e9cdb721f4704cb822dc182a662d8ba18398a8c5b0a93045b82edcac616a2db6da8f4ecb85a1f4705db87dcc189a4fccae16c3004105217470bd385e5c96aa0869067a82124172a7a3128165c0b6ba6a0c2ea816c7e841481602d8b538265c1b920a950ff25bf3617a616dea7e6c20a411e61f732d4a82a341b1a259104348b1b412ee08490b6383724132a16970484839929b9b1ef312c88e8f41a1565cd868b82c5c3e8e0cc70bd38389c8a2971cd84a887da2a39b0c0105209d7941a217ecd84bf8367c1afe7d31072f85efc163a0ab106cc914c4b5c25d2505135cb365e420a26a966c7f241bea16f313a49d4c4ad1a0b4937a687bf42ed208bd0f9e95c34982a0b9304258304c161a78410b6d9eac4a7916f4d8bbe85ef410020c010414837d417fa16f3260a82ad48d920cc328e48332c11960c2b0f95835ac1b360a5b0fad8261c61120c5d05de829741cba458d05c985e4c102617c3070982d8c19c6170b0ffc8386c123616cb04e582bac18b61edb32a0831d43eea0a150f8a83194895209e50fb485d6415b2169106c0824841b4209d133c69ce3410820da905d487f3c119e6a790fc759e36180208290bc082a442fee7c3105fb5ce361802758d062082dbc3dde1fef0677962e4175d758da51885dfc2f7e53f4a2c6c241c1a0e0b070b658272c1b960aeb048d8276c100a1ff906fa85bcc9e1a0e0aab46c37d42de6720d04e587b2c10d60c1b048d87aec2f7608fb040287fe4d61a179307038241c160e0ccb0b658372c1ad61f5b04c382bac13b6570d0f7e9dc3413e64f0d855a9b122ee1b55150b7955c363f92177d0bb4822f43e7a7614b586c200417fa0c430f818208ca39217c305dc821e43f720ccb05c9836041476098718448241c11821ec1056085b2c15d60b3b0bfd9d8342efa5de0bb06c37d42de61efd0fb482ad41c161ee3043e91852e41b0cab0b758336c3db60d0705c382e4c2f2608132fba82d8cffea0ccb06ee87a3c115e0c2f0b9785abc15ee53f4bffac2ff42de60a1b28e48201418864bf504f98212c3f164ca13e8452fd62de66949070554fd610020bfd0b798232c18560d9b052d85dec4b5248f50f7e836f43f160e0b34a4821741bba0c5d052e8397415160ce30b8599504198617c30709831d43eea1ff9050a87c541c360c650b65912a418b61f6904f285a441182175906c0824841b4209d13618523d63f920df528f285bcac1eb))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x987058385e4c94f20b92ba89dfe7417255513853d835ec19960dcb0bbd8261c160e25a8b889c30841571511386b091b14d5ba0cff2f09c7a8cf1c96e1386fa82c64121a3cf106b585dac11d60ccb04e585f2c14360e07047d87e1cd3c61ea305c985e4c4b52337104099fe74dfc60d61277185c7c3e3e081f060f82c7415a26b7d34925bf8e12fe08293cf187c7c103e0c1f058e82b443f4a601d2dde8389c124e0cc70b638259c134e4375043483754f1aa0e1905e45e78e19fe58b906cf5a78ec3c60a9f064f91b14957161e397d885e4c9dc60d610fbf99b8a9dc70bfd04029bb24731166e3867f92ae28dc74b9117d85eb8e3d9608fb2a715ab8e196a5ec4a571c37d4196a0ae314068a21a85c72ff118c892652b9c70b0718d88bf7299c708cb0bbd9538e5f624ba2b271c37d41aaa437d387c8af2452622fb0b871c2ff42de60a7b06bd8332c1b96177b04c391be4160e0e0b04e18344c99ca1f02b5b1c37d42ffa16f306b09e3943dba674306898e7c41c160e830bd18261c3f0e0b1f066585f2c13aa47250635829ec11d6174706e3827f43e8e0bc73d6e85f9c2e6e0e55062a82a0c2dbe17df0fec90692c4c76ba306cf85dfc3efe1f4f0bdf833fc11de173f068787be410ca09d523ca97e8c1ac24725107387b74fa795fa38fe48f00c595244e506bf832a43e7a360cbdd1d130cd7455ba3a5be8b99ad7470b1f25d1caf24d5b973a38b798232c3d960ccb04e58381c170e52c2a6d1c5bcca3461ea31ef88381c1996098707058344c1bba4e34a8d1c3774f14652a31f0685bcc13fa0a7b28a28332c1b2609871f025ea8e89460cbd04fe821ec2d960e7aa951c7f2417fa176905b494514e38a0c4506c98f7c42f0639f0a251db4c4539178a38fe4837d42de608e30b718e7c4ce860d61291182fd42fea0d75053a82dd475520e0b2dc88aab419960b870fc38f7c410b60a7b0f838272c2f9609a306d185e6c11d60a650654825a45952175305728343c2efe6e23067f85cfcec456e23856a827541c3d76238fbf87d3c163e097f06bf85f7c2dbe17bf04779f1f2a4470bfd31e19108c13fa73c5053d8b5243e060ccb2f0a9208a8847682305c985ef4555968238bde9208e10020bfd0b798382cb7220d870bc387b0c138616cb06e5822ac133608bb06a3824ec104a4c0329e1c3484146163c38fe482ff42de60c293f618332c14f60e0704fe8f7c42fd20a7d070596e441b0e09c30b658266c10497ec385fe85bcc2ef6098704a38a7243e060e0b04fe9b7145a916ac3868587c4cce7172c386658bc42a5870e0b06fa832941a260b92ae61d1e545fe16cc386fa82a94e58974c390c883012a9870dfd293c827f28987177f0bfe8318c14c61f7f0fa785efc19fe08ef0b9f8343c1afe097f05418219496f9674386fa9100c2f2a0e0d0bfa835542eaa0e55062a9b10c1bfa09fd3aa187a8cb88575438fbf82c7c11de0d0f0b9f821942f7e1f4f067f85dfc2dbe17df28a28b2a489ca17bd06c9835fc50f2507505e9825fc18d2627ca521c231c158e0cc70b6387c5c1c2e6b3cae21dc81417256c4385fe829ec12f60d7b06658272c1b961e9b051d87cec2ef6094706fd82c1c17260d930f518260c16c6478304818218a8f07080105fe9620c17320859062c87bdc1b1e0d6f0bb785bbc13de17ef04d7829bc10de0bc50bd7823d412f20da5394191c942e8e0ac70fa385b1c2fce0c570433825dc140a2ff112c883934136a0be53caa5ca0e3de6773d345e85f9c102e2ff10fa385b1c2f2e0a77072b8964494aa4cbcac41c2ff43e060cc30f619300c2f7e0cff0fbf823bc2e7e1f4f0bbf8343c163e16df0bef835fc10ca5e030b999b40ca6aa097f193c85ef4db896d038f7991c94f1ca17470563831cc12e61f470b639e55416ee097704da8342c3d7a098aaf01c5ff4c40647250ba382b1c1b8e1f470b6382f1c176e09770b9b89644d9f16203a9aa9dcf412fe4b3d06c58c9e298070bbd0fb69b7147f2a1fcca201daef4177e1f6f34fe8b2a414f6097b06658272c11960d6b073592a929ffb080105fe82e4c1b2609831bb985b8c19c6269904e1822848df25c7ca1fec2dd416197dfd840087f2414f6097b06658272c11960d6b07358d0241b0169fd86fa85efc19fe1f7f047787dbc2e7e1f4f0bbf8343c1afe7a7d21be82c7c10ca7925397c82a24aafa6ec50bef837f413fa0ccb046a85ef418d628793d6e8baa412fe0b6b283a82c7496fa16cb06c9822ac194a0aa504988397c1b3e357d23ca82b448e4a2ff135becc084b7794b7d8b9b93a54178e0dc7239250df6d4fa517d39e2575f61c5a30fd05688274440d9557d853d825ec199609cb0465835ac1cd67ca50f64545f61bea16a5353e89d242ef608fb06658272c18d6176b3d6e519f6163a7394bd3ec37d43d4a72bcb53ec37d43df216a517d89ab72c4fb7c7d3caa91c92f8fb086529aa571f63f921ee90618531f6100209410ba0822b2c8fb08290f5a87f641c9a0a050b7a83094e2da0868b03ec31941629407da29882b44fa4a0cb106429c0744d620bb538b68378c15715bbd85d2925b2d77b0e07068382c1c199609cb06e5835ac1cd60d7b3d6e827f2eb7b0cbd0b7e556f61a0a74d50582516f62e8e56950563566f61ad6176b06658272c18d61ecb15e487b22fd7b0993070398af41a0d4ebd8f788d5baed7b0ab11bc955af6144e3c03235ec7d1c126e2e66ad5ec25041aa16abd853285b92957b1f351f065caf6edca6254a95ec8afc100162bd86658272c11965cbd95e49d752d97b1eb5134b532f63de653e50f698342c15ea0e4d06f287a52d17b0c010bfe85e9c10ce1f470b6385f9c158e0b37290a82c12ee7b17fd0582834146c920e390fbc89842d67b0885049252cf62fce53e50fa3919b2c67b72250bd350cf646921edabe9ec2dfca28a0b930bc98204c16c634cd0b9f87d3c2f7e0cff0fbf8343c2efe0b1f047782754e47a097f0fb18338cfcf24d4506098332c14f60dfd22728a1e2e47b1fc906fa9df749a8a0ccb0635829ec1bfa) (ReplayFast.packedGroup 6 0xd8b143c90aac1c0e0907066585b2c85160aeb0fb450aae2f260b93067187d8c102639f10b928397ac95708010600820a416fa0869380e87e9c18ce0921073083184198e09c73d2585b5c1c6e1f570ba082504185a6d8b067187d8c9c960ccb050d8381c717e0b930fdc8204cb7220c1d06c5835f2f257082905428d9042dc6558b36e58381c120e16e9058f9652c199616cb043496b7414760b3b0bd3820b43e8e4c7d0b5399e2cfad1422b84bf9aae4f0560d9f3ab987e94b6660b1f2ca5924e2f0570c01041485ff4150a752d18549072cdb960b1f2ca596b74f69616a70f5387d1c198e17470bd38355c3f8e08692c25829043f12614b049183732db970c01043289cfc5cce0c6305318e984126e3261123387d1c17020ae70b5c5072ebd967ecb8432919f2bd970c01041485ff43de60a93058f96b74b2967b4b0b5387a9c134e0da70fa38331c2d8e09c70ba385e9c14ee1fc70bbb8249c156e08691b0689644b096088d0f4682904d4321f8930a5825f412460d0b073185b4cf7c97b4b8400837d4179217c90704824242dbe0b350fac99e2c1282454b0bef9292c6b621792a2a5c31241092701caca5c37d414aa085537e6932b42fbd614b849082cc451627a4b0f5c8e2fa9c970d6b051d85dec130e094727bc5e92e10020d8110b087b8294970df505fe9ba2c15c608e30fdc96e443e065f8b04ba905e411f5644b86cf87e9415a26168ac25c20041c820e090fa882b341b020e210bac8c0fabf170bfd0b7987c0cb7226fd50bbd59e2e100230a9226a9ba2ab71716e906589562ca162175106cf58e2e1b326ab8a1c5dba2c3f72418aaec5c7c4c16956d8b8bc993ee45c0a0e06aac5c7f2471e236410b71832a41c0e1f3d06288332cd95a6278a0c5dd4b43eb2303f3b455ba2eea5a1f5905fc5da2e10020df51b2085b8c3eb20b3510988241c128225b0a945c2774d489628b86ee9b42a85171fc90414835ac16361e9b04c3832a42e0a16e90434823446f260bb53b5e827445479608b8414835c48e2a35e4af85c7cd41c156f0b8f798342c2da6492cab85c232c3d960bcb06658272c2f960e0705c382bec2f26509305c95f42e15b6254904ed5b42eaa165b133fc29530aaa17580b16a4837f46152780b0fbf8b2a48be61ef90fa7821941a1e17bf047785dfc2e7e0cff04bf835fc13aa4b7d17339082c1ac247253e9e8a05a84170df522de9b554b42a2ad70bef8397c18aa70f926d15e02e65927778ac05c367c11de1f4f0bdf8343c3f4a73730fb795bcc195e57f32a898b2a2afe745f328a282e4c2f26176329f9829ec19964d44a9f9c37f4f54659e505c387e1c139617cb0f65823ac89866262a2f9c2c7c1bea4ce306aa9eb8c199609cb056d829ec1c0e0b8706fe82e4cc9c64e38ab79dcbccd5e60ccb04659ae8c195d6af3853d8381cc5e572f38f7c85cfc85e562f3be79837f285e774f331b95f3ce2de6179305c98322c86e574f3853d9544c199608cb0fbf85dfc195e6f7304ea825fcc1e70cff2079d5af4b986322106bf5bdce1ac27d3d04ea91c9419fe7ba3140b5edce96fa45bd36aa8b99c8629737385a487dbceae56373a004837f286e77f390b79827cc3f167ff104fe5d5ce3fba4472aab9c20041a420e30a2b9c3934f2e708290f7985c34176a17b504348342c12fa0b4abf39c30042e8e17170520835e43e495673868b82c5c3e8e0cc7049b87f9c55414a738600820a411e20cf1046787e3c159e0c4f06cc87e94fa4a57e104e4511ce3e9e0d0f3439561cee0e61fc8b439c5cfc2efe77b2b839da74cb0660c2905b4822f49ba66bd32619826c2ef6717bf0477936ccd7667bb386b096b748d896bb3867f837543efe0d9f04bf836643f4a0ad130b49f5a29b67793332d9837548b6565b384889444a8b670df530d987be414aa0cff06cf946ceb172097eb0d9c5ff43de60cff3259821949e66096306b185e7c13fe0bff06cc82b44163a322107138249c198e16c7066b8269c3f5a086d0f4e85f22c9670c0104148207c2e3e1f1f058e836643f4a2d01300e8ed041c4e7733049353cce10ca5b32bb99c331c2d8e096704d390dd48ea95b338600820a441ce409306cc92ae46cfe0bc90be48b99c1c120b37052085b1c3f123e66bc99c7f241bea0bfd0b799544cb9c60dfd04fe85e4c17260c8b22518b40c3f1609690bb496794fe720ccb05c38310c3f06085b04e587b9413ca179b3d49530ce6d920bcb39d185f2caca60afb1efe560ce3f9216f33d51827cc19161793048382c1c2e0e2aad0b658372c2f960b2b06bd826acc9aa6d92b5e9c2aac3d5609ab06658372c2f96098706bd85c1c96694dd38f95822ac199616cb053d8381c1b0e4b34b4e9c2ff42de60dfd1efa829ec1cf6097b06bd82decaa26179305c98332c2d9609cb06e585f2c11961f2b06b587fac1b360a5b0fad85dec3ff60987059582eac15d617eb062d82d6c1236095b0f4387aac1bb67f9d2d499ed4cc28a6ff1070587e0c171617b2bda9c20043f920df505fe85bccf0a66ff1070587ff418861f830fc582e2c109667452d29830a4aca60d690f4882c341b0266930faa9da4c18ca0c95065085c841b6156538400826c417620d2106985694e3f920df506549b64ca18a0dd1053c9d14c161a0895355e85ad2e8a70df5040693a4cf5261ee4bc29c20043f920df505fe85bcc13e617630b8582a2c2e2617c306e197d149b260ca936c98374417d21ee906c082c349d261f95053287b9416825744b6c9d924c10014d93840087f241bea0c290fb487a441b020bd93b499fa4c161a09e51c5487dd2fd270df50bfa99a4c9d270c6519fd5da4e10020b2120f259a4e1bea44a53d49c7e5414c95a93840087f2485260d8105f8829a4695142938400828043e82789304d85324e3f921fe904f482b72c92709b12d5e836c2f127080106c0838c41a821f4105d85424e17fa4a790b795024e2d4e46bd276a57c4e5cce2ad6b789dd44c2f254f138f7982d14198a0e4d064282f8c40f95b1385fe85bcc14f60d7b06658372c2ef6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb063585dac17962bc9255254d1e1bba403b0716980ec121e08ff059f82dfc3ede0b1f22fd83584a28e1ed5056a94a1c2dbd51478600820a42ffa2817214387d1c144e172704cb820dc176e7d870579823cc151a0d8d0626829344b220e7704bb835dc198e16c705e387d9c2d2e17d7059b8299c113a75fb0520824843e6217a1073883344d2f208690f8485ba41a327b253efe836f412ca16fd045982cf486760a82bec3c5ff43de60bd30b698274c2dbe528725438342c1cee0977066385b1c3f2e1697059b83994150608b3067982a34132a1e95044487ae42d9263250ffc52a1e2e961733067954a1e17fa61db0bef50a1e10520df50bfe87bcc2f4e1767054b85e5c15ae0dd7051b824dc3e6e0a770fbb8bfc4113a543b12c89b81c17a616d304e985b7c1a160a83069987c4c682e0bc705b39a41c1696170d04fa87bd415ea0869072f85f7c18d2463b255e9336ad20f082906de825f410d20c69066896b6cbc0f5bbd072f5b81e180217fd057985edc198e1f2706cb830dc2eee75fb052087cc410c217a10fd094fec199a0a8333fd9e01c1a661f130b515e01e10521ef305be8342c1afa0abd0554824641b3a1f0906da9ec9412ca08b305ca59fee103a1fed0f8985ab43d5a4dcd0f46839c2a7f7082904ce95f942d7a086904be827d41a3175fb860082f04159a0b9ca2fdc20a43de6697b06de943ecd476084d062687a34174a1fa5072f8367cb5b6493b063482edc2f6e1fb70fa38331c2d8e17a706eb829dc186e17770493821a4113a0cb104be831c41a160abd0b698262c2f5a099ca87dc20a43de60b8d0bc685a343daa0ad5191085f7c144e0e270fa38331c2f4e0dd7053b87c9c12ce0c37044e9336c10d2097d068582af42da6099d06ce82b343e11697b8bfe926ec171a178d0fc687c342d1a1ed5274a8c884144e0e27049387d1c198e16c70bd38355c15ae0dd7053b87c9c186e17770fdb82274ff76787b3cdd8228c16e5787b860085ff415060bcd04e98333486760b8132925feee105217fd0f7994eec150609d33df290cec16e60d0b0b5e8392cf22a0868a9ddc5ff43de679bb05b982c8c1a6617ed068593734157a16ad04ce5e6ee3de616d305399ab0a937717fd0f798a05cd476084d062682234174a1fa5072f8367c92760bb70bdb87edc3e8e0cc70b6385e9c15ae0dd7049b829dc3eee0c37049382274fa76433b054195cec8176099d0b698342c1a665d8aa05dc3004159a0a410f98831c43d5a1fecab9dc30042ffa08a304e685c8c1482673905a582b342da657e4a19dc333458e57d3b8600820a42d7a08690658831c4b7ca1f5104d6829041cc21feca49dc37d42ffa1ef30579833cc17a616d304e985b7c166a463b34fc85f7a8c770df504dc829d46ba16a3b8bfe93a54a8762d012962829342f4e0a670fa382f1c176e22feaa1dc5ff4144e0927059387d1c2d8e0bc7053b87edc65fd603b84ea9fb2a8077090f04bf8247411fe79db05bf8200417fa45db0fcc8216412de637528a282fe46c8209af318a836bc10ca64a52171980747806621aa2edc2cfcc51579db86b095294ceea089f04d78247cc51561db84c485b2418d6096b06658372c1196177b068d8d5ac41d636dcad6dc7f241bea535b05ba835d41952176b28ea8272c3d962bc8a66dc7f241bea0c69066885af4a6b60ae9073a82bc4b37a0ca8a86dc5ff4189a0b8d067982bcc3e663b7ca7adc32cc3d29775b8fe494d6c13d20ca90bb5966f4139617490f659d752a6b76b1b315e9256a86b70a27049387d1c2d8e0a770fdb9d3e2aab70a4d17f885e9c63e61f4704e9891ca92b7509b38adc31ec12f675bcb0adc2004acb60df4bf2dc20041bea685b312d8332cacb71fdb055d836ec3e3a431b0f6693c6c1542177528cd5896e3f920df50fdd829ecd63616fd0bba835d417d20cbd334d85c4cbd35685b8400837d417fa16f3068187ff489360ccb0695836ac18d60beb064d8216c3f760a7b358d85b24159216fd05fa835d41cea0d41065e87c2c19160e510bf897a6cf9360dc305e185b2c17764c92a8cdc7bac15760dbb0643894babd3716f3053d8381c2dfa0c8b04c959a6e100e0c07050385b2c13960dcb0b5d85eec150e0deb12975f26e1596171b05cd8af243e0a0a65042294af289370bfd055d836ec3e3a431b0fe182372a1370df50b7987b6c12f60b0d0b4585bf29e370801358d8332c3dd61fdb0f6682a8443e96b1b86fa85bcc15b61fbb053d94a9286371fbd3a8d5f46e105216911578829429a370c9325a25d46e15121f5caa8dc2b6c1bb60ccb0be582decdd89691b84ba8382a92371f5904725c46eae2a0c00a88dc7f249c36476b220d8ffc2bc370b1d16e85b86e5dce0df4a70dc20a43d52476b0b975986e180208290554832c41cfa5be5328a831c2a43753c304005886e3f4a608aa10dc7f24150a2d491c78832a4fa1608ef06ea9106e1bea17bf067f87dfc181217c90b5387a9c134e1f47066385b1c2e8e17a706eb829dc3f8e0967061b8249c13ae65eb04bf93bac19a216bd1ed885b7c14aa0b1f36e59aae2cbd716f30f798d9041c0e0ccb04c3821743f7a089d0f7e82cf42e7a321706ce53bae3f920df504bf833442d7a0ae9069a87a34161a0d711b06835d417d20d7f072f993acb9da17593c75553ae11de476ab275c5e4c11c66f6abc75c381c120e0ccb0b6582c6c14760a9b0f8287f34d9862c8eb7b5c5e4c17260ae304898284cb721476b86879edae3e9e5b6b8bbf821742f7e173f067f87dfc1b320dd5355c908ac1c5a2fa706bf9e4ac1b3e1fa52d9982c7cb5ba594b04008300410527fab0b538269c3e8e16c70ba385e9c2ece09273045821a4b7160cb10520821c412421f890b489e92c2e824e4b36c58332c19c61f63050d8381cc2960b931cd88e7c42dea0e5ebfd5c300410521ef305e485f2415e20e0922a585f7cc95616e90fc48306414320e1905209a864118e0ac70fa38331c2d8e0a27068b8315c2d6e1f1704338385c12ee087112c885a441c9a0d350bda839141a16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7506cf90fde1bea0b3529b39b86adbef170d0600832bc1b3e77a7072f8fbd480ae6c15053087f74179151f7841487bcc15a20caf217b85c342f6a0bb50685821a41962097d230094bdcc1620c93266854bde3e260d333cb950bde1bea16f30f79839349e260c750bac9dddc190a0e5f0fa2826e417c60bf915388342c14360b0d06c58332c3e6a2bf4bbbbc300410521ef30b7a87bd410d20d0b04de82f8c13160ae905699c44afaef0b8d0fc687c342d1a1ed5056a8375492ee0caebcbbc250412a15977968096e9cb7794977b145828741c3a091d0fbf92b5cd76e0d7eb73bc7f24150a5a770614832241bba1fbd3f2d569de3f920df5065487bc42e6a50773eeb82b642db223310ffc8d74414360e1b04ba8332c2d963aa9059582bace399507786fa85bcc57920ae1046587b2c199609cb0695833ac15b60b8704a89b2dad76f1fc906fa85bcc19fe097f0b6f85f7c2f7e5a573f6b82a1415a248b706b08af2415c22d01046582b2c3d960a27066585b2c13961f470695833ac15b608ab04f582e1c142e0951064282b14aae654b7065487bc42e6a6cb78fb482c34117a691aaa5bc37d42de60e75208b82c3414fa5f0aa45bc7f241bea4c370634832a41cea0c89239b839c413a23ef5334b9e79a8e6f0df505138389c3e8e0cc7050b824dc14ee0b17064282b149c6e0805050d8246c1a36669706658272c1b961f2b052d87b6c12d60e310586823242f726264a71bc37d42ffa1ef30bac82b642db20cc511988378c17c635d105418342c3e6a0cc306c596e42986f1fc90414837d42ffa1ef33e739c75c144e1f470bd38285c126e0a770434832142dd20ca90f7885cd4fbae175906628378c17c60a8306858224c12fa0d33339c5f75e1bea0805070d8246c1a3616cb04e58372c18b61edb04b593f9411c971d78414839c4fa4a0cb119505fb5e110a0d9f050b87d64ef4e73970fa387bc4144e775706b08b40295af5b97067f825fc1afe16df0bef85efcb6ae0d9f0fac9de9ce72e0e5f0f789dd5c1ac22bc916808232c144e0ccb0fa38286cd1ce1eb9278a5dd5e1002080539d38286cff2e0d1aadabc30042ffa0a8505689cb9cf9ce1f450fa182f8cb2ae17c128e682ae43e6216e727ce914c2b2af08290f798b404c03a0a27043487d1c2dd20cb10b8b829dcb8ae0d0b072f9195e19261724bd2bc346c10095a5786b585dac199609cb050d87b2c6ad62bc926f65715e3f920df504dc918ec2e6a1f35065491be42ed60ccb04e58286c3d962bc90ffc5015e8f2e6c14bfcbc332c1b961f910465825ac1b021689046451e5e2e4a08930b7c56e5e10520aa93c8b9b25ae72f080106fa82cd43eb277a738cb9579ce74e0a1b070d99a5c199616cb0f9582cac72c20e30b8cbcaf2415c208cb0f658332c13960d2b064d87c6c1ca23fb0b34bc7f2414360d1b06658372c1ad61eeb04b5832a4822e0c890fbe85b22d92f0df5067f825fc1afe16df0bef85efc19a2771704dc918ecef4e1f3506cf91be49bce0ccb06b0984c2ee2f17fd0f798397c7dea5bbd05138389c3e8e0cc70b8b824dc14ee17770b928224c19260a83068582b4c137a5d74bc8bc3004a22e097f200b8367ae22f0e75370d5445e11a26e16b08bc37a4eeb5411786fa839d419120818b70bc5ff412fe0d7f0bdf85af4d82e0d7107138331c12ce16e7058b82ba44d620d090fa182ae2d82f0c010bfe85f04a39a1f312298997341c4e26b1066387d0c2dce0ab8b00bccb541195401786bf85b7c2fbe0cd13bd38397c7dea5bbd05138389c3e8e0cc70f7385c5c2dce67a70b92822e411260b810b7c5379e11a22b1106b85579e3ff208050fac9a3b2f3cf09b90ffc5679e10020df50b7987fe4100a16c906358332c11961eeb04c38382c2eea0b0d040c8879c76fd5ae7858e8f742d5cf091d37538ebd2e5cf7ce72bd354b9e161a0cb52a7350b9e137270e6be73c20a41a2e65cd0fa3832c46d2d54e7866c8361473e20992bc73d3d6c12921694b473c20a42f4e2d90b873c35ac16d6176b066585b2c13960a1b072d85e6c18ca7b66b3b3c366c14b6607cbdb3c20043ff238bf058a82c84f4955367856d85b6c3db60ccb0b658272c11960b1b06cd82a6c18b6091b30b35659e10521ef30bd3829dca1720868b0b3c20043eb20bf9181f820141b020d4104a09246c170a0a6504dc87c12d4cf080106fa85bcc3eb20b35058682b6c2db61edb066585b2c139608cb054d8316c110e091b04028c0fc1b020d4104a082794188a170b047185d4aef4f71a706fa55e9e15a20b44b3d3c2ac4d82947a785e985b4c10e95ba786b085a44e74d4ba78b78832a2e74f0df50fac82cd4100a0a1b1c388386adb4f1717125082c94d82a0c690409831d4a6b67ebd05718f832e34f0a7504dc8b9c2c34f0bbf06fa93a9c113276a6b753d424c2f254ea7b3539da9e2f7e638b065759a9e1bba17bf0fb79689c11fe0b7f31539eb1c818d62a786fa87be410ca09d52a5290b8ce18e0b3f04bf9831ca28a0a7b073d8332c2d960d6b0fed828ec15760dbb0bbd8261c16560b3b0623820b43e3a7327065282a94884d732786fa82ff42de65927216285b8c1b2665e53efc8ddcc1c160d830b9e98b12b24f0d9f22139c38c5006173d0671832b47df67d1aaf13c37d41caa0c550b6f85f7c17a636493e0a94692b44f08ff291382cfc16fe628aa913c37d4114a0ca5055285a94163e09d52a529c31c85c644278600820a41cbe0d9f1f7a8de9c500676bd137a85f9c10d20b810fa385bd49a367e72b3e3c5efcf38d47c7840085dec15f60ccb0be5831ac14360bcb180487b24c7220804b6e3c37d45f620d5521be82bec62622bc8bce3c37d4d58e638b28e382264195d51c784879871e195e0b490ba783774f58e0bbf06fa9031ca68e46c78b5282c7af58f0df506aa82c7ad58f0c01041482194c94a09d52a5290b8ce18e097106b8832c43e620a4105a88208410d23ab11d5085e9ae18f0a2714f0950eac18f44e51e7a5031e11fe1f6f058f8bec42ef608fb057d8332c1396) (ReplayFast.packedGroup 6 0x553f06cf9730cad7a47952e9f9dc7cc18e575f053d839ec1afe0ccb0b65835ac3fb60a3b055d836ec2ef60987059582cec188e082d0f8e9cc9aba7f097f20798cd0c13a232ccaa9fc2ff42de6771f38e29546cb87e60c70b7195d7c14f60e7b06c999794199616cb1bb9835ac3fb60abb06dd85dec130e0c4706c187c74858a6c9f3efc8382ab87f0df504bf900fc1afe2ca9264f829ec196a0ae306658364c510e0b1b058997c7a807f0df522de9a07cdaaa4e95072f96854ab7a17df397285b7c14ea36e6a5efc37d41c3a091d06bf825fc2e9e086522de9a07cdaaa4e9520799997c1cbe0d052d0a956f41b3e1eb90bef9cb942dbe0a75370d82b6c3db60ccb04e5835ac14b60e6b04c48d5bcde3e1ef107198d3043f7a615aae6fd937c1c3a091d06bf9fb2c12fd64df8ba782194c5161ea3107390b8ce18e5e2735af8367c8f2a0ddd3daf838b4dcbe575f85fe880fc1306719ebdafc25fcbafa60f2b5afc37d42de6415f04bf8c8841afe771f06ee8b2a4993e551b053d839ec13e60cb505868332c2d96571f06238eaa495c5415f871685b8c407e6e5fb0d3835fa9cbf08651a6696ccc195d665f84bf96e8c1afd7a5f84bf82c741afd6a5f86fa82c343d8a1784a92fc37d418d60e6b2a2f8332c139608b514e49c56aa8bf0df50b79831ac1cd60ccb04e58261c3db643fd07055817e1bea16f304c485b2418d60ccb06cd8296c130e0c650705825d414661714a5cfc5ff4150616b920d258e7e10021fc9047d82bec139617cb0bb582f2cd33d659f840087f2411960d6b34cfd2e9c1b01499f84939c46ae33f0bfd107d8be9c177a0a7b06bd8ddcc2d260ccb06e585b0c3d8623e30f9587cec15760dbb0bbd8261c160e1f1d27fe85b72d93f173d3e775327e59520bbd2c4f5527e195e5b6b063490bbaf13f711706fa5627e17fa0a7b14f38332c2d260983051d87f344a715f1f8f829d712de3f0df50fca82252ee3f0ddd28a255c7e3f920df50ff485dd417d244e504f4829ec1996449b28cd50c7e19262f44be8fdb47c11624208b68fc3004105217310458821a4d23e083913889707ad23f567338b683894144a0c05040b92d142d8e174b072b91022ec3f0ab1041495af4ed7a0871043485d442dea5c1f0bf392d143e8e0c933f395707e180237a717338318c14c617373a6182f1c1af24a24b40fd2df4daaa45bd2f895407e1bea08991e7887a3c2ed608eb06ea8272c2f9608fb0fc39fe744b524a72b5f7c7bcc144e0e270fa38331c14ee17772ef7c342c2f6a6f0aa6f7c96449e2575ef841485d3ca9d616a90f54826a418d21e99210d94a2cfdde174f3dd95fbbe1052174f17d3953ac2d521ea904d487a6411de17bf06bf8367c3efe0cff06ea904ba85df1e99210d5f3bed5c60df4ae77d486c3ff16cef9e78835ac2ed608eb06658272c2f960e07047d87e1cd5cd70ef866c8238c17f209930b6285e12bedf1fdd05e99ccd48edd776f9a6682f4cec6a476fabae85f22f6df0bfd0709827143d8a1f03066c85e1467a20bf8beb7c2ff42de60d6b0bb5823ac199609cb0be58381cd0de08fb0fc382ee41c161f0306898238c13255e6f8fe4837d42de60a7504dc90b9cd0de0ccb0f4d8366c14b6098733b383194f6ce091b04e587b6c161a08b5065a832a41c161ee9068982092d0df0df5050d82b6c1c0e52e705fc501be1bea0a55042a85b7c2fbe4daf0bd387d1c144e16a731d7833443ea2454b1a6682f22c75f0c710f98832c4e80234cd0be4536becb5e0cd11a6699022cb5f08290f79821a4196208491a6682f24924a42250b5387a9c134e1f47066385b1cb7ca16e706cb8249c12fa0c71068587d443da628c1048483052f95f45bd274a9b55464420a27049387d1c2d8e17a704d38d334e65d48af841487bccae5e0869040483344136a3db10726826f4e6a9572f8f79832c410920cf5068c8393412fa5254b997c30041bea702525aa82f242f9216df0bef87e54b25e0b1f1733894847561592f8f7c9a33ad25f091d2d898d33471e27d0b288d504be1bea0a850fd29833c163e5fcf052a85b7cb45e6f4f04bf568be8b7a0ad1274a8c884163a0a2707138249c1a4e601d0fa38331c2d8e09c7050b82a5c3e6e0a77058b8365c134e095712c89873ce0495fcfa52782874123a601d04bf8d8348b7a0ad1274a8289c1c4e0927069387d1c198e16c704e38285c152e1f37053b82c5c1b2e09a704ab89644d19e61cf2ba785b7ac39f0c010bfe87bcc3d6a0e4d2789834e416720a41054182734a99e4e4f0404825943fca09c90f69835cc18e60a6106858352c2d4554cf8414821a4b2ce16f505f193c02d19f4b55381285f7ce91e16deb067d1e54ad7a5ae71b069bd3e123a5b131a669413aae9f08290f7c9093c2fbe4a4f050e82474c03a097f1b0682b44144e0e27069387d1c198e09c7050b82a5c14ee0b1704ab839944b224e4f0434833d410920e4d0bda997e29c9f1ef305da8393411ea0af506428342c17c626b0a527cd334d4f251b32d899413a849f0a153ac7838b4123a5b13107d98a2cb5ba7bb321c58d3341b3e0d7f06579413ef6d60c6905da8234418122e2d0be482cf42d4e1ea704d387bf43e8e0cc70b638f8342f4e0a17058b87adc124e0ce3396190a2aeb1f6c8f374782a1419fe097f06bf83874c5167bb33225832bceae61edd1f659edaadd1f1fc906fa8367c1afe43f7070e993ac1cea628b3dd98e3c4b9c60ca9065787b7418d25b6ab647c39b412fe748f858e833fc1bea430f31459695cdcee0d9f3f6b87d64166a77a739cb8fbd41cbe0c690f78965dcfbae0a2715e487d1c119624a1066587ae414360bf8a187db03c1ac26ded050d8386c12360ccb0b658272c16360987054d87b6cd41e0d9f06579a4942fc20c110ba382b1c3e8e16c7051382b9c1a2e0e17203e5a83e1bea16f30fac9de9cdc361f0504ba9b30c1c156c0f99108289c1c4e0927069387d1c198e16c704e385e9c2ece1ee7050b85c5c14ee1f7704b385b9c162e177704d38255c4b2251f704429b7dc1c9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16df04849ddbba1430df5059a9a99dde020b754bc082b8dc3020e0704838341c199616cb04e58232c16360d9b054d8316c1236ff00e390c7ac5a6420e6d0fbf8343c19fe0d9f065798e2c1b3216b30f51904bba6431f7f7690838b41a1e0cff0657835fcc7160e1d0f51a5083da43df0106bf825fd848220fafa90c7be43e9ed5218b9f85acdca430df50fbf85dfc3ede090f05bf82cfc177e08656f0083294154afb40f890c5cfc1bba08ef4890c243c2f7e0d0f0ba7bb30302430df5044c8343419ee08af041782cbc155e0c2f70107d88611fe0b1f060087dfc2f7e1fe1050887d3c11de090f05bf85cfc1a1e0cff059f85dfc2e9e0d9f0fb7829042e8e0ac70fa385b1c144e086717f8b3085d9821edd2a52730861c3a091d1f7a835fc8a62097eca10c37d4195e097f06cf83754b1720a55042a85b7c2fbe0bd304849d2b43d325f6ed810c2c7c13aae2c0c810c2c24d7a9e02186fa82c641132090d05dfaff0610521ef3756087be57b82fec1051a824d4129e3cf106b585dac11d6ec4106658272c2f96099f0703823ec3f0e1fa517d8896a4d9de3af53789822fc3e7e0813052f82ac4c0b9bdc1841487bcc1c7a0d3d0b678f3c41ad6176b0475bb104199609cb0be582e7c1c0e08fb0fc387e945f6225a9367785e4cde260dff0f7f82d8c16be0b1d0568821b4a0e27d24ff60c5d3c79e20d6b0bb5bb104199609cb050d8381c11f62fb136778ebd42f264ee306b08343ca03e0caf0fee9b84bd583173f0bbf832bc2d660dd5067f87d3c1a1ee2c18fbfb7804163dc2c185db87edc3e8e16c70ba385e9c933decc18fa787dfc19fe177f72607d3062f920bc906009d8041051e4c1f7a082efc1bea46c77c60e0304163e8d01065783755e1821ea31a669c753e183677550608d334a93e75ef343968307f88228a92c39603061ac20b1f356ea3404699a5e12f7a0c7be56e8216b304ea82efdbc01b74186fa82294194a0aa5070682755e682fb4186cf8397c8f2a5cc32b5e9d87d62827d1f04147cd061ac22a7906cf8397c8e4a47952e6185d1c118e0ac70f638371c3e8e0cc70b638271c178e17e7068b8315c3f2e09770f4b85cdc4b222e67323e83994e77e72f90bef8222411ea6678d8a0c2a4c16fa097104388c3f42ea2171d14399707b7c83177b047d8332c13960c9b056d87c6c170e6a0edb20c368c5f62177b0fbd833ec15f60ccb0b658372c2f960c6b041d82eec13760bcb6c8087b343e3a2bc9218d98e7c3d91c241853db3104b625fc41f180a6c045f61dc41852698cf45fe1ec418bb591b8c71e1cc4198b08bec318832ff10b4c85e9c3f4e0c670fa38331c138e0a270f8b8245c14e208851258833e4d829c84185719cb14108a08d90728741061bea0bfd05868d74415b616db0f6d8276c17720ccb0b658272c1b96177b054d8246c160edb00cbc0c5bcc1c16098705c38332c13960a1b064d8381c11f670ef69c0b860317030e1305dc973bc1049d38186fa85bcc2fea0d7505ba8382cb722098706c382ee4199616cb050d822ac13360bf90ffc83a14a4368500d2c0c37d42de60b0d053a835d416ea0e0b0fe48af2414ca0ca935d287a2c46de491b046978606f6de0992d0c0c20043f920df50b79bea04161a0d7505ba832a41c161ef1045ebb4043ed2096b04a88372c15c208c13d2b7ea063f920df5754085bcb3503601715e47aa063e6a17350705832a414fa715ad940c37d41cea5a76c940c37d42de60b350fac8fc9c161a72c505c28382cf1f20c4b0b7e732063f920df5231d829d413720cb5045a9f5bcd0de0ca9066583224cecdd8818fe4837d42de60cb5045a8382c19520a7d2d6d742061bea0a7504dc82c349e2a31710f6d7fc061bea0b3530b377c061c3a091d057f7bc062ef608fb067d82bec199609cb06e585f2c14360c9b042d87c6c3f360bcb30b376c06e1de1f02cd80c5dec11f60afb06658272c2f960aab0bb582f2caf71e301b56e95c2c6d91c301a08a87c0b06030a1b068d8332c1b96096b7a807b40610021f693cbb87b231a036dc736857d4065792d90132cf87b232a03098d17f888a841689c5018f9c9b8530a030e1305dc85f1372031ecb2e5e764063ec23008cc80e040410d1e90185d287e941cbed10106cf7c4063f4a5ae6d880d22e42ff9d101bbd3979bb22031fc93c4f93af41951c1018f5a85b7b02031ef306859659c5cfdde01ad5f835855c01ee01aef787bcb5c03174f2cbf925fc143a0e1d048e835fc12fe2a79043282444ccbe1fe1050891c9496fa0ddd0ba38231c158e1ec70fa38331c2d8e09c7051385c9c1cce0ae70bf38315c11ae08370b5b82edc16ee1f170b6b836dc10ce0e1704bb87f5c5fe225910bfe82174113a67c725bf8367c110a77ff0bb9917fc1cbe3ef52dde892c42dea09250b928328c863d77ff8bfe87bcc15260bd30b698327413a60a9d068582a0c3fc616b90f89829b4140a17b1125882a8c12fa081ca2ffc37d42ee61fd3207f99bfc18d26eff0b6f9e5542fbe0c55302f5bbfe1bea0e550f789497c3d9166ff8bfe87bcc7c1a715b04e5830ec3d7617bb0f8e823742eba09890f4487b342fbe0cc30b9982a0c1a160ccd3df282af41b6a1fb50f8485e7281ff0df50f7982c2c196a0d0b0b9985f7c18aa0989053a85b24867a0b0ca5bfc20a43de60ad13e92914c4196208690b5e82ed415d20e4d315c85a7412961772acbfc37d411322a78a4bfd05fc1692327b1a668839a82ff0bfd065798a2c3d4646a50f6e82194ce860ac31bb983a0c2ffa0a11239285d1c118e0ac70f638371c3e8e0cc70b638271c178e0e67057385f9c1a2e0c5705db87e5c11ee086704bb87a5c2e6e2ff112c882a0cc77e73bf0bef92e7c11660bd30bb95cefe1bea0c553c9258efe1bea49bf072f82de4c8fa16df073283954e5f27925044485f7c11660d94a4dfc20a43de60b1335b1835fc16160d0b297b834cc1c9a177304fa85a74193a34bead5fc7ac4a57d6abf85b185b8c9b9a097ea95fc37d49cbe08992e6f87b7497be174f043298a2c3d46) (ReplayFast.packedGroup 6 0x9c705138399c15ce0d17042b8315c106e08b705db8219c1c2e09770feb87f74feba5e1312c8820a41bea174f68e8a3744161a0c754ee8b7b4418d20869065887dfc10ba089d71288367d27a20ba574808397c2fbed0a12b2e85b7b27a30e71072685a448f4e6979048485b7da14273a6cee8c37d42dd20d7512589781b1ba399d16f6885ba4e03aa5d13a009e9734ba30df50fbf85b7c166a0d9f0fd2901f333a3082906fa831a4116a086906cf832c524a1d1d1856d87b6c199609cb046585dec12362fb1572877b463f920ca92f92835ac2ed60ccb04e58286c3d9608fb572879b463ede0b3f236282c7dea420e7f7b4876b461bea0b190b8c87c6411321ff5050682dfc167e92d19a66823fc2d66ccd17a6887dfc191e0df7043292df45ccec750e668c243cbe4abb50fa68c20043f920bfd586887e6410b2098f0417832a41baa0d6b0665834ac14360c9b46a897c9417f1b0d18fe4832bc2e9e0bbf06ea832a59aa20d6b05b585dacbe4a0ccb0b658272c14360c9b0703822ac13361ecb047daa5438ea31f7f064798e2c19edbb518ba787f2419520d6b05b585dac199616cb04e5834ac14360c9b0703822ac13361ecb047d82efd8aa229a746a8b354619fee2c0c6a8c7dfc2fde45c504d7902941b5e08653db97154610020bfd4ca887e6410b20bf8cca8cef74195ea951d728a05448b7a322105138249c3e8e16c70bd38269de981815185fe87e94174a0d9f072fa2e05b601ae518fbf835842fc269250ffc820142e8e1eb95fc887d1c1cbe3ef5051382e94fa4a4a432dde85bd449618a518fe4832a43f7a0a893f2d649463f4a4530f128c20a43efe1fa50568914c480fa0cb14408821a3d8a31fc905fe85bcc8f8eb7910fba8212c2f7a09930b7e8238c12d278f90f8182e1410f208d922286a1463f920df50654abe442d920c6b04b58332c1b960d1b6dc8832d59081bf91840082ff41b720bb961806be46c22e1fc8e7c8c286c199608cb41806de4617fa16f351c887ee4c0be1f0304f985d8c2e267ebcedc8ca724b3cd9b9185fe85bcd4722605f04dc87ee413e617130f818310c1325a3918400837d4b4ae6ded050d8386c12360d1b066585b2c13960dcb046582c6c14b60987054d87b6c12d66a0f2d3baca0419120b0d0464827c416ca0d810bdc82c53a3230df5045283294154a16a5047787d3c1a1ef621574882754163dae91867f85efdaa420b1efb48c5efc2e7e0d0f067f85dfc2d66e2c0e348c37d43df216a55ff087b742e7e9121050e83874123a0d1d06bf825fc1a1e0cff0bbf8243c2e9e17bf0b59830041bea1f7f0bee8d3341aaab6415c808272c2e56176b0b7587c6c2d361edb063d825ec1a0e0b875e8883234131a084d17f8916f42f4e1fa706338299c3e8e0cc704e382f1c144e0d1705bb87c5c122e0d77758882a1415a20a71055887cc47dea95010520a86041a7216def588c7dfc1b3e0885768885b7df2c20bd31f7a8397c2e4a081306499aafc1325bd11e1088367d9a22ed11e85087c152501cd11860085ff43efe16df7cb082f4c7dea0e5f05d29786c8b7a4e9561608289c1c4e1f47066385e9c2ece0a170b8b82a5c136e0a770fe38365c110a259136d3a98442ee60ca30541833358a020a41067c82acc3dea4656d308c3004105217fd0fbf8348c1506174305a19b85414820cf9053082594fc2a08150674836d53201c2118fbf82a143f4a0ad1788098074144e0e2706939afbc3e8e0cc704e385d2c142e0a770fbb8259c162e0957780885b7c3d6a0e4d2a67a20462d7a6f9cf808c7dfc1acaa18121278397c2fbe1ef5064985ccc8ae5bfe1848785efc2e9e0df5655082d241aaa0d0f067f85dfc2e7e16b3789087ac4143a0e1d048e835fc12fed4e106cf82b443f4a4e957a70837d42ffa1f7f351da4b842dbec6e10526832341332169917f89f39c2f4e1fa704338319c14ce1f47066385b1c138e0bc7051382ddc114e1f97047b85a5c122e0d770538bb8041cca0ab10f988fbd4190a9501127e85d6415060d2305118388cf1ce0b4b0bef836f5a1020ddd0b9a96b6b8dc317fd0fbf8c884849e0a2735f785f7c3e8ed6610b9982bd413a65901134b64b863de61f7f05e987ad5af42322106939e174d7de09c707398252c12ae0e4cfa70c7dfc3d466a3aea70c20a41bea1f7f0542aad843d462fb10bd187a4c2ef608fb067d82bec199609cb06e585f2c18d6085b056d87c1c108e176b05c387e6c1796281733e39a8ec86b638d72aad82234174a50db072f82edd4b021f47059a85e9ccc368d610b6f6ad8610521f7f56d085b7c17a6d7a15ab09a8ecc38e70c7140b8e35ca1b6088d05db87d1c2f4e661b46b0c21a42d7a425cdab0ff1842fbed661191082e941cbe0ddd7cb0c7f241beab90104e585dac2d361edb068382e1c148ed8816820835d416ea97810654822f415c61e8b3f5eb8604d4be177b066c8332c3e0e08d2eb30c5ff43de60a930fbf8289c1c4e09273c2e87d1c198e16c70711832cc2e660dd7053b830dc196e0e63044e8342c157a433afe30c3004105217fd054987dfc142acc811f7a8397c174a45bd2f0d8289c1c4e09273c2e87d1c198e16c7071185e9c2ece0a17054b829dc3f8e0d97061b832dc1cc6088504b285d0c16867e15370aa40841b6a0a411250821a56f430a61408075e862ffa0a930fbf82934131a2ff16e2085e9c10ce0a670fa385b1c178e0997045b82edc16ee169706bb87dcc1c460e630ba18250cfc2a4dcd0b99825935b430df50fbf83594166ad0a129b39a99c7dea0e5f063a82e94d476f1a1462085f7c1bba5a574880a6a04a50df1a18bfe87bcc15261f7f2f0d9093c144e0e27049385f7c3e8e0cc70b638bc04142e171705ab829dc19ae0cb7056687d44110ab1010b928398c19260943068582af4d161caa18b9f85dfc3d62c721054287dfc1a1e0cff0657836642d66aca106bf838756942549ed650c7dfc1cdad4a13497ad2863d466ab8ea50c25fcf4be1f7f38ea87a8cf95e088d0f4682e941cbe406f748085f7da142)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3cf0e6f8c243d8be20a1d070e82474167e097f4968835fb8be30b3f5fe0617c616fe1f6f50f882efc121e0b3f63489a4942e9eb6f1070e824741afe82f104bf687c6121e0b3f05df85d3d8d2269255b78828741c3a091d06bfa08c412fdb6f18fbfbe304f7661edd0f518a05b8de346c5729082c7bf5e30df50716b03c42f2a090d05bf82cfc177e090f047f87dbc1bea16b34178835559aa182f1e6a8837d410aa0a550fbfb1a44195e0d99349285d1c118e0ac70fa38331c2d8e0e67062b82edc3ece086704bb85f7c2dbe0cff12c8922bc3d1a1fdd05e982424c05a1f72e078f6b442d669231413882934191a098d0bc6821345fe217a70fd38219c18ce0a670fa38331c2d8e09c705e38345c176e0b770f8b82cdc122e0d77048785ff43de61f7f05bf832bc11fe0b3f0fb785d3c177e0cff5810b1a443df20d610fd8b89c522e2d1710b6fa8e442fbe8971068585b4c15e61f733df28388c150589718fbf85cccb52a4a86e8b8c2f4daf4191718f6eae4041396176b0f8d85a6c19b61edb063d825ec180e0d0705c387f241bea16f30fbfbac45dc028a5123e38362c18520e0b67c882ad4100a1ff9058685d6537221f750562a5403c4e31ea33c7287b74818d8271847f82dfc195e090f059f87dbc2e9e1fc906fabc484177e0cff581087be537621ed5056a9f5dc2dbe17df0bd18bec42ef61f7b047d833ec15f6be41066585b2c13960dcb0be5834ac18d60ceb050d8216c15b61f07072d85dac3f360bcb15e49799419521ef1200a85cd4d74a591538e666ec78d220d6165989784c1bba1fc95c808272c2e56176b0b7587c6c2d36175b0f6d831ec12f60b874058832a418d2c5b10fd282e941b3e0e5f7688be5838b630c010414837d43efe8cb106cfbb444116a16df7cb082c3417a60e5f1f7a87c1418eaaab12dde8289c1a4e70c73c2eb59843e8e09c7073985e9c2ece1ee7050b85c5c14ee09570726821a4110a0db53473ade8480adaab18400830042de6169106e082114170a51cd05718236412420e0b06c08312c119616fd0665831acd7498cb1860082a1415a284b12298be8c4174217c128e6612c63de61f7f05138349cd7de1f4704e38242c2e9617a7053b87ddcb2ce09577808b04041c9980b18fe485ba41852af910b64831ac12d60ccb06e58232c2ef60d1b1ab587fe42eb2bf91072f87c14174aa85106cf82b459a62cc20e598c7b74818eb90104e585cac2ed616eb0f8d85a6c19b61edb063d825ec180e0d0705c3ba4c39a631f7f05138389c1a4e65ed158887d1c198e09c704a28285c14ee0b1704ab937bbd2631fc90fbfa29448f8e0c290634b3e44100a1ff90bac87ae5372217df55188367c3f4a0ad17d188289c1a4e6bef0fa38271c2e961733057a8255cd97a0e4cfd18c7dfce3aecc213973a86058201aa3186fabb444116af961058687c15d8a1923185a4836641baa08ff4118c243c16fee6d10f7c87dbc167e0bbf0fbfb1a441ac20c110bf09a4942e8e0ac70f6387d1c2d8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0f0bdf823fd5fe2a7f17ff8828741c3a091d068e87d3c2efe097f7d78835fbffe381210fb782dfc167ef12106576bfc616921f4f0b598375419fe1eb106cc85dfd8fe1a7f1c3f8837d38fe3fbf1637861fc61a1ad190fdf8c37d43df216a542f885c643e321ff5050682434be4a0bbf040082ff416fecdf10fcc821642dee098f04b782fe4e792) (ReplayFast.packedGroup 0 0x5cfc11de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124)) (b36 : f 36 = false) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [72, 84, 87, 97, 106, 113, 128, 145, 193, 200, 213, 249] := by
    by_contra hno
    have : (pos 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 72 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h72, h84, h87, h97, h106, h113, h128, h145, h193, h200, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b96 b100 b106 b124

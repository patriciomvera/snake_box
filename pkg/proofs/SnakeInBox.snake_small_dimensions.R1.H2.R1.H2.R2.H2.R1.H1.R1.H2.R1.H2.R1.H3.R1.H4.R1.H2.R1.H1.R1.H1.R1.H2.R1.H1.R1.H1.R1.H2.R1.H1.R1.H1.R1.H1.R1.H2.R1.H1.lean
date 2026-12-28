import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 119307817394313)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 31338833174537)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))))) (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688525))) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130305886871693)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172850320) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887))) (.fork (leaf 122610110881943) (.fork (leaf 135804250415255) (leaf 135804653068439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 119311441764553)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 106390194929471083827036192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 141303956283609) (leaf 136905641238745))) (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455))))) (.fork (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4325689) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4505991) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4538781)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4538839) (leaf 4424153)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4506085)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4424193) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 136353133035596))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32a98400825243e161fcb053587a043b920cb10548830c41696174b0fa582a2c3d16158b0ab58772c2fd609850544827542d8a08849494c299474522dd10a9c822ac11161fcb14444e8a61002094904ad8756c16b6088b0f4582e2c3a9608ab06158762c10620c31051c8e4243c422bc98ee482a443d0123c9860082e8418ee1ee90edc8a52411161d4b0418830c43ca20c9115b88249c164e17270add87eec2cf609bb0f9382a1c3c8e2c310b608310410220ca1052c834b42e2a177f0ebc87d441a0a0c1e9aa4c300414221fe106204a526180209490aa487f2c13561fab04ad87ae467e20cef16e88a224199e0a110ff08310413761dbb0bdd856ec17761fbb06238249c18ce0cfb04538281c65e209490aa482b74199a0acd1a78821d42c1a0d05052e8307c179209290be8877241a5a0b5105ca895042efd288984a48299458120831061883244776209270b93856ec2cf608070f238e4244a1308a90ee44e4262a920ba905a8878a4183e0d0512684d8263bba0a5b0b2d87a2c2b160aab041d8ffc258131ddd0ba58232c3d160b8b0555830ec7fe309390a9c8768c2b4615fd15f8c31f4167933f18600825242a9208110b0885c14188209bb0bdd856ec3f760c4704938319c140e34f11978c294445e31e2905d48b3c63b3a1dc89a78c2b74199a0acd1268821d414b920f18418830c412a237718b4887a024ee3159d1db8c5d7415652b718ea5830c419223bb09eb8c232c40e12d718eee8752c11560bdb06188768c2b461d430fdc82cf42bfa1e389d38c20041292095b0ead82d6c11161e8b05c58752c18561d8b1038c20c41862169104c8887424f632dd114984eec63d3a0acc95d8c5ab418ed33b18b7a834b247631f9d05594f6c63d022db18b78826226b6309290ee4496c612521e289cd8c56642d7129b18b308c6c616ea0c0c90d8ca18418193eb18400822ac1556088b0f4587c2c2e961e810aa8820c259631ddd0b1982f0c3f8628b1859e82acc3ab61e8b045d4bcc612920ce905748772276631fcb0615858ac11161e8b05c582f6c3ab60cbb1498c77742c661da30ad18750c2e862631859e8570c15652a318f74831da64630a15068c890c413a92c319be8855e268631da90f14490c62bd60beb044587a2c12b60aab16e8858e26fa31fd505bc49f4615a63bd19d6887f6a57a330610af54cf4616ba1dc891e8c5eac15160b4a96e8c77741a06359092e8c75443d0139d18b5c832e4160a17d890e8c772412a21e809768c7c543b5136d1852d8334c75a31e8b0a9d4ab4618aa3f609968c93443c5122d18a9d8f3463d160a5a9668c58e4184215389268c32543af138d18b2d8577251a3168d1868c56ec3f8d20d18520831027ea31f0b0f404bd4612b238a09ba8c78cc15ba0c550fb487a94141608dc9ea8c78cc5ec20a33061985b8c52a30b9306394c54610021ddd0eac85564167a1e811d28c2d6c54a30b8b0ec54c9463f76091717b04f14617ba0a7b1028859ec2ece09bc9428c21c418e22b009028c78cc137617bb1a08856ec3f760b930ff38245c18e616e305194d6463e060b3c92c8c55242c921e490ff887ec43c513e91844582f6a5d231f2506194da462c12161d0b244ea46100216e904ea857ac17d6088b0f4587c2c155609391848c31843ac21e809f88c5694173d2f1184de877642b320c409d88c5e64173209bd0eec831027a2317eb0ed18562c107525118eee85ba413aa15eb05f585fac11161e8b0ac58256c2a76083b059e8334c3dfa15a29a08c26ec2f7615bb0fdd87f9c122e3fe197b0830ca5fc32f6105194df863efa25e11df0c5e6413792be18eee87eac12b60b3d047e8d7862dfa0af892f0c777417ba08db05ed85a0c3efa08fd04de8268c3bc61e430fa185df418ea08de9670c588413d934e1853082d843d0138e18ba08203251c3083b04ea8562c2fd53f618b8a854d25ec31e3305858342c18e53b618fb1876146f420ad291b0c2e642f323a6096b0c2b4419f135618fdd8759a4ac31ddd0eb58256c3b8a0893059e4f98618020bdd0acc8766474c30c411530c26f464c30a7b0b3d85d9a78c315bb04b34b1862caa1e289a30c7eac4a812461863285d8c7f4128618f458346a60c3088b04ad481863ec63fa18569856146f43093b0545855aa774308010f4085b8447431f0b044587e2a5b430c79053c87d0c3b2139a18ad28571253430987055c4c6862b76098690d0c29e43b4617ab1b50c2a2c2fb526a18ed18ea863f7a0ad29550c7dc42c9132a18445878ea45431763059e4f28612ce15bb0efd4d286177615469250c2cf471430bc31450c568c15f20bdb044587eaa5e431ed904de4dc862c9227218bf8878a276433c210eee4ac86118616a29990c200412b60b5b044582e2c3c361d8b1490c28343b6a1e809090c777415a60cd305b187c4c16793a218eec826f254430bdd0bc18560c13793c21850683034176a24218eba82cf27043080104ad82d6c11160b8b05d58786c2db60bdb0ec5828343b461e810460826d4176a1741063c8230a638308010eee82834181a32c104fe87a04176a0b3c9960c77743e161d8b044582e2c3c360bdb05ad830342b461da304fe821f41679274195a08568a76830bdb0ad14ad063bba0a0d0606856d413fa0b3c9aa0c56f416792541841185be2728316d9055c4a5063bba1e03058182cf27c830bbb04bd82f026c8309490b4e858ca74831ddd059e857f43c7209390fd287a62688309490b19822cc19661dc89820c25242f7e175f0ee44be0617ba1d830f41826f277030b8304c1826f267030c010efd8261c2c9216b90f9c8260c3d423c81062048606181209d90b2487ce44d0317fb1d40c31ec170d2a818b8e8bc041206175e9e40c2f7413760a7b0add859ec130e17670b5c82e0c13792f018b8e85d7c155a3b018eba8303256030c411980c78a42f761fbb05034b406100209490aef822fc19fe1e810ee48f8062d161e8b06154d80617ba08c50ea2879f4150a09bd05a3831ec16cd34018400825243e161fcb0f40874fc3b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ab58faa855543f8932b5989a8c2d475f13cb58400875446dca1e810ab0830c2516b1e8d05e64c2d63bba085b0b2d8222c2b161f1b0b4d8256c10761e8d04d1876f4167a0afd05e68a4d63aba3d54989ac777410461dc30ee68307c160a15dd042d8222c12b62941059e82ffc2e060ae5043f831dc3aa2175111f2820446ec927d584b982aca77ab15f10f344af561116346499eac33f43fe523d585f0828043bc12dd596aa887543fa21f4b0ac58596c75f121d59e2a8ab5475f12ed58f8d85a6c12b61e8d15f24ab561002085b0b2d8222c2b161f0b0f8d85a6c12b61f4b041d87a3410622be50b2085f0c3d020a210be68f55616ba346496aac20043bba09030b8182cf412b60b5b044582e2c3a961d8b0fe8820c42c822255843087a0278ab16330f4885644462a22950be18be5440ab088b1fcac5cec65292f958400858cc3f161d4b0418857841442219505ce87634156617cd0f9d82a2c3d35219584a4858cc16ba1dc90b1582e2c1976329585ce82aca452b09490b198ac543aba0b5d0ee487f2c2c56088b05c582f6c1976271584d182d0c15652b158fc6876347c2923158b198d0544c2a0b5d05ce87e343b1a0ab30be18f8561346082d11c282f6a4c2b09490ee48b4043f9617a104458752c106134158b9d822ec11161e8b0ea585a2c67b2083097f2c345414f137e58b1989f962f863be58ace82aca57cb2d650eee4cf9615fa0b3c91f2c2004180209490aa487c2c3f961e810ee482904125232e49772c7f2c6dcb080104a4875442ea22bc89972c31043b7617bb05dd87eec2a8e0a0716308899261cb16330be188ec27ecb08230f2e820b26ecb1e510fa88307c2db217f9055c8f5966342094696b2c7f3413460afd0ede82cf252cb1d4b0fe84c5963bba16330ad18768c3b8617c3143c4e9963b922a6584a485ca42b1122658f2887d443ff20c1e9a32c25242c661fcb0b9d8c19647621dc89032c8f247ef20c9111d282694674a2a0506674ce965462275891d2ca814199e2a3104008821410b60a5b0b2d8222c3d16158b0f8587f2c3e36169b04ad85cec2a761f4b041d87a345e4a0a410f40831dc520a0c309792c30042a922bc50620826ec2f7615bb0fdd877ec3b8e0a9705038f8942d5209e90f144f896129215491512879243d5222f09512c552416460add0b8e82ffc2e1638590b3285e9418ca0a5106778317c3d3e1e290b828ab42578b08010be087a04488a2cc50b8e82ffc70b216650bd28319419de0c5f0f4f85c1413b2171504cc825e45b321f389662c2944180215491ec28a51412ea16a104d085bd42c92177f0efd879742b760bcd04038da1410461e290b2a8307a528b0a8d063b830c412c20cef0b8287e0c17fe38590bd28319418be1e9f04cc88602488b15490b5482f542c6a09e9063b878a43fa20c0705dd8551c114e2ea891c2c222c2d353d858600855243f8e0a270add831ec137608070bfd8dc841881368586008552415ba09bb040382c1c2cce0c410f148268413ea16f5046e87da2410b09490b19857743b3a31049382cd8e4760b1f0b0b458762c11161e8b05c582f6c11760b5b14984a4163f821fd09882c5674420b155d04ae893e25c0b168d0f248289c18f617fa9502c5ba4500932058b3d8589a440b1d4b0fa58b0161116158b0b2d8e0163b3a2df89402c252477b20c7706188752c3e96361904458562c3a92165b16fc4f7e677321dc896fcc56746bf329390aee497e63f7a08c29cfcc79742bb929f9842d8596c1116158b04ad85cec10763f589d7cc25242c661d9d0aee8567416ba1d5d127cc7724156628f98b1582e2c197520f99848820027ef32a311e2c881e446f2170506774ade65af2094899bcc59043d01237992bc8d8e418ed2d798ece8d5e672721dc892bcc77742c661f0b0b458762c11161e8b05c582f6c11760b5b16e88768c2b460d05060f891e617861fc3143cc2cf412860ab2903cc552477b20ccf063b894e419de1fa104b08d8e43e16098b0ec58222c2b160b8b0455825ac2bd61e6b05ad8eec45ba209270b93856ec2cf608070f238b0c449a21d79048c878a4182a171505d487a7c5a021db10fd282754130a16390562822124a732a391dd84e4e62aba15dc949cc25242c661fcb0b9d8b8e676e21dc89b1cc20043f4209610f404a8e6124e0d27059385c9c2b760bbb0fdd859ec1376080705fd87bec3c8e2969161849f664e420c409deccb76418ee33d98400879842f421e8096ecc25242c661f0b0b458222c3d16085b0615822ec3b3a15dd1d6cc9dc43b912ad98aa4834743e1a24d9166cc27a42bd21e28926cc30042c921e4904d0829c418813f5994a08a4c25eb31e8b045d82aca4eb31633067287d942dca0cef0f4f82ffc19061f630569878ec2a76088b0f4585cec14b61fdb0aee8568c64b3159d112cc77cc15653c59978c8eec258b31dc90b588562248b30bbb05fd4e1662c6629410ed18568c15a60cd30b3987bcc15653b99840085624131209b1047887a025b330a471accc2eec2b0d2599857e833f42bd92999842d8222c12b62dd11b044ba66131236998f458772a4d330801042d8596c1116158b0f8587d2c41e13499842d8596c1116158b04ad85cec10762930978cc249c1a4e0b270b93856ec17761fbb0b3d826ec100e09470f9382fec3df61e471ff4831da5c330c2b16784d86612921d4b1d0cc222c3f962cf0990cc21d4123a168c9e0cc29d417321e7105e049066180216b9055c82e6413b20c409ff4c3004586209191c348333c52d20cef1974826943f4a1da50b3287a7c18be0bff042c85c542e3a0c410ebc830242c6a16489974c252474522dd10a9c8b02411560aab0418830c411161e8b0f288e4243f960beb0ee487ca4152209d51f5887a54183e0d050ffc4a5a6180215490b82826642b320ce50ebc89344188208350f1485fc42c920849068e85dc270d30c010aa48a4a419de170504cc856643af224d10f4f83104182a15d50f14821942f820ba919548222c3a9608311754c79443ff20c1f0fa88cec42efd) (ReplayFast.packedGroup 6 0x16b916cc825e2664729411e618dcf27a4716331da18c48c3e6e2dd10f81886f262473023129e85d4412923a191eee4988e5ba22e3d04ad8756c16b6088b0f4582e2c3a960c2b0ec58a0f2604717c304a4858cc2b3a0ab30b9d832ec11160b8b1336858ac2ea22cf09ae1cab543fa125c385ee878cc3f8e0a270add831ec12ce1617060b826f455870c7317b08564c18653cc384a48256c3ab6088b0f458292c3a960c2b045d8f8b42ea230e50ee44ed0e18021633059182b743fb2300316c18756c3d1608bb1b9e8270c2f860ab317be829cc6f9a1ed90b6c8a3f465ea16c304c38561c3b0e15bb05dd87eec13761e2706938329c1882098d04d6831443cea0ccc96c1c77742c6629411e418aa0c167a0afd1a3e87c6c2d361e8d1d41c797417992a838eee876f460fa09a29e41c58cc138617c30ee18ac0c12b61d5b044587a2c11b608bb0b418a0b415652b0384a4855243bba1633059e856f451fa1ed9055c8df34130e0a730add82acc128e173b065d8201411160b8b0b2a899b42c561e290ba88d6c2600709490aa4877742c661db7143e8270c2f861dc317be82cf42b7a28fd0f6c82ae46f9a09870539856ec156609470b9d832ec100a088b05c58595410b6162b0f14824a46a9928fd85ee826f47bea38ad04b34bdf6180216330ead87a2c11760ab305398df343db216d9197a8f7d4130e15870b61831d42b760bbb04dd8789c1a4e0c4104c6831443d3a16cc9a3ec222c2db60bdb115e4a1f65f7a307d841d8562c2cb638cc97dec777413461dbd16de8222c3e361e8d149a8fad25b7b3f6d0b194d6f63bba16330b818240c167a21bd84ad8756c11161e8b0b6d82f6c117637e5115ec84b413453cbd855c8f59417f134bd999e8c4f43bde08231aee8d4f43d6d3f3d8b818240c1679373d8eee858cc12b6088b12f64ccf6103e08231aee821dc6a7b1f51129ec99b4111621cd176a4c4f654da206d1f6e898f25c7b2dd11d288d8e24c7b303d05378b74412b61d5b044587a2c10b60c2b17988ebe2507b24ad04184c0f610463ddd044587c6c2d36095b0f468b7447eca1f510f9b4f7763bba25ed0b194d7763bba1755179887f2c105624dd05154fb763bba29ed13ae87ba42eaa2f31045b87f2c10560a2b04118937611160a8b0ac582f6c10d61dab180687ae46bc1275d84a488e7464ba08b70f0f85d4452820b0304ad8756c11161e8b0b6d82f6c185608bb0ee48c394673a09a2992ec252410461f510468879dc52820b0304ad8756c11161e8b0b6d82f6c185609a30ee48ce763f3a08c291cec777473f2085b0b2d8222c2b161f0b0fe587c6c12b61f4b041d87a34693a082304d1876f452393c9d8f5288d34130d349d8eee822dc2ea236e506188cf64109e171d1e8e87df4167a1dbd04d185f0c68c93d1d8eee8c4742b7a0b3d0ee18a4763cba3eb4988ec300417ba09bd1efa8259c3ace15bb0fdd8261c188e1fc70af387f9c108e09170b5c82ae42b722f6104cc8568414660c8d0546821d4129a154d0f0982a543af125ed8b6d82f6c525929ed917682f6c11161fcb0f8d85a6c5e621e8d10e68fd94116d22ed8eee858cc6eda08b704118268c5daa1dbd04458fdb62db6212c97b6ce5b43c65376d8f74899b411162ed50be18d9b42cb62ad50ac587d2c3fa1396d84b38759c2b761fbb0ff38245c7f59366d9eaa857724cdb0a4b0ea58f8b254db1ddd0b818240c167a095b0ead8222c3d16085b06158833240db27ad0ff74feb65ec20c730ec9830ca4f5b39ad0aad8756c15161e8b0f4d8326c3d1a21ad1fb24e6b65282167f1796886b63ea21db69f56c2f74100e0a071c26856ec3f7609870eb385ae415721d991d10492b66dca0c309c56c56ec2db229a09856c28cc2bc609bc9f96c325414b92f2d8b018b74416de0ae511968ccb63dd21db69196cd7346c5a088b05258752c7c5a1db69496c268c3b7a212d84b98230a7c5b08011166825226c5b1ddd0b1985cec5daa09c3041185f0c3b861fef1216c2acc167a282d8539856f46f9a16d90f6c8f7d26f9b1e33055c8261c2b7609470b0b820145b9b1e5506394d736439a1db692e6c56ec18f61617060b8ff82439b080104a485f6c18760a8b05c58592c119622cd841887f442c8208a90bc84933610ba0af29c66c57743aba0b5d19a6483365e6239f89fa6c8b442bb92f4d84d1876f41185274d9acc87ce2769b1e430ed14ad36754208c299a6caf5417b5234d8add85b1a7a9b0bbb04834b5363aba0ab29aa6c772416ba15dc9ca6c58cc167e3af90f2e8216c11161f1b0b4d85cec3d1a27e504164893615e21e689e26c7f0c2f2a16f89a26c2524420a16329c26c3004100e0a070add87eec130e17bb113a49e3619d20ae90b748d00411161f8b0f0d85b841019258d8b198815417b5298d8b9d82aca631b2f310aee4863611163e8d842d8e4e25d1b1df30aee4da362a86320c9346c308c156615db054587cea451b088b149c4f236711a15dd0bce82e747619388d8eee8216c2cb6088b0ac58256c10763e0d059e4ec3612921ddd0b198a4e411160bdb1f0682cf43ab61e8b0615822ec5c713e0d8b818550c2d45360d8bce8a4e24c1b0d1b0f5a87fd2541b2fb504034c8362e061da29106c7b545e62240d0ad14d036111609ca9206cfa443f95380d84458216c73f1300d8eee87b545e6209a30ad1830ac3b7a1e8b0ead82cf247eb16f306394f7d617ba3e6104de85ae46342096694fac222c55e931f58b19826ac3f56173b0f5c89bd615661fc3057c4abd610b615dc997ac5ae415721ed91f304b3d6137617bb053d856ec3f76167b0ff38245c2ece0bdd0f198d0445ec217930ec9828cc137a16e30639495d618020bdd0f198298c2cc608330ff38305c2b760c7b04dd82e1c44eb39b106204f1d62b761fbb04c385eec3ace16b9183ac31043f3209bc9fdac259c13792fb58add87f9a6f6b1db713dac78443a6d3bb58b198216c2cb6088b0ac585cec1076271492dac5504186139b584a4858cc173a179d127c4fad63bba169b04ad8cf941799))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb0b3d877ec140e0a7b0f248592410120a09176dccd2c3c5136db9c6d879747f660c7f17c08259c2b761dfb0b2487dc45cb538db9b2d831fc5f0209670add877ec2c921f711f2d8cd6a56b70875156c4cd6e3b3a34410fe5820ac11160a8b040d8566c2c36179b16654f96e2aba2e5b9fb9857726cb7080104a48ca6c2aba15dd042d8316c2cb61e5b044582a2c2b160b8b059587eac173609db0f6d820ec3fd61eed05768768c2b461fa90af882c842f5208c30611827546a160bb9046c833e2753717f10ae887da26537080106008552470360aef13598259c3ace17670add87eec2cf61dfb0503829ec2c921f71130d8222c3e161fcb05cd8d10413da092905ba878a43d0217f110684986e10021e1b06068283416ea1db50ece87a047c0234409c0dc20043b3a34410fe5830ac11161e8b04558786c2d1615390606828341182312a9af5c8d2c3efe31eb1e758bf2a63d7155d0aee8216c11160b9b0f7687dc42be2164910958297a79d73aab0aaa8c6ac67560a5f04ca8287c4cd61dfb0bfd856ec18f609bb04b382e1c59e60aef05418767468821fcb04158222c15160bdb0aed8308c2b45266b8400879242c9208b10fb88faac1116159b0536876743b6a34410415830ac15161e8b0bcd85a2c625609ec99d5c84ac3c9216490458830243fe21d851b558267a6357096b10d5c222c7d571fcb1755c7674688136ab86008a1442a913aab84008767468821fcb0415830ac11160a8b0f458786c2b36085b05b585e6c2d1615dd12158297c42561e490b24822c43ee20a6d04f6876d462570b750f40484ae17ba1dfb0ffd856ec2cf609670b0b8285c5ec20c331ea887e4c1379242b840082f143be20ced0f40876d410192fcb85ee831fc3d5a1d9d1a2087f2c1056088b05458206c2b36161b0bcd8b32c3bf617fb0add831ec12ce0a27054685a3415ea0c7504de4b32e10021e490b24822c43ee20a6d04f687ed4140208f49ba5c200413da17c50b90823d266971fb1062048d2e44960b5d04a48e7e410b6165b04458562c17361f4b0f7685ea410620a769d25c778c13792a4b8a9a82a5418e5224b8ece8d104701a1fca9a25c95cc1379244b8400830c442e608310fc687a042aa20c2304d149e2e3c421e809dc5c216c11161f0a99c5cd8e414ed238b8b308f94a7b17158b0fa54b62e140e1fbb0bdd8759c61a626b31f564862e100209410b4c4ba2e1002085b0b2d8222c2b161e2b0fa5879a43fa2082119bc4922e100236391999885cc4ba1208b8400824e4128216389b85c77ac2fd63b0b85458562c3db6083b04618768a5a173f4d04694d42e14b6165b0f2d87a2c2b160b8b0555820ec3fd615390ed185ee413a9320b8f0d82e343fe93c0b869087a0258171da106204d02e59a208009205c222c3f95380b8b8e88484187d300b858987fca40173f3d0eee4ffce79a21dca97f9c27842b1137f38f7887a224fe70ab104c24efce3c52289306394cfce174a29f291f9c58cc2d36173b055985f0c3aba082c94f9c200412921ddd0ff483064105e0caf0ee48565419e215c49179caf4c5ba23d109679c300417ba0b050b5c82ae43db216d9183a4fdce10b62bb30f764ddce15e21eec93b9c751c2d8e0c8506524cdce180216110408831025ae72cd90aa44d5ce5a9a163292b9c78cc142e0d1715614c5ce7ce60bdc90b9c7a4418613e7384dd829ec6da634110add859ec1a1615930ff385d9c615934738b3d85d9c5f01387394d9858ca50e7169b0b9d8854c17993fb38f2e855d473f20aed1dd9c216c5767088b05cd4cece16321f19058a4f6ce2b4a0a1504ea4d6ce11061da31de885d4a5367085b0b2d8222c2b16173b041d8df4a4d673b8105ee4eace728232f49559c5b9419ca086f06418273a596716e50672826fc1906156e9459c2b3c2dca17fe9059c565413a93f338efd87fec2b76167b0b0b8285c5fc133339b1c820c246670c711f204f4ce2a923ead197a878a4170e09e904048fe4a426724590fa34f8ce3b2e1e11052b4d8ce12ee1e11047b4e8ce18020bdd065a82ad43ade17ef0fcf8323451a616270b3d85e1a40671e110f9b4ff4e3cba1f7505764df4e42a609a293e9cc18452813bd384128259257a709490b19827942bca09d496e9cbed4106535d38471878543b0939d385ee8259c15ce09bd0f7a8280a5da71ee1051c4db4e3c6609bb0bdd856ec3f761fe7048b831cc5ec238929269c7e4c78a138d393a98561a51a70b051bc94c34e18020c110bf0831025ea70ad91ba9c26641171275385dd87d1a76a70ab904898824a66a716330fe5858ac11160b8b05ed832ec62a52953864c859f262a715a310a9c5f0c15653e538bb087a025ca720f90a9c4d94e18021549059885cc4149215769129c2f743bf617fb0add831ec12ce0b8704de8814e3db20ab89fc9c31ec2ff616489bc9c2b6415712793840085654174a2e9299c9c305c1465239385ee826ec14f634110add859ec130e1767055c8fa4e180609bc9749c33c43f8a1e690f1087d6255271ddd059e85a0c12b6088b046d4d24e2d722d990f3c4e24e3dc60a329449c345c2cf616069049c261c4b9a0b869789c2f743c660a6312ba8587c106616d9060b8ea041571351385d4878a24a27158d1a5e8d6f47dc61ee9179887f2c10560c2b0515858ac11160a8b0f458562c17160bdb0f4d8756c15360cbb16e887a343e6e1ddd0f5b821dc5bc6300d057e8ea0a5bc71ddd0b198270c2f861dc312164c78e52822dd10f774fb8e3bba0bdd0f1988a8c7a4609b30fdf821dc4c4633230477857fc7f4625a304e18770c79860b3d0ade8a3f43db20ab904c38561c170e17870add82eec18f6167b04a38291c3bce0c170b13820142baa17d50519830cc10060c8d0546821d4129a154d0f098818e133217789fd1c5c74729a08cf0ba88ebe45bb233d91b0c8216c1862088b17724968e3bba1e5d0aee8216c2cb6088b0ac587c6c10761e8d04d1876f47d6922a38aa4878cc2fca1fe5040a87adc4c46096f1b918a3f43db23cbc9b91c5b0c3b32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16889267c200412920a91069487a042de2168897a7cc6c46381374f9d908c4ac18193b4f8eee858cc12ba155d1abd8cd34181a0a0d0ed18568c13fa087d04b98d49a5c9f1e330b638585c52a20aa49527cd584122d324f8600855242f021f81059885cc43e620c290514858a4191e098f0ac085f241052398f10424ce3e141a087d0ed14f63e17ba3f331ac7c278c3bc6344a9cc7c777410b60a5b0b2d8222c3d16158b05958256c2e760aab068d854ec3e96083b0ed18568c7e1e09431e5382cf27e1f1ddd0b1982acc3f861ef30ae182bdc6a4e0d05063e821f43f7a0a0d0ba98243c3b1e340f187b855dc10ca0a650f7b833dc2e2a1f83123b854da681f08011afb855dc2a6e083115fb87e0c19ee37f78f1c876943c420cd895fbc91dc7f2e1715067b87e943ded35f78432829943dee0cf70b8a87e0c572d3ef78b9d8f21a5def1ddd19838222c17b61e3b0ed18568c15a60cd30fde87bf46a4d38f79abd833b4181930f78b8e8243c4cce208497bbc772c7ecd37778f458772c2b113b7784008c9dc5bb216f10f40826c42b12257784e58772c52ef088b0f458296c70093e779a26857725cef16330b9d8c7d42f2a0ab2953bc26643a89327784c488eec13962c778aae8257457a9247785ee82b747f4e3b17181b882dc3b1e38370abb82e9410ca0a650afb87bdc19ee170504cc875142e8e1f470add82eec12ce16170f838561c178e081717b0877a4117215350aec82c94137a1de30be9482de17ba1665063285e9419ee1ef70afb85c1413321d450ba387d1c118e15bb05dd87eec3f0e09670ac3823ec2c8e08b90aec82b64137a15b90f3c825e42d8616509c1bc5c7466ce090e981bcae5c2aee2dd70b1a85c1418920cf70b32876943b1e212b0afb4b75e10021ddd19b388214121e085b062d8296c2cb62e27044582a2c3d16158b0ec782cac1a560aab0fa5820ec10620c310ed18568c19221e431fcb833dc3f4a1da50afb884ac18920bd51d2b856ec188e1779048c878e42bfa1e21047c8336274af080105ee85b1c12ce0aa5045287e4c2cb209bd0f1c856f416821e989fcbc78446ca628a7109582664654d2b97856e82224174a08650532879942bee1ef7067b8763c133217050ea285d1c3e8e15bb05dd8585c3e0e158705e38205c5ec21de9045c830cc164a15349f8bc58cc5e2f09331ec34dc5e14d20830938bc75043d013b1799b38243c582e2085042d8296c2cb6088b0f458562c3e161fcb04ad85cec3b96153b041d8fd9c70b215770b8e8763a582f0bdd13b3833dc2e0a2085042d8296c2cb6088b0f458562c3e161fcb04ad85cec3b96153b0fa5820ec70b20c310ed18763c19221e431fb3855dc3c2236531453877ec17f63f3305be856ec177622530fc38291c78753f6784a48ee6458b137678b58877224ecf28fb16138d81a56cf09e317b64cd9e4cce15dd04ce856743b3a293904458292c3a961e1b0618828343b6a17909333c216c14b6165b044587a2c2b16095b068d820ec4e81386785be8fa4a50cf1633192c8577240cf165b1afc4fe9e100209491d388c69c5262173b045d832ec11161e8b05c58752c2d16162b10384c69e1002094905ed830ec11160b8b0f8587f2c7ae132a78afb856943ded3ca78b198768c2b4615c313ea4e29e2ac222549453cd94c4d0216b89053c77742c661da30ad18da34168635270ae1827f41566223b19054d49e3bba1633059e8eeec12b61df314fa4f89e2b721e789713c599418ca0cf70f7b8784413323653109987512584f3f7b15a3830c43f1a1da29413c550c168626309013c5e7468993fc7854987fca5f8f080104a48b8f466660c3110b98564443a13dc786188b71e12b6088b0ea54971e3b921d730b3482752638f1e3304dd85eec2b761fbb06238211c122e15b9063987b0c3af12cc784028d2843c2d24c785ae85d442f9928c784aa831ca618f163305598230c2e76088b0b6d49d1e6f421f849da3c2f443ed12b4785ed87f6c11161e8b0f8582aac2a722dbb049c4a51e2d8609bc98a3c20d42c6a2d73127d85de26c8f0c010aa4826ec100e0b0706208ea6c3c512c478eee822ac17b63847849c857f42b4530478eee8bcc4441a1fcb0afe8d9ea4f0f223b05594ee1e400e15dc95c3c316c7616165a91c3c264c13d93d8784a4858cc12e61d730ed1820ec669a158b0bf58596c707609d49343c2834181a1721046087a02450f238b04004f21e1292163305598a4e43be617f306548a3842b453f078b198cc1c11160bdb14838ac1e12e61da29983c5cec129216330aee8f01c15663a071a324a41e3bba16db05ed878ec569a1da29b03ca01c2bb92607846082832740f16690f3988cec75a20ad29e03c58cc3be609f30ad18ef4419a5280784ae855746ef520078b19825742aba346519a68222c7eda1da299fdc5c543eca08590ea24b7ee15ba0c510b61879d42ef216cd054a8fcb27df71fcb0615858ac11161e8b05c582f6c3c761d5b065d8e16269f70a690ee4493ee44f608069c7dc821451f7085b1d3d8a66241f70d050ff74fdee3a96306116044ddee2c66334d1a328768c11160973183d85b6c1185357b95ea8786a4af71633059985adc6e161ee915e94f9ee3f4a1da5048f4d9ee111608ab049c4e9ee11161f0b1b1c4c9ee3b3a344c913dc56ec188d3c7b8f568819258f71e870aa38a1ea48f7168704a38a1ee17b20804983dc777418fa09430a9c8e4ec111608aa9dddc77745162163299ddc7a2c3ab523bb84c48ffcc2bb92dbb8400830c410620b4113c54a6ee100209490b18878c4151209769b5dc59244b220c0906204aaee10021ddd05ed87f6c11161e8b04ad82aac167a17e90a9c482ee2a920c490efd82fec2b760bbb04038241c6861233b8b1982fac3fb609d50ab98768a72771ddd0b198256c2e760ab315e988bcc17d60c7d0f4582aac2a71223b844585cea787715b90ebc4b0ee190a16a49a1dc3464142a15849c1dc59a42bb9283b84ce855fc6bd616031b6d4bf6e2b2a0bc49bedc30042a9209670eb385d9c2b76) (ReplayFast.packedGroup 6 0x736184a4877743f1e08f704e7855bc2dd21e65059e8c9dc12b61d5b05788222c3d1609cb06158e992a2c31ddd04449598416de08f704e7855bc94c22032ab30c77743c2237b50b1f834bc3c1e4a618f748e9c4167952618aa4877ec3c0e084917689b1863fe21e28a630c5914194974618aa4821243fe27fa10add826ec100e24190f148561c3e2a3d4d0ed45fe862a921e0704c38bb4466022418abd0c77ec2ff647a18add831ec13760b87120c52e8612ba0b13066987bb487432bb30f1d5f686b4021632aed0c77742e761f3b045d8222c15161e8b05ed85e6c3ab61da30ad18750c167a41a18f7e9fa8613fa09ecaf50c20043bba1735045a82bb2ad4308010eee8580c84421735045a874f411ae080f048085c04129e171d04df99c84410a0ce9057485b545e6234010415858ac11160a8b05c5878ec2f360cbb399082bb411a615631a2659c8610b6088b05cd85cece642286f05765cc862c660b131df258c8612921ee910428216c14b6165b044587a2c2b160b9b042587d2c2bc20831061882644680241218aae85ea42dd95e2184db87ba4410a0c5b052d8596c15161e8b0ac58592c10961f4b0af098886ab820c30a110c20043bba6ec10bf4820642f2e1d770f0082c043c7a0b8f0b8e821bc19065ec1059b87ba4410a085b062d8296c2cb6088b054587a2c2b161fcb050d82e6c2e76164b0bd58212c3e9615e10418830c4cb8255c18ece85e42cb8309490b1982644fd821dc905598d1342f52175105898a73afd83174317f257b06120a0b36b760d2804dc022dd114a08dbfcc20253411042889bc10b60c5b0b2d8222c1516158b0f8587f2c2e761edb0fa592d048e8268c104828ebfad1835f410b678333c2aee1ecf05cb82b94b6815f418b8e8339417fe1fff0ec7878dcb68147418adf85c742a9d5b418b8290d02d6836a010b1952d063f1e171d0f7754d063b2e171d0b1b50d062a921ddd0b19878cc15ba3aff123f90a043d9e1e4f046782d3cbf020ba119b982c343c1a08310618826ec3b7617bb0f28832446dca15bb05dd87eec2e9e159d06238551c114e1e67048b82accbe0216f30ede831cc13460a950f618270c2ef231c7059682ce419ba1769040257e0618021ddd0b19878cc7d5a49010ba7856743d5a0ab32f8085bcc2b7a1dbd04d18270c3f86084f11f78a3f4130e15870bc387b6415ea15bb05dd859ec13761f2705738585c2e2e16270501831cc5ec2088d0f6982a543d866a81853a82bcc18820c4d0ee88cec285031ddd0b1985c743c221d7f1f569240411fe159d0f5682acc2de65f010ade876f4ae0209a30fe18787abe031ddd059e8230c11fa09a2ab80c300447de28fd04c385e1c3c461ed9057a856ec2cf609bb04a382b9c17ce162705018223412a60a75042a831043ba20804a480c27346b861e5112895840612ee171d0ac75f8063bba3e7f0b195b8062c66095b0ead8222c3d16085b045d968062bba6a0184ae8ef929403080104a487ba42daa1ed50b4b8cffc2c621e3106988580412ee171d0ac78a5041606095b0aad8222c1516081b0acd85e6c3f6a0a6d05a987b743dd933ff979887f2c1856162b044587a2c17160bdb0f1d8756c197638591d7f4dbfe2f1e171d06374ebfe3a6e2aff8b8e879da65ff1ed70f1f858fc10fe0b2f0fdf8275c3a9e1f5f06978783c14fe090f1c2f8580c665a337f91378c57c410a085b04458256c5ba20b6f06728d27c68fd3e7f913f8268c2e861dbd055982cf42f2a33d4913fc58cc3f863be4963fc257468c9347f8b828c4fa48ff080104a4877742c66159d1a778216c18b6165b044582a2c2b161f0b0b6587f2c3c5609ab05cd85cec157617ab0fa582acc12ba20bf0b91823f43f861ef305f982cf4137217bd0b3c85a4413222a6e905fc200412921ddd04d1876f4167a0cfd15af87fcc66be1d950ee482fc41322082106184c4fe3bba16330edc88d7c5ba2294105b7859fc5b162d730edb8567469de085b062d8596c11160a8b0ac587f2c3c560a1b05cd85cec3db61f4b055985bcc12ba2f4d0eee82f742c6609c3047e87f0c3de60bf3059e87fbc7dde15bd1ef788fbc174230d30418876ec14f61e5105dd859ec2a8e176717908201256bf25990eee4cd7e40be094891afc256c3ab6088b0f458216c7bba295f845d8a19a62bf1ddd1cfc8797410b6088b0f8d85a6c12b61e8d142f82cf43b7a349f122fc567470e5385f8ace8de7a50bf1dc30bba82f3240bf17a90fd48ba2c1061379f9996858cc44de34ef042d8296c2cb6088b0f458562c3e161fcb0f1582cac14360b9b04ad85cec15561f4b055985bcc12ba249f1a4fc24143b6d249f8eee858cc3c661da30ad18d264570e3f6f18b282fcc3f861ef30ae1883ec2b7a0c7d0b3f87fbc2dca1db7140f82dbc5b162fef16b98fbbc17a626b304b38759c2b761fbb0ee38245c5495281f84008cccc6c7237f7147d4bfbe5b162d731f778f7bc47de0ba1103748fbe40a628fc9ef7c78cc130e1d870add87eec2c2e17c717b08a92a7ddf09490aa4821542caa085f0f14824a43b923cef9897857c4539d34ef993d8577249df2b070b194e3be2c66093305a1896343b453f6f8eee858cc12b6173b14338a4c415660a5b15c387bcc3d161fbd0a9d85d4a52df0bdb1602820ea42df09d70ea787fbc10be0b6f18698a34a54df1e8118978772244df0bdb041d8222c2b16165b1c37c577450df095d0aae8d19240df080104a4877742c66159d0ece82674639e344d0aee8216c18b6165b1a4c8222c1516158b15c387c2c3f961e2b050d82e6c12b6173b0bc58592c3e96083b0bee8772462ca0ab30ed18568c3de6087d063e8c4bc3d0208f50576857b43f5a17a90660820c41721312f8400827c43cd209210af64d8be100209490548834a43d0216210b444f0be100209491fd38821410b60c5b052d8596c11160a8b0f458562c3f96164b0ee587d2c3b920c31041885ea4699e179094e7c23d42bd931cf9da78577410b60a5b0b2d8222c3d16158b04ad8346c10762f4f0ad14d33e3a82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57b117b082c2c2c2e2f6d0add8261c98615029860082f743fce5331060b57f268b9208e9049a858d4410a085b044585cec2c661e3304cc85ae4130e0b870add831ec2c2e0c170ace828cc156609e311fa517263c66170504cc85c542d7209870ec382e1c412615bb0fdd831ec2c2e17c7060b8bd841466153504f18582c18e54ac9b1649cb262dca0ce50f7758b26c1920d1104cb87e5c16ae0cd70eeb85f5c186e1ed70b1b8295c3cae53410f0894326a7e252f0b064c30042a920bdd3324828642c320c570fbb858bc3d5e15af0fd78573c165e0c6f0be78dbfc3c220cb904c38761c170e15bb0fdd831ec100e16170be385fec182e2d7317b0859243c920a330438825143c521d690b82854d2cc930bdd0f19855b4b4a2537128789e424d092584905318598c2dde159f0fff820cc2e0a0999060b8ea042d715849bb5893e22d0930c010aa487c441122165704ab85c14133217151a4953e2617ba7489057f879fc3f7e15ff047785a7c2e0a3ead04cc85ae4130e0b870bc3856ec18f6167b04dd8259c2ff60c170b139aa2411d209351042830cc146608770b2d8778c2b1609bd0fa58200c92020a8d0f5682dfad5130c010b248792418e20c4104d082a84151a1ead128982dfae9130c010aa482f743c6671f12a8485f94102a1ddf066f87d7c163e170504cc8dc8c2d72349304c38561c2f0e0c510add82eec2cf609bb04b38291c2c4e0c4104de825e42bea1d4d054655426ec1266092c848767af2135d712438564262e0a3ead04cc936c42d72098705c3856ec18f609bb0bfd962c2ec130c770f7491ec2cc1353f129788227c193e0cb70eee858cc3dd2226f37008821410b60c5b0b2d8222c1516158b0b9d87b6c3e967b310b828b62c9202159d054f82accbe021ead0ade876f413461fc304f79efc651fa23ef057a85e1c640a0a8ca9f8c2f74126a163516b98201c140e15bb0fdd8261c3fce1d670b5c82ae41866386705195c7c617ba096f0b2b87bbc19de166f3778d4bc4126a2d7304038281c2c0e15bb0fdd859ec3fce1d67239854bc6e5622f613f98952c417ba1dfb0ff3962c414660a070b038778c13c61fbb0b3d8759c689550f1ae1893ec4bf624071283887ba48f6273710f088d52412de1eef0b379adc62f7632513f985cdc63ebe337ea9b8c78fc3d7e1d6f0f089d5c2bae36f5136b8c821458ee085abab8c30042a920bdd065a82ad42dae160f05af878fc3e7e0cbf0adf87604117a1d6f0f8f91d04191a1fc705138589c2b760c7b0b3d8201c2d0e16170bfd8305c2f0e2d7317b0859243c920a330438855143c521ff11ce8521c6ba621ee93d98541c63f7e1e110477501c613ae1e110b2b57ec619ee1e11048753ec62dde1e11053f55ec614662b67275851ec617ba1e3304218310c14861643043987cf43d661db304bf91ac419dd4db1860082f743dde0bff0f1b857fc147e1d9f16b98201c140e15bb0fdd8261c2f761d67261853ac6d6620bdcbb58c55241452162935a851ac610fe20650f5685dfc656a2dd4b958c585c122e0d170add87eec2cf61dfb0bdd8581cb16154b18add8201c12ce54312c58c30042a9216490f24831c410e227d8a058c7a8419717f3185ee826ec14f615bb0b3d87f9c2ece47319ac7828caf663226f3700891fad6630c33051985e4c749553318add831ec12ce0b872618574c6b8621eb7043b8552417ba4bd1049a858d413d215e90f4b854dc18ee1e770adb87cdc3b6e0cb70b3b878a42e3a08070503856ec3f7609870ff38759c2d720ab9061985e647d255c319bda880cc16dd4c318b5c8ec44157154318ffd859ec7b1d44318eee858cc2e861d4305598aa4c15fa7e910b5d87aec1516158b044d8266c516957d184ad8756c11161e8b042d830ac63194bd18400877742c66156d2d289bd4444de761137008577410b60c5b052d8796ceea2088b054587a2c17161fcb0f1582cac14d61d6b050d82e6c2e760abb0b25833ac3fd61f053f009a94455261dbd0bde98c44134616793f6087d542aaa09150ec88e1cc15660a010f7987d6411ea1dc50af687dc42cee4d50b7a8cbcc451f26a90bba8c216c111609ab0b9d82aecfc0209b8b5a8c323c3dee1d8f1b29877ec3ff615bb0b3d8259c7b1d4d518b24877ec2ff61ffb0add831ec2cf609bb04b382e1c8ca23a333b2896144191e1ef71ec78763aeca31fd70f1b8f63c12ad46518f1f8243c42dd5a51ab508cbfad4a309490eee931442c65525184a4877742c660a15318882cf498a308fd04d185d0c15667e910fca8b3c2b0a31f050ece825242a921ddd0b198772417526e91060a87d542aaa0d1505599fa44167a1dbd0bde8268c2cf21ef306488c4bc3eb208f50ee2857b43d3a1f710b24882ec3bf615bb0403878a410e21d9f048f87a7c42557e918eee823f467a96e9184a487774c6220b3d15af87ea42be2096504ea5aa4619d20ae90b7487ba42eaa0cd5179887f2c10560c2b05158222c15161e8b0ac58292c17560bdb0f6585e6c2d761d5b0ed590444ea2229310f6e877742c66159d05599f80413726311059e823f47f8d63118eee876f42f7a0a78ae88c2bb43dda0b21047a5d44610021ddd0b1985cd4116a17010f6e85bb4bd420bf13088c5a4c77c941118400877742fd208190f008b682ec230bab0bd58222c15160c5b1c3756846180209870ac3856ec177609bb13b9825ec13b26c1185e0831029823091504c8831e2a823080104a48777419020a810b18878c4167a53e10f4458046100209490eee82e84a2c27361377098f8419020a810b18878c412ee0b3d0b4494f86681a095ab1f0c20043bba56e10e9e824042e02094f0f328c9dc136e0af128f08d00493c3088b042d88212a3c30991061885d2c3d161dcb15325bb862dd21ee913da8753aadc3080104a487774a1c217e9040c82e3c3cca0b37193b82bc4f1c2088b0fe587724122a0991061888f4418f178e184e582eac10b62a653f608f9daa1c309490eee82cf453f2095b0ead8e9c42bba088b0f458ded42aba09cb06158799474c9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e00b442c76742d2e4f04b842c7cb4115a0cad0bdb9e2a4176d5f0584bb8299453754f05840082524f00a085b052d8596c11161e8b0ac587c2c3f961e2b050d82e6c12b61dcb0fa5877245ba25c050b56959e4186236e5053485ea412a21e810ea0998149c0a16890fc7538166a92341104899e962cc0b1e1119b985eec68221fbb04898245c5ec224d30b4495964149d5c059019963e4ebf20af135b88262410ca0cb6bc02c2524d1f25af93efc877243f96088b04e59abe4ebf217bb1a089adc43f76091717b08934cb7f30cb7055b82194b65173f98400826242b121621138b5f7e693f208652afc935e4ebf333730f9b557e62d5a79f90aee517e63b7a09a2bcfcc252414d222052b3c527e6bdf233733c7c87cdac3f3567904c48da642e955ef98bdd8d0443f760913048b8bd8449a672f92d7cd2be4d5f316ad104252be6406658f8b97cde3e42aba0af10aee82624115a09cb0445878ac14360b9b2b2c82adaf1f316ad1c9c563e66f6a1f8eb47cc25245ba2095b0aad8756c16b6088b054587a2c171609cb0af585aec185608bb0ec587724dc0216ad065185b74eaf21fa50532985e49af36b71065b5d5e62c667e7932bcc58cc2aaa1d73055987fcc7ece09131a08985e66a921d36a0bcc5b4477a97e7984ea87e5477c96e798bea8b31c5ec176798b56876daacf316ad0418599e6100216210f4082fc43e3209c5051c5c9e616820a38a93cd3e64f2b216ad21dc831fc3dae175f0b1f85efc1a5e1e0f243c5e1e612e62938ac3cc252411520c30a43cc200412922dd910428216c14b6165b044587a2c2b161fcb0ee587d2c10620c3112678c104e77317a904a889c5c2d1143b9840082524110645b90f808220416220837260c516e6100209493aec8d904dd720c810540858c43c62168929f08802add730801201c87674f172082f10058256c16b6088b05c58752c13961e1b042d8762c186215dd3aac85a242de20ced1c7087a02f173094920b482fa4185e09af04e7821bc410a0ae5042d8296c2cb6088b0f458562c3f961d6b05cd8772c3e961dc919f9820c42aba17a905a887f3c477616890ee782194160a0855056c82f3cd6e24139048987eb43dd9413986008824c117216c10620822843d4a16c70f63856ec17761fe70f0b8ff82e473163305598308cfd823bb50bc8570e63fce08170add82eec3f0e0a471f13510e62f861fc30f68560e6129215dd04ae822a418622bd50ea5500e6100209490eee82cd42e6a1d3d04af824042e02080d0f0d8346c11161e8b0ba58296c10620c310aee829a411523400baecc77742c66093d0a9e85e8c3f4608630459832cc151e52d8b0ecc26f42bb208b8bf6cc316c2cb6269905458562c3db61f4b041d8230c106209a31e5a82d44184552d9bfac8252410b60a5b0b2d8222c3d16158b0f8587f2c17361dcb0fa5820c41862362f1a2082bc414d21eecbfacc20042bba1d9d0aae8d1046c321fcb0615830c411161e8b04e58786c2b36168b3aac829b42d1217410b7887a02eab308010636826c46256080cbcacc29dc10020949272c87c04110209c90ae487b5c40160aad370053966166e6a590edb559662aba159518979e9662bda2b5f047a5a966155a3641049b85adc10021ddd322c82cd42e6a080d0f0d8a5dc1a35645984a4858cc40161d5b2be887a2c185608bb302cc557412ba3064bfccc25242c666f998ece8eb629f33639905b782bbc3cde1f6f052b823dc139e526905569278412b5639984a4877742c666119049e854f42f461fa304318318c106e0a8f0bd787f7c3bfe1fdd0567831fc14ee0ce5186982ab4110617bb0bff87eecd6e23411048b8267c5ec23fb312698297c2b4a5719042d8316c2cb6088b05458562c3f961d6b0695855ac3e96083106189bc64688217a917ed5bc6613220a910b4c953a2ae3308010aee855743b3a31ab1a2087f2c10560c2b044582a2c3d161d4b0f0d8252c16d6168b0418890ac2aaa09950ac287b445b7616210be25846694320b371bda85a5c155a364104db8802c12b6088b042d85adc126e2084a50cc2004129216ad3a0c87c0411020b110f6b930667b8e200aba0cd20642c9e1f4f05c78253c12ee41690ea75206610020949067295fa419020a810b6487b243c1e6e01100555fa6100209490eee9e3a417d217e90ff483064105e0c2f0657826bc1a5e30d30441826ec2f76086f0add87eecd6e234110ff38245c179e091317b0882141466085b062d8596c3cc6088b05458562c3f961d6b0ab587d2c10620c312a748772418d217a904128934c3f9d54e984a4834a43e521784bc74cd904fad21ee505178257c2bbe175f18698220c401617bb061f8256c3f766b711a088222c122e0d1f0af58bd8457a615a5126982e7afad34d690497905a4165d4d69a2b4858fc10fe656984ce9cdc28ad308010eee905a4166a173510428203450c20a5aa0b4c25245aaa200b04ad8756c11161e8b0ea58216c18560c313934829a42bb97269928482522a4d30b6f0ab78802a84d3094935d4829fc15060883100585bbc3ffe095b0ead82d6c1066088b0f4582e2c3fce1d4b04e5830ac3b1615bb04dd8c34c2d9e57d10b3b96aa45aa96ba985fa94ea4db5216cea9d4d3ec46a920c8304dd8b74c3ffd6da984a492aa42dde33730b3b826ec2b761fe7041987ffc528257d104ad8756c16b6088b0f4582e2c3a9609cb06158762c10625aa986188d8bc69f54aa996e88256c3ab60b5b044587a2c17161d4b06158762c2cee3a7117e388d7af1530875067a85c32d153171504cc82d12e15309891532821a43b9140a9864987bc419a6472904c453ca63ec615b10569856248e530b3b05c585f2ab6531ef104c45aca63bc60c590b6185df2a6532d732c5858ca6dde20bdca194df8a41462159705bb82fdc181e170f044785a3c2b1e08f704bb8783c2dee36330572904a62e3a50c8bf14d2b243b2e1ecf0bc785b3c199e154f04678753c3f1e15770f2782e5c189e0ae5361497f24d6e23372b614c2874dd814c29860082f74a052) (ReplayFast.packedGroup 6 0x1d670bb382eec3f76167b0b838281c14f61e2906208315475354935a89a87cfcac69513586009f8d410825634bf1ad38d4e86a0b5f2b1a538d617ba16bd2b1ade8d4153a1edf2eca5e8d6946a17df0b7f97652946b6235051785abcbb296235a21a87b9413be5d94ae1ac5fdc3e1e324f25ca5d0d6886a155f0b9f97652886b5f951b2093f54bb2968358b19822ac1556088b0f458296c3fb615dd3c3c8768a9fab080104a4858cc13ca0be50bab8577c16661f33262a87e943b4a0d1f05cf963542ebe51d505ed87f6c11161e8b0f858256c1a3629b11d9087a02a3ab1ddd0ad18768cceaa5c5513338222c12360d1b0b8d8e7e412b609db054587a2c1716099d0f6d85d2c3d564a55366ac7774167a0c23063e878e411f256790b5b56356eeaa354931948be0412ce1d670add87eec3bf60a0727aacb5cc9a497755853d8d1ccd6e1675584008777414961d4b04558216c2db639f904ce9a9542d6e0c312b3c905545ae20b3d0bc8831f414021e39047c8308c19b21ddb0f4587caa82ab1ddd0aad82d6c15160b8b0aed8762c18466825047c831f43c716a558eee929562fba15fd0461989563c721fb93e2ac30c42d6d5c5595a08a6c470414c558eee8af4c2bd60beb0bf58222c3d16158b04ad8e4ec1556083b1c2382cf2ff2b1d9b053657e566c825d950b278299457a615eb05f58222c3d161f0b2e0a52e56533215dd0b198fc5cb68a5095149c5765644de1da32aca9c654533155958b198577412e6344cbccac25242e921f49224a9c6563aaa206ea8cac259c2c2e2f8117f05fa56126a2d73150687f4a9d2b08ab05558222c3d16173b052d87f6cd52b71850ad152a563bba0a5b0b2d87a2c2b160d1b041d8ce3ad92b1ddd1a9382cf42b463e9104ad512562c6629990aee87e747dee5b45284ac222c3be63b40a04ac77742c66093d0a9e82e8c2f461fa304318318c11660cb3051b82a3c3d1e17af0fef85afc3dfe1dff0fee828f41a661733200a9a454e22a6624ac8ac56ec6c8d6915b10a92d9467157115853b8e4e410b6165b134c8222c2b162b870f858276cd429661585558346c2a725215049c5a8563e96083b12458912aa42b26870400588567d1a088b0f858ce2ab82b08010ee582aac2b1209890a9c824e43e823c0aac0ac599414ca1fa50bff82b3cc652099ea00ac2bbcf24a0acf06729139417420a770f088c34c18fe09bb0bdd829ec2b761fbb0b3d87f9c122e17673b7285ffc4d662f6134f282674dd4a155d3b125a796d6e20c3312698267c14be099d1fd985694c64a56252b8c5db966b6617530f1d824ec2a76088b054587a2c3e161fcb04ed87b6c2e961fdb2b3c830c42b4636e534128308a89cb66a5223293a94f8ca17530bff945942e0a0a7718f592d94ea4a5b650b2487dc45cb61e5d04ce8cd6ab6cb1dfb1e3098d9296cb09490b4587a2c5c31636585ee877ec2ff61ffb1f99856ec18f6167b0b0b82e1c142e2f610b5c82ae470ce0c32a8b2c5c7418fe5e653a92829dabccb1f0b0b458222c3d16085b0615857743b3a155d1a205a99618023b1105ee5c99612920b6b0545820ac59e17c6584a4878ec2a76088b0f4587f2c14b62d78a232d3a94f74a62a504008c7ac2e3a0c7f0aae857745cb6085b052d827c411161e8b0f858346c52417ba5a79285d4c2ffe6ea531948a0ec133e1f550ad28c6ac14be212b0b248792411621785048c9fa942b7609870ff385ae419721e3517485fa961376080733925ba962e3a56a4a752c58d47d5a2d72ab52d8c9418fd66a5bf92952947d1a088b0f8587f2c13b67ca53152c5ffca14a1752be52c7e0c18fe0a7704ce9fb64727154a5a85285d4c2ffe1f83063f829dcea4a218d0f85542962a761e8b052d8e4e2fe4b77250bff85d4c9e4b21ab0f1d5dc963f066b25063f59c96b1624d25141d94c94133d6b25853b95494ea4a6324a992c569414bd632584a4876743b921fcb04458986a9a4b36bb06005d496714e0800aa92c5a2c3d160c2b17555e4969c4a7ec504a4876743b920c2b0f4585a2cfc4b33d9053b57896143a6b71261453896fd8a6624bb12c5774ac4b269915c35989612927fc50ece877243f96082b06158222c15161e8b0ea585b6c17b615db0b458568c3b461e5d0611829dcd04b08010618959e4489615511bb88230aff8b15dd10d58216adf8b094931e2877243f960c2b044587a2c3a9609cb0b459cf16186273f92b3c58f16129265c50aee88eec2cb617a90ac587d2cacf165c584a4821a414d261f8ace2c216c14b6088b0f4587c2c3f962f76a0e2c288411e97ec58aae82bc45cb56ec59a70820029d8b09c305965db1614ca1638ab62c33dc3f061d8ea362c21bc15ca09cead62c57fc15ca08eea562c7cdc15ca1e76a962c76645e2162c58641858e2858b095d05595f316133a172eae62c222c15160a6b0ab592612a98b082104f0593162c66085b052d8596c11161e8b0ac58256c2a76083b14a08334c3de615a2a7a2c93bc15657745855c8576413b23074a3a2c7f9c8f420c16ada2c58cc1566173b045d8222c3d160bdb0ead8b744588e1da3183d8eeeaaa8b0a890b62827528a8b0c010b9c82764e28a08c4a4a2d10c41345714584b883102a28b0cc31266585161a460b2ca0a2c2f74197a0abd0feb9b1129c8b098705c3856ec18f61617060b969165ec217d2b522c2f74130e15870add82eec12ce08e73594826f2d88b0c8f3b0453116830a0966ba22c7774134608fd0ed1511162ef20c470523856ec177609bb0ac38cdcc48314045862d8596c3cb60a8b0ac582e2c2f561edb041d87fac98226d84b5c2c296c2cb61e8b0ac598e163b961f4b0ac4834a418616d858b198275417e609a30bce8230a8b0b16d91be65e6162b720978acc2c222c3e1633d8a4c2c22143b0971858b19857743f3a2258a0c2c89ec2ef17e858b1087a02bd0b09491532822a43b960c310f4585d2a8d0b5485040082524c90a1711052b8cdcc2d2e6b712b3c8795c2e9615b104328dddaa90b3e333242c76749e09448596e89a2142d5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd33454541763f062a21061f8259c3ace17670add87eec2cf61dfb04c385d1c140e0a7b31ce85e94ab3a0b9eb1cecaf4c2bd60beb2ecec222c3d16095b0a9d88482ab3b1e6506328593c1a3e2d730600826643e7209d90620831c467f61e2504245ba76bcea1e6f0f4e8267411be7eed0ed182f6c2fb61fdb041d830ec11160a8b0f458562c17161f0b0f258256c2c961d9b0ee58346c2fd6165b046591db457a615dd1cfc85d7c134a165d056f85c14a23a1f83151085adc187e09670eb3830c43cca17a50632856ec3f760c910b2782e7c1a3e0a070f088b5cca4c20c71043894cd2a23b744d05cf876e4d81a541d061f8799418ca450d0b278347c3d861e1104cc95e847d5a16b916b98261ce8c215bb0638821c4b6ea3646aa0ec2f74a03a164f0f0885c745b1653f110959f132a03b08013a468347c981a171504cc85adcb41a0c312b3c85b0c3d8617910500875042e821ed10b4487de42eda5c3905368798cc3da15bb04c38311c2d721e7919b9856e42f761fbb0423587b62c2e53752d225fbb63c867b6d0ad182f6c2fb61fdb041d830ec11160a8b0f458562c17161f0b04ad87b6c1a3617eb0b2d8232c57a639f904d282b7c8eda175f0f56970b4e89a0b9f0b829b0348a1a0c3f2d0693034b39a0d1f04328593a8edb374f04005edb613864e2d0baf8999c2bba39f90b82914b456821e1b048d8346c1636088b054587a2c2b161e4b059587eac13b6164b0565855ac3b361edb0ba582fac15d61d3b15e9826949b5a5bad0b27877743b726c0d046185f743f7a087d063e8308ce0da17a50ad2830fc1a3e26b30b8a826649889706d84009eeb4187e0c650ba982db414da17b105008750411b20c3116b05eeb63aa648acadd6dd2343cca0d1f061f89acc12ce15bb06239b0342e2a2062a6d6dfcb43aa61ddd0edc9b034118615bd0fde831f4e55a0b9f05d2856942c9e0d1f0b8a826642ef20c470523856ec177609bb0ac38c34c2d7172ad85ee83314915a164f3a468347c2e2a09990bbc8311c148e15bb05dd8259c2b0e61d8a456c222412ca178505d885e44f8a97f2d856e830fc3cca17a506328593c173e0d1f389687c74d81a171504cc85de4628e0c470523856ec177609bb040382fec61a64d24a296c256c7042088b05ba8786c1819712d8fd38219c2b760c7b04dd82e1c61a62418a716dc73412b6088b0ea5857ac10b616db15e98e7e4134a0adf0f56970b42e0a5bccae16c7e0c544216b7061f8259c3ace17670618879942f4a15bb0fdd859ec1922164f05cf877ec124e0a07053d878443d9a2d73048693492b79b744d05cf9f734187e16b70618832448a197dcdbce68593ce91a0d1f260685adc18620c912d065e7362e3a59cd8edc90c342b7a08c2b8e6d62342bba39f90b2e82b7c3d5a170537a68af4cb51a1deb05f585fac2c9e0a8b0f458562c19ca1e110ab5854ec3e9621211c05830fc3f0663292db294fc41a3e16b70f24830c411621d8504c28338c3f72257ab7a6c2694da9a1f831510830fc3ace1e650bd2914343f76164f05cf8314414a20a0716b994cd2da9b15493a2682e7ccc9a0c3f0f32831948a1a164f068f8314414a21e1104cc8fab42d722d730f148261c18aa5914b326c2f74e09a4f8d10958347c10ca164f0f0894fc45b167c4da186934942e7a1d991e405d136174a17a50ad28593c187e0d1f0f08921362e3a6328b826c7e0c2e3a164f3a4682e941a3e0b9f27c6d30348b1a33730f06826ec3b7617bb0add82eec3f76098706238229c108e0b2d0b8a8266412f208b90afc856e28b1b0c010aa482664b41a3ead0b5c8294418a209870f14856ec13761d7b0620827642dea15d10f0487682b51b080115e9857ac17d6088b0f4587c2c3b96158916d8826c43d01748d8432856c457a615891b4c82faab11b165b0f2d8562c17161f4b0ff58af4c134a500d0ade85c14d81a450d061f87e0cb41a430d0b2782e9410ca0b9f26068347a861b1e1131948b62ca7e223932db28347c9a4a3f10a286c79942f4a0c650b2782e7c1a3e1e110b8a826642ef20c470523856ec177609bb04b38561c54422418ad06c7e0c2e3a164f05d282194173e0d1f0b8a8266488896c0d86489f152981b775519b9890648e8a09871049856ec17261f93347a94652a01b1db915c35803612920b29058a5ffd62c66206f04b982fcc156577f5b8ca96712afeb1633178b99bd28feb41f510425efd63cca0cd2adfac799415a56bf59b2092fd6dae216330aee8216c2cb6088b0ac585cec107615a322fa8ef92cbeb2aff197f517d62c660bf31037567d62c6624ef1fb782acc2a8615c3364a507d610b6165b04458562c107615a31fb78768acdeb1633177b8a7e4520e64c513c352bd6e1520948b97ac7d8c15a552f58eee891e42c6542f58ae18568af9eb15c3068987fcad9eb0c01158085522e9eb15392a7ac24e411321f1918a85e3d61a325f750a9c5a3d617ba1e3304b38585c137a1fe306395fdd62dea1da0afbac22ac1556088b0f458256c2e761fdb14985edd617761ec6adbac55243c660c55052a8efcaa6eb0bdd0f198259c2c2e09bd0629831ca9aeb0917068b87eec2cf617bb0b0393d52b2eb1fd304198bd84549e2f80a8bac777411860b3d183085b6abceb08010eee9a9d42fd21fe90417832bc3c725a75a74a9a0d2d4eb16332a3a8d90498ea0b330f99830fc2cca4c54b63ac31543ed14c75b8ca9125497295475bcca921d4134a16e51b20981d497294875ae1a924d49f6a5f94b03ac58cc16661f330b278299498a94fb58b1985c746c825d95059987ccc2ebe26671cfc82674836a1ddd0bee856d4141a1e1b068d85c6c11161e8b05c58256c13b6174b0fed87aac2b466cd50ed1506d610021ddd325a8280453621e1b048d8346c2e36088b054587a2c1716095b069585d2c3fb61eab059e8568c3b460b59312a8e902c96b08010eee8cc84167a2a810f0d8246c1a36171b044582a2c3d160b8b0f8587b6c3fb61eab0f408568c3b4615fd046182c643c7153358600855242ace) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e92421989f4187e09870ac382e1c2b760bbb063d826ec12ce1f4704338305c188209bd0ade87e64b97a088b0475857ac57a6086532518347a9dc72d730b5b87ba4c7460d1f31719de8c187d6ae3860082f742c2e3c75048b58b8e17ba1e3317b09818c163a6f631f3085ae4130e1d870add87eec12ce17c704de854d414aa0b25063985b8c9c896f638600857548ec60c411f308f2028ec7154905ee9458c3e4a1ff10f1485a54cac61f9904de8259c2b7615e70ff38784c2fa5656385ee85ae4130e40632722856ec3afa3fb4a8b1c78ccb4c616b904c3856ec3a8e16c7064282a945c9e1ed306799098ab4c70c0105ee87e642b8209bd1e508212284c70c0105ee85ae4130e158705c3856ec17760c7b04b38239c2ff609bd0bbe87704109160639e28934f280c715490f92876243fe254a32d085de8e11060c6515e9857ac17d6088b0f45972f42a761763056958e8e1802154905ee85a148e8a57a1349e8261c2b0e0b870add82eec18f609bb04b38585c120e1f4704339a994188209bd0ade972f4111608eb0af58af4cc9460c3f24218593c3d3a4d25063882124e8c21ff131e19528e2b521e28b251c2b743aa62f611ea88778c12ca17d304448249410a6089d04b887d12de470bdd0f1982ae4130e15870ec382e1c2b760bbb0fdd831ec137609fb058387e1c3a8e16c704b38585c112e16fb04838291c3e8e17170be385fec10ce0c173d2185adc3dd209052d619c88c5ec24afd05c987e4c18e609bd347a9dbf2e4471549061f9210c2c9e4d2524e19e08c3e2a1e290ff882294108a0848bc11c30042a921e33056e854d4c7861ea5045282124101616710522831c410e20c730f8e831043c5217730ef687da413a27984b1e1c30042a920add0ec4858243fe20c090f8e878a418820b990462859b48e8549c38aa4878cc15ba15d5052a8315418e61e29043882124144a16090ba28204c3e395ac3868f83214e286164f26929930c187e0c6504418af4c17d61e8b0a9d9cbd2c9870c010aa4878cc5ec27b4313b985a949c8a15d5052a831543b120c090639878a4188208f323a1c7e443b517b438aa482f743c660b930fc987b4c18e609bd3ca1857542e4a0c550424878a413520ac305795e50e2a921535045285a54d8c1714384708219457a615eb05f585fac11161e8b0ac587c2c3b961f4b39e25e90e11d2093505ea820d45ae616b70b278241411c24843061f9c10c1a3e0c8504328229457a61f71174c82faa90877afd35be5c10e17ba1e3304cc92e0c10a60b930fc993c0c18e609bd347a82b0c7aa208c50f3682bca9707154905ee878cc15ba0c330f529391412d20be30ef18278c3c52089d04de831cc2d520bed0485879e42c4615b8a0c1c2fd4d8fa164f0b749a80c126a0bd5041a85adc120a16ad313e8261c2b0e0b870add82eec18f609bb04fd87e1c2d8e09670b0b85bec148e1f4704738305ceafa7003227e9ebf4187e5bfd2f1293c0e2a920bdd04cc90c0c137a1f93248187a942b7209690f3c85aa43c5143038600855243c661de30be98231417260aa90639875c415861ec10bbc5240e180215490f1987e4c3d4a4e4504b482c2413c60aa106398588c6f99460395e996a34b30a15eab501dd1f4c4fa09870ac38761c2b760bbb0fdd826ec2d8e09670b0b87d1c11ce17c7323e9d5f4cbfa7003868f8219457a615eb0ef582fac11160a8b0f4587c2c2ad6084b0ee59aff2b7fb2f612efe5aff6100215b13a46826143d1233d904a095312bbfb091d1ea8828cc41261ee329ba597f617ba1e330b5b913f4f5fa0c3f17b09303495fa1ed305c987e4c18e609bd3b7ec22542f320b450b12854d2f5fb1e6514a08af4457a54afd8f199391413c60c73052a854d4188a0ca4b67ec777417ba1dbd04618df84552544fdb5be830fc981a5e25048e9ba7467b21f0b0445857ac10b60bdb15e98e7e4133a1da3056f8237c3c86458cb5bec77743cca2bd3128882fac2fd61e8b0ac5854ec107626a0babec300417ba165904ec8576415b20c4104de857bc2b7a1f990b3a972f4111615eb05ed8af4c3cca0865061f8347c3bc6177d0f218768ce88a2a92b13ec5ae4157209d90aec8f982d8fb2d732a3e9d1f62d5a16b6aa3ed11f4c8fb09050b5b511f6c0fa09bb0add8261cd27a0d1f39de916f2c0fb5bbd05c3831ec2ff636910b5b87ba4e97a0d1f3a9e8267411bd5bbd920c8347ce97a73bd8f7485adaa77b0c0105ee8201c140e15bb0fdd8261c2f761d673ba285ae28b7b0bdd3a5e826ec2f760a7b0add87eec2cf609870ff38245c2ece28d3055c857bc2cb215d904de856f4b97a088b0af58af4c18ca0c3f0b8e8f542b97b1ddd04ad8af84494174bd8eee9b4f4187e0c6515e9857ac3bd60beb0bf58222c15161e8b0ac58256c2ad6153b041d8a5042b46380b269285fec18f60b870b5c8a34c123215ef0ac282f0c45416d3d8b8e934f642564d24ba9ed5e84d27a09870add8201c5ae67e3cb49ec2f742d720ab9120c85e642bb22a60bf1ec30042a9209bb0ebd8201c160e16c70b33890649a4a158705dd825eca07a08490638821c4efba0c410f1482b7c13b239f91ba88216c3ca209d104458d1842bdd503d8600855243fe20c090f148310410a23c18bbeec30042a920c710ec4821c418821e2904ec85744fee953dda82e85d7cecba1f0b06458762c11160a8b05c5857ac3c36159b042d82f6c3c761ecb0b95821ac2f3615db05ad8af4c2bba39f90ad18768c133a165d056f8270c3c8608df272e83314d9ba164f047085adad9bb08010aa48777411125e5d38ae82cf418461fbd0ada87de43fea09750510875b411da08d9053685d4c19f208b1061f879444d662d8b04b38559c3ace2d730add82eec3f761dfb06238229c108e0849059685cb42b721ff104268cb42e2bb1ddd0eba87bf43fea17ad04f6579761002082105f853976acba0b9ebb2edd4942d6d565d8bd282e942b4a0c3f0b278347c4d6609670eb382d9c2ece15bb0fdd831ec2cf61dfb0ba38281c168e0a7b16b982a14b162) (ReplayFast.packedGroup 6 0x1fe9040c8306410ae0baf0f0082c04187a1e3d2b4590d2cc79655cb060282c14166e65cb0ee782e5416a20cf8b1e5c26942aca17650fe782f3c67e6161513f95572e2b3a45cab2e5cb3c4129145cb8b1982accbe960b372a85985cc120a168305d08754c8d96300b04a4855543f2a40450ee451b2e2a92163304e187bcc17e617c30fe18771413aa08af0ee787f3c10aa0ad929de8a34cf9a609870b42856ec128e08050edc82f444b620b14bfa5c5e5415f15f4b856a879942d060b3704a4858cc11c208312a05910e42f521ef33f6287eb42d11434b84a4858cc2e0a5a4b272582accaa160ad50ad187bcc166e08e1041882834887217a93f62821b42d115e4b850287f0c2b454e4ba2859542c15aa38ef059b82384c4415a4b8b199c62c1386418b0559829ccd8961e650ab182b4ad897163323629912c15aa2b06b225c2524c096172f1c778241413c21589303982622c0970c010b1982cdcc2e6090505d08768c3c8616730ab985614179e171504cc85ae4130e15870add82eec13761f87052385de412f20c910628856e43fa20c410f2891612e317540b0ad18241413c1418b84a4858cc3de617c3047a9b5cc59e1568b8b198580c2e0a159d055998a2c80161e652945c2c4c19a5628b85fa9b22ca81608e1059b5b22e1802163304e187bcc3f867bf50ee7821bc8d8a26b304b38559c2b760bbb0fbd8261c188e15472a8582b5410ca0ba50ed182f3c3f9e1e430b8a8266410aa0ad90bbc87ce4100a0ac10f9082442aa170b370470985ca8a1716053f605e42e2c6609330f798568c2d46160504615842e2c661f0b0b458222c3d16085b05ed822ec2bba16a304b990b12b41720270aee5a82e10021ddd059a85cd43fe9620ba0059b02c137e33d90f3b5b02e3f06163f19ec876daa817497304d282b543aaa0a650f3282194174a4ff310425802e173a360ca005c21bc3f060d2eaff9c26dc8072163ea7f9c777410b60c5b052d8596c11160a8b0f458562c3f961fab04ad8276c2e760abb0b2585eac1a360cdb0fa5820ec2b4609a30b01876f483e6163d395985a0a83e7080104a48777415ba637305f485fa43fd20819042b85ddc185e1e2f0557826bc175e1e010f1e8273c10de1fcf05e782be42d061dcf05fa82b64160a0b372b3c830c42ada0bad25b98227487721d9d349e87724412617510aae8244c3fe67238a5b9c219c18f60b871ba958dce3bba0b3d0b199a5cc4fa96d738578855742bd97573840082524b0f2567906189cee43b91697384ae9fa4292e74d3339398eddcc2e7080104a4877742fd208190f0082cdc120a63c50ece877243f96645304459e382e4e7080104a4877743a7a09010b80826dc120a63c504d19becc10b60a5b0b2d8222c3d16158b31c28d002c0e70af11bb3501ce10b6088b0ece8d002df67386f2aca8222c13962a64b3d9c20043bba17e90ff48273c3c0a0a38b9d9c22ac155616ab044587a2c2b161fcb2e59536ce167a0d130559556ce18e609e30be9516cead6671b32be8566ce3c76240b3a59526ceb38a3af8b8d9d5acc12b61d5b044587a2c13960c2b257a53ace120a5b92bb59ca50419a556b38f028b744bce946b38f029b4caf5670855056c8f27451a54ab38bd483342e56708010eee82cd42e6a080cbe59c21542a695cb3852d82f2ce2654cb390d88296ae967153b059d87a2c17160a5b0be59c4cad1670a071f5687eec3ace2a20b059c34ac2ad65bd2bf99c8a1cba655f33a79982522de671f83260653cce13460bdb041d8222c2b161fcb0b2d8b5e2d6671f050ae252cce129233331b1c829a44a120c30be99c247462e55d3385569b4ce15065e74a699c2f6c3fb6083b044587a2c2b161fcb0ee58596ce2674af50aee544cedd8a4af4b099c2a0c450e6614bf19c5c74a5e15e33855c9a9942d714e338f85883e2ec6708010fe5830ac8066088b0f45826c41396168b107c8f6c2c46709490b7587bac11160a8b0f8587f2c2b966032b219c25242bd60beb044587a2c3e161fcb0ee5980ce41f23df8a019c7f2c1856088b0f458272c2d1620f90ac459f4e41f23f66a3e9c56c43d117bd385588dfcab7a7218b0fc25af4e2b76096713595cf4e1002169910c58981a87a7080104a48234c3c76093b0a9d8222c15161e8b0fe58592c2e960beb052d8d1042bba166905348267413aa56790fe882854cda716410bc851b4e100209490eee8220416221711059e8b71c3fa142d3844282e12f9a7080104a4877742c6617e90ff482064183217970ebb832bc3b5e09cf043782f3c18ca1d9d37298577410b60c5b0f2d8222c15160b8b0fe587eac2e76156b0ff587724c2a615550f0a82accaaa61f6316855554e2c6609130f7982be43b9e0855056c8a34c63422772b0a9c58cc13aa15850fca9714adca709490b19855743b921fcb0b158222c1716096b0af5832ecd8a609d50ac285fccb8a71d6305595b14e3c2a344ca629c222c3d160a5b1c375914e3f96088b05258752c10b60c310aee85e44173a344ca029cd00411160a4b0ea58216c186215dd300882574736a1790adc9d7a14df896b93840082524126e1697053b82cdc3e6e1fb7065b826dc3cee294106328220c12b61d5b05ad8ded411161e8b05c58272c18561d8b0b74826242b121eb1055887a0411e21dc8ad49c26fc1106163ea549dd1f4b92572938add8751c2d8e2c3aa149c83e4b8297c93844c89182b92773bd15e9979d42bd6088b0f858d8e42d6d78938b749210ab1272a2119308cdca9127752523b65c24e3f0626b30baf8259c2ace1d670bb382ab42b760bbb0fdd859ec130e17470ee387e9c3fce0c97048b829ec5ec25513068f85adc120a7142aa89de44c13321f38a289c317415e57913856e859642e720ad90af782814d8260bd5041a85adc11c228a104e19284c8a8a0b45049287f4c2ada089ca509c78cc2da609e306398242c4cce165d0aee5b04e2e2a1e330a9a82954184a0c7304f182d12b0270c0105ee94ef48306175f05569bc8c2cb209d90aec82b642bde0a05357193b8c2c9e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba50432823dc13ee16f70b829bccad10f08892c8385b54133a69fb0445856743c96173b33fd85f6c3fb6083b061d82a2c3d16158b05c58592c1096165b046585e442bba3573049b87f4418621ed10af0830e45ced5907849b877742c661ee904ce9a7ec11161e4b04d58256c2e761eb90ace82acccff617db0fed820ec18760a8b0f458562c1716164b0ab587bac109617eb0b2d8232c2f2215dd0fe8830c46ae617f30f688578413aa2e7717a882c5410720b3d067182e12cff71ddd0ed18568c50ce0c5b15c382a2c10fa1fbd3fca50fee100209493cbd858c41a621601068082d24119276fb2cfdc7ba4126d69fb8ace95bea93f716330ef987bcc3dd961fb8eee8768c2b463165297a90684184576fb84ce92beaadf71ddd0acd85b6c17b61da335bd8230a95f709373700903ec10b60c5b0b2d9bbac11160a8b0ac58792c2e76164b0fa5820ec2f221da30ad187f44a5ea1ed0a07dc77742bba7da10ace825742e76088b0acd82f6c3b4630c735bdc7ef410fa0a6cb9bdc79943d1209cb0ee585f2c11161e8b05c58256c2e761fdb059d8e162f2f74a7b04ce925ead2f71e652bfa525eec2f616e90f74874dac2f7467b3b3d8753cbcf72dd90ece8cf64785d767b98e78821477167524a33dc74dc3b6e2dd9353ddbb14639d4a7b8444924ec11d21ee90baa833542daa2f31110687f2c10560c2b0b158270c11160a8b0f4582e2c3f16096b0f0d85b6c17b61e3b0b9582dac2d161d5b065d8768c70b252f50f3b85b94cb767ceb0b82936ec2cee0c772add536ee17422b411bda556eef3761db6b2ddc7774504e1632bcddc20043bba2b41309982674f9d62d8b045b9376cb27616490f2487dc411625cbb13598eacc130e20930add8244c13764d25055b9d86c3f895cbb84008777412ce15670eb385d9c2b760bbb0fdd859ec3b8e15fb0aa38325c122e0a7b17b093494b1620ab7065b94cec3e1217c10b70825043f0a159d12fc54cee2a921e330b2a855a416d21535040282a542cb20c730fe28244c1215593b8efd9af4cb6c9493ba89d82e8497e9513ba0cd821fc14fe683b05b7979d4410a085b044587c2c6c7245eabd1dc78cc3cf217790a9a856e43d862dccb11dc821484771ddd0b198216c2cb6088b0ac58256c2e76083b0ed18a09c2b45683b867285c1480762d7316c59ff6a80774fdb3fedc59fc2b3a099d23fa53f6e3bba163316c59b804410a226f042d9bbac3b4615a3044585cecdbb638ef0aa1898c2dbb779db0edf5376e6fb626b32db285924d2b61e48bcedc5524177e635b13598259c3ace17670add87eec2cf61dfb0ee38245c14f620851137962c45ec24d25042d8796c2b46089f042f8222c17165eeb0ad287f2c3c560a1b05cd85cec3fd61fef206d878a417521d9d18205036e12921ddd0b19824a4192a1dc90a9a856542aba09d50f0a8ae1c156617dd0f798fbbac6b763292db2859243c9220852f7587fbc82b63ab32d0d8561c177616fab4adc30042a92080905048b3d45db5415b860087fbc756609870ac382e1c412615bb05dd831ec122609bb04fd8251c12ce16170b7d8291c3bce0c1726928bd841466679b37cd826043f623d330f8482ea42caa20851ef78216c2de62bd4b7cdc5dc4192a177911378ed32cf370c0105ee856643b320c410bb8826f43c2616d90550824a43efa15930f11829cc100a20851a2687a5410b6088b0fe5878ac14360b9b17f75066e10021ddd34f582674410a085b062d8596c3cb66eeb13338222c1516158b05c587c2c3c961fcb0f1582cac3ad6095b0b9d855ac10761feb3a928768c2b461e4304e194bd4b3ea1f37067285c142cee08b7063b82edc3cee2d8b16b99286cc6525b651d59832dc2c921e4904c382e1c41261f710458856ec18f6091304dd8585c182e4d2517b0828cc156e1e630ad29986c756a761b8610857f43eb1661b8eee87e1418fa60b2ad0dc294418a21770a50dc9acc130609670ab385d9c2b760bbb0b3d82bec3bf60c470aa3829ec2c921e492692962c43ee20ab7065b856949fd633810628977aa9fd70c0104a4856642e723e610bb885f04154209290b68820143b921e950aae879a2bbd716330bbc8305413aa159505f98d1928bd769eb0edb5e7ae18025aeb05ee5a7aefe661f0b0b459842c11161e8b042d8a57abdd7159d37955bbae10b6165b04458562c12b6173b041d8c592b5d7097d3575c570414b14aeb8f779cbae410a226f1277907d285d76e0116e85f3ae11d21ee90baa833542daa2f310fe5820ac1856162b044582a2c3d160b8b0455825ac2db60bdb0f1d82dac2d161d5b065d949ac2c0615a30ed198dac174257ab0f9b58dae3bba1677063b87cdcaf5622870edb8e1643cee16e517c08259c3ace17670add87eec2cf61dfb0503829ec9a4a16492c5882adc3ee20cb7303582cf43dfa15fd0fe25c9aec4d61632a935df1ac3e6d626b9483859cc15a57c6b96e88768c526257ab05d0831dc70b216770f3b85b94a5e20cb73035856741185606b8400877743f7a0c7d1a0587e1417621e80abd5c77742a72304715f85eeae185633bb16e85aeae2b760c7b060b94652a75715e312e158eae129229410f0182c0cafa20b5d0eae877243f3a3bbaa2d5c7f2c1856162b044587a2c17160bdb0ead832ec52823164af55c780c160615dd04ae8eeeaad571ddd0b198216c2cb6088b0ac58256c2e762e77041d82acc2dfa1fc322fc82cf299576ec523b65d2ae41f25e74aa55c2e942eb21fc4a255c7f0415a178ab8ba582f2ceae568ab8b1987f2c2c56088b05c582f6c19765b2aaf95c89bc3b456f2b8b198216c2cb6088b0ac585cec10765b2baf2582acad657163f047097fcae6570c0104dd875ec5815432b8f1987f1c104e15bb05dd8585caa5717170579831ca8a57085b052d8596c11161e8b0ac587c2c3b961f4b19ec9d5cabc570ab33715d27842e754e2b84a4858cc9d6633d90f8585a2c11161e8b0af58216c185608bb0aee930ac1566175d1678530ae129216330fce8971ac85708010eee85a042fd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1ab2dbc25242c66095d057685bb412261ef30b49857cc3ee25e5d0bcf823642f521ef93d5982fbacd6f0af10b7651ade2bd61feb044582e2c3cb6386eb95bdacac136d52b78ece8a4e2c56f15c11ce850ade3dd2278cbe5bc58cc3f96162b044582e2c2bd60cbb1ed99e2de3b2a0ab2ac5bd9cdc129168b784a4858cc52de1da30ad19acdc2e8617c3055985cec1116085b339bc57743b3a33d0bd9bc57742b3a3572b59bc768c2e863352b99bc26547b65533791378829ac66f44ab040050cdeb7ae623b23f3574de3b3e1e5f050a882caea6f1da30ea18768c2b4617430be18770c77754937860487fc4d9e9513790428d26484767da6bf1bcda842b455e37840087a0447421ee0bb1bc77742c660b3d1ddd9425412b55a378fe0879a2d46f1f0b0b458762c11161e8b05c59789af86f09670bc38300417ba0ab9296285ae2c86f17910618510de14961d4b3ce3560de3e16168b0ec58222c3d160b8b05ed822ec16b66fd78ed1996ec2b4577d7ad3a9ef5c847638ef2d055ef5ed7ae5bd79a4c88212d7af5e7b0b9b854dca7af6dd70f179775c8fce154eaeebd79ec2b6d6dd7a2eb8215ccbae5e7b0f4b5975e8fce0b96a2ebc20043bba64d7051a85c14b9ae7ea70bf487fa4185e0aaf04d782ebc139e16393b62979d419c216650ed287e94171e0d2f043787f3ccfce0bceae6bc7cdc166e54d723f3874daa9af2dd93a555935e3bba7a1732cb9005c2fba15bd3acb9a5ecbcf60bad14b78b7643b4615a3353d8790c128609c3063b9765cfb2e1fd9104287adc872e0877042d9bcac111609db061185bccefea620b27cb859dcacae1db6a4abc2524134a0ae50bb28559413aa1e5f0ecf858544f261dc8ab2bc30043c6617b705db879dc958a08b70f568a3f447de1ed9057a8261c2b0e17870add82eec2cf609bb0f9382b9c2c2e17170b138280c5ec20c73044687b4c152a6a80a7cbd0fecd72e17b705db92b14116e1ead3df85ae5e17ba1e330b3187ffc958a2f12a1cbc2e84d7e97d97ba5587cdabb2f6eeb1d7c5b65e10b6240b22955d65efd4e1d36aacbc2f6c842d65978400877742fd21fe9061782abc135e0c3d05c79db149e2e09ceaf4bc82141292085b062d8296c2cb61e5b044582a2c3d16158b05c58792c3f961fab0eb58286c1736173b055d8592c2f56156b0f758212c3b960d1b066d854ec3e96083b0ff59972c6e2e642aa78bcee1c1292085b062d8296c2cb61e5b044582a2c3d16158b05c58792c3f961fab0eb58286c1736173b055d8592c2f56156b0f758212c3b960d1b066d854ec3e96083b0ff5990ac166e65cb0ea49185e14d279c6bd0bc7774111247e7061e9885ae42f158b041d893bac42f296f210bc768c2b466417360bc58cc12661df315c385772c82f163304b98c31af02f296f10428768cafce2b86b80bc25243b920b513ce35005e44de1da32bf38ae1c618e095d0aee55f9e12e61632b3f3c5c74b1a947e7bed39afd417425de704d285b94afea226f0ad19469c3ced5de794b78768c2b461e4304e19cbaca34e65f534f58821410b66eeb044587f2c12b6173b297a854dc2e6e15b70f4b87cdc2e0a1e770b3b821dc3d6e0c7705db825242a922d8b349385edc116e65670add826ec3af609670b0b89acc5ec22cf30ac38761c17761fbb04838291c2f8e22f1060082944192a24d10bbc854d413f21df90ecc856646f9a28fd0620831743bea1da10ec4876a2cacf15490f198261c3b8e0b171d5989acc13a61dd305e98559c3ace0bbb0fdd8325c122e72670a9a859543caa1e292289831cae4cf15490f1985754192a0a950f14831cc3eba090aba33c55242e2a09992dd385de414a20c510f1482f442caa77a70add8261c3b8e16b905e9854d2ef4f0c0104dd8251c188216d9040256e9e188e0a470add82eec12ce1587135985ae2fb4f65a726d39169adb4f1e250ea25369e52de15a328d387a5acb4f7ea70a9b5169ed34e61a73f53821dad34f296f0ad187adca34f767b37635869e9d4e15b73f53ca5bcecf66ec70ad153a9e18020bdd24e3828642c321e190f979749c854e09a50b7295fd418dd42a78b9b9c29c2b9e6ca7af3a8d8e43e16168b044587a2c10b60bdb045d8a19c2b4570a78b8287ce4130e158705c3856ec17760c7b040385bec148e17fb16b987924175a296f0ed18790c12f22c310b8a9686aba4f0ba12f3a8573c3c220b2f3b3d85cda8a4f0c410adc831443cf1692796c58b5ca924f0bdd0f198310c148616430f599d09abc4f0bdb045d82d6c62c976278ea587d2c1196088b0ac582e2c2e76165b061d9aa52a44f098705c3856ec18f609bb040385fec9ea9742784bf8f1ec2efd6427860082f7413760967057383104137a2a210afa8776414057fc78f258252c11160a8b042d82f6c3e766a94a3e3c20043fa20c310fe087b42978f09490ee49e71c66be09510fac9571c13aa1fc5216982c52ab8f1f552ce39a71c2f0979c7b1c382002b38f1f051de95a71e2b4a0884a4e3c2eb4f2f60bf514b78568ce5d66ac73763c58cc2b3a1d9d37158a19c15660bf3322356b1e12a26d86b563c31dcf98e1da30ad1856743b3a5cc6be63c5b943ced5cc7b715825243bba163305598a19c2f861df30f798570c17e6085b062d8796c570e088b054582e2c18fa1fbd0f8587f2c3c560a6b050d82e6c2ad61eeb0ff587724e28e09d5058a9551c170a3cef04425551e10020bb1189787a02f28f0bdb041d8222c2b162066b8a3c58cc3b4615a31433877cc3de6085b052d8222c3d161fcb0f1582e6c109609490ece9ffd43b92312f0ef087e943b4a1e770b3b82adcb1aa0cb6b223c25243bba1633042d8596cddd62b8704458562c2fba1f0b0fe5878ac14360b9b149c87d2c10761dc90ad18cd7c3de615ed1897823d2c70f1fd13369820c2fb0f0ba50ad285ec2db0f08010f4085b443c821d4106185161e100209490b18878c412620d31044785a3c2c020d0105a482324d10e09770b749cdec133a158f34fd8222c2b3a173b33fd87f6c3d161dcb0f448269414ca) (ReplayFast.packedGroup 6 0x173b055d8596c156649fb278f9f682de3f7ea10eee53c7e2eaa1edd0ff955c7e12ba1ff2b38fd1f9c2a9e178f0abb9b75ad63f1ee90b4b52c7e3de61efd1ddd54c7e3bba16330eb185d8c9b655d1f8b19824cc3be62b20ba8fc2004129216310f1887a2412ed591f84a4858cc175a169d288fdd87c3dd21ed50b4b85adc126e45aea70fc8f541001761f84a4858cca9de1ee504f2857943bca0be50eab85d5c3bee17f705178557c3dbe15df0bef85d2419920b330f999c07c2c9e647d24215c07ebfde7def05d0991f4ffdf156d374e57fbe134a0ce50fb2875943cde0d1f05cf87814bcea7c9310308af4c107215eb044589582fbdf099d0f4e8237cc8fa45ef0f3785994c73945ef8fec967baf3df0cc52317567be9dde156d31ce9ba742f4a0c6505cf8347c2e0a53dd3a9e53bbe2ebe6cef0445857ac17b609d50ad18768c2f4a1e4305cf85c148c5e7cef8ab694f74f6d96cef8f85855b4ecba6e9caa77c200412925b6f0b18878c41a627b6f04ce9cdbcc1df7acf3bb7503be3c661e172a9557dbe164608a704f398512eedf0bdb34fd8568cbb422866bdb7c2414126d5b6fa1b798dbcda5e1696b9b7c596ce42e41f4b1b7c24142d2d436f8ace8a5bc133a716f042d8316c14b641f5044582a2c3d160ad504ad929bae2df15dd0ece911bc527208bb044587a2c2db61e3b0ead989bce5d5466f85ee878cc3e7a1db32493529be2e761edb0a9d9aebac4df1ddd0b0282b5415a676b305b182cf411861efd0b51511be2c660ab304f9877cc2b460ad50669878ec111652b6bfd7c5cec1976088b05c58216c2c5658b6b3d7c558c156547af8615822ecdf315baf84829d9ead75f16333b5982b4c2ac60b633c8582acafb5f27470569576be3c76153b044587a2c3f960a5b2c5b516be19d20ae90b6a9c8bad35f1fa53c7a526be13961dcb044587a2c12b6173b0fed9bf5add5f179123e353abe129246170ee455abe11865175186387b6c2b867e36b557c77742c6640af0aee8f01cd15e088b05ed878ec3b4615a3066982b4c2ce61efd0fde9b252d15f16330b9d82acc3ce627d11277502be2c66085b0b2d993141116158b0b9d820ec9e89472fa5978320c63c61f6f370052cbe6c826e0104ce9d8bc2cca0a57047b92baada5f612f04ce9a4bce5d5552f840082be42df21e21046c564be838a0800b497c200412920b110b8887f42c25f1d4b0fa59f8be1116158b0b9d8596cfb41762f94a09e73cc79e7da0a317c25242c661de505f2877dc8f9d722f84a48fbec3b91622f8b6a8bcc411a65c2f995087f2ad85f08012217829b43f6a169112da510be100217b10b48879041861482f8600879245c0a1dfb0bfd829d42b760c7b04dd8289c188216f5054651f3e2e920cc9059987cccb0261e6eb9e7c5994c58953cfb4e78bcc2c79f173b045d8222c3d161e3b0ead88482eb9f159d0ece9973e15661f950ee45e73e10b65d9d052d5a73e3f960c2b0b158222c3d160b8b05ed8756c19767b0ea767c2bd4151976cf860088d8417b966cf8aec8280a8d9f6da7065c5eb3e1116173b3ed05ab3e155a7678a567c25242c6609950f2c9cc3cee9e088b0f8587eac14d61d6b0b9d9983c3e0a7a0f055587a2c17d609d5048a834543b920ab30bd487f0c3df1774f8455857ac17b66b0f0b1c5ed3e2c6615f1308887f12969f0c0105ee878cc2e2a15353d1d8216418b20c4104de877d4dc9e464f043882a142e8a084904f18774c3da61ea106398782c14056e4f8aa4878a4c41e16550f618f0ea8c9f1e33064a854d410aa0a550adc831cc3d8624d0a127cc1f4ea6d7c4f84a4827542c2a1e150ee48a4e43cd1644f8ad89de3a889f0923123d5e13e180215490f19859543caa1e290639831743d860af30ed485b8cd5d5778f84a487724c86662330578855743d1209cb0ace8222c9c66588ea1c7c25243b920ab10b0a9c63ccd1e1f19044c8c54412723a9104558765457a9718f8b19883e43e16168b044587a2c2bd608bb04ea87e74f16d668f8a9c832ac155616ab054587a2c2b16156b05f582f2caa8a0984ae47c7f2c1856088b0f45822ac2d162e53107c953d2b11f08010b19824e42a72098904e58222c3e161e2b0b9d82acc3f2a09d50f348cecc4f157b0f86569c03c44196b0f84ea83454ea1d730f8f2c9243aa61f08ab0b558222c2b161f0b0fe582f2ccfa5750f8b8c85ee459621ea2a287dd3dc161208a4ac87c24e4c66e0cf8a487c7f2c10560c2b044582a2c3d1608ab05b585a2c2cd61f053d075983e14d61d6b35995e83e10020939104585714450e08212f1b5883e2a921e3304038585c518e1e28a607c32c43b91740f84ca879646461640f8ead87a2c185608bb37fb5a03e8dee1632a407c25747f29700fb2dd8768aa01f2dd10532916cc16b65ff79528883e2dfef09490b1998164afa157f78aee82574c3f547f784a49bb143e16168b30858222c3d16085b0615822ec727271850ee4537de15aa0a650ab7879bc15de09cf0fb782dbc155a77d7055682a0c3cde0aef04e787dbcc8b14ef7855682b848d6556f7863f82ab4812946f7a11d8829c2bba0bdb04ae88152e5ef085b052d8222c3d161f0b04ad8346c99554cf7b87b828cae9ef08530652553de2c660beb0eb982752f1ef1e650f3b563de50e61632b47bdaddc2dd27f76b87bc7b8ca75550f7846d8a5dc19b540f78f798268afeef2085042d8222c17366776bbbbcd004aeef155d335b59dde2b3a1d9d1a008a4e4cd6d6b7784a78b2ccc6ee1ee904db58ddedaee5d7704df5f5de82420948aebbd9c8441096d778ea985c74c652171f3a3b855bc3c0a1fa504a4858cc8d6e2085042d8316c2cb6088b05458562c1736173b0b2587d2c133a1d9d0ace8d0041566344d0fca85bb4136e09d50bd482854f38d74778fec85a0c19b644778f458296c410958778b1982fd415065a930ab782b94856e6db72edb9cadc410a085b052d8222c3d1616cb059587eac1736173b068d9cacccb6e3be4bedbc78749bb55db78482826dadb6f0ba139598786c98a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde410f728779417ca17570bfb828bc2abe1edf0aef85f7c2e920cc9059987ccd91821ddd0b5b9d4943e161d8b044582e2c17b60b5b0ed182cf43aea320b60608237b91830889242182994174a4df7061f82e7c2e0abe40e060c77743c66164f0b5b83384ea4a08610f3787c2c19161d8b044582a2c17161d4b0af58786c10b616db05ed8252c3d96179b05ad8e7e43b4615a30b8282cf43d3a0adf0f218230c138609fd05e187df4e2ba0bad380f87fd42bde47c705f89f3bc187e16b506488f6cc1a3e91410b6c877446f9a6e79055c85acc13c608950ac382eec81dd914186009db3c790216b9062088ccc2b0dbe41b8499e7bbbc8308010eee858cd8f023b051a4c8577452de1da30ad18829c12e61df31a93827f4833e0ab30ffa85cec2a82088b0f408208418da17ad3bb7649061292163346208c73b84831ddd0beeb2104952a36410aee825242c663b4f4620c7b943bca0be50bab85fdc145e155f0f6f8577c2fbe1749066482ccc3e660bad3ff7721062c660ba16fc087b9413bebf813e2f8829c84763c8d1746896337f031d432f9577e072f021d430ed182f6c11161f0b1b209d97452ddd7818aaf889bb2f0387810aaf85cfd8f0353373e2f61e07a7020bdb041d8222c2b161f0b0b2d8d9042bba765d30059f17ba7031ddd0ed18568c6d1a1e4304a1821f56b02ed811b209f17bdb0317f7051787b7d2b020ce10b5b6d6062eae0bd73e2f65606100209490b198d904f8be1de505f28577c2fbe1749066487ccc3cde08df0b829d9743e16088b06658786c10b61ff50aee87a74175a7cef0eb69e7bcd3f60b9f0f209f61bad0309490b199647c2d3a09490b19bf20413ca15e50eab877dce77a16b70482827542bd60beb044587a2c3e16095b068d9224bf9031ddd299f83014140a16050f02824143daa0b55046aa28042fba15bd0f5b87cdc17bafa0104449cb242e6e15370f4b856dc10ee16970f3b831dc2cee0937045b9a49c44de87011869826ec14f615bb0b3d8261c2ece09bd135987b64117215b504cca8404196d87018400858cc2b6a6e011042a840410b60c5b052d832dc11160a8b0f45826643e160b2b0535875ac2e760abb0ecd8346c8eda1f050ace87fd415660a210b798257477421f590f20bc4042d461ef30ee282adc10aa0ad91ef787ce3e2031ddd045187ef43fe61f6d05366840610026e0110428338c10b60c5b052d8222c15161e8b0f85855ac1a36476d0ffa82884774209410f2087e13f40309370b4b874dce5ee47f70aee82574f0fd8a018b199c1fc12660a730f5b85a5c173aac0105d0991fc9efe1f370a9b87a5c96fdac01ca00b50043e6e1e970a9ba1003a80347f727bf6500614621597047b963fd08031d373964824dc10020c010eee856dc3cee1737063b859dc176e08b7370088214167a085b052d923fca3fe1f7d0eba8222c3d160cb70535875ac1a3609990f8287fd4790216b50aa08ee842f8208210610831042b8a0c51063882adc17820ad913a6825eaa3ff08010eee8216c18b60a5b247f8222c15161e8b0f85829ac3ad6095b0695855ac1a360b3d39e9875d43fea1541047187a042b0a08210610822143d261fc4ac7fd3dfc126e47f6a47fc777410b60a5b044587a2c12b60d1b1d8082cf29eff08893c3f9d47ca8220bcb0eba8562c16360c0ca5bfc55243c6615b7043b879dc2e6e0c770b3b824dc116e4ac50e9b85edc5b1669271869826ec3b7617bb0add82eec3f761dc70b838551c192e091717b0831cc3caa09230a9a83254e4ce1e29050582e4c17520bd10fb482adc3ee27265299d591fe73f2157526595e1fee5ee32770aee8e4e471ed707fa3df85a5c126e1ddd101385774afa20a5b059e87a2c3aea260ca3dfda2fcc77e0bdb041d8222c2b16165b20af58efe10021ddd0b199f2fc77760ab3186385cec11760cbb0b518222c3d160b8b04fe87e2c13961e1b042d85a2c2c5616970ffa830342bba15410ece9cafcea3e51330e9b5cafe100208890b708340468997cbfaa5f8222c10b616db2e8f85772a97f1ddd04ad82aec167a15c32b8f5a2fe2c66553f3b9f85a8c118630c70f6d827cc15160c5b0aee5dcfe2c660bdb041d8222c2b16173b0b2d82acc13e615dca99fdd77cc4be080104a4930fc2c620d312cfd914faaa7f1ddd258f858ca8a7f1ddd0b199a8fc3b4615a3105387bcc3dfa763f04a185d0c167a30612acb5d8fe2c660ab31ddd85cec3a86088b2b7d5a8fe2c660bdb041d8222c2b16173b0b2d8577413e63be4a61fd5f7c907e0bdb041d8222c2b163f171f7b8e342907f1ddd0ed18568c414e1efd3e2f8d2643a8617433b1b85772afbf1ddd0b19833a45e62220d0615858ac3de61efd0f4582e2c669a1d5b065d8a1e43b4575df8eee82eb498be595f0ada9897c133a4a5f3aaf82e84dabe1da30ad18790c12861fbd0ea1831f41386435f0a9b87adc3d2e08770400856dc3cee1737063b859dc176e17b7392f90fec11d216e9066a8bcc43a6e1fcb06159a2ac2dca088b0f45822dc12d61e1b0b45984cc1a0a1ff50f9b828845b161e813a33879043f0a0cb6a1afdbbac66a62f312c5b5b57e17b66a5f14b75d57e4cce0a0d0f0d8222c3f965a5eacafc5674133a7a5f3b2f9057aa2bf1ee930afd84bcd25d415f8eee858cc12b6173b055d96e7aecbf088b05ed8768c3b7256aebd2fcd264570d5a5f979888212d4bf240b17985297e3dd25baeb92fd69d4a7ad525f8fe282212c4bf6b1f212fd84bcd8bd7c5fad3a9df5cce3d6c5fb49785a5a98bf080104a4858c43c620d31354f85674c0bd685f8eee82e6c12b6242104f65817e3bba163321cf82f6c1076088b0ac58256c2e760abb0b2d96e7e167a0ab30ae1825742bba17550ff950e7e2c6615a322cf8eeec15661f3b054585e6cde3d459f8eee858cc3be615c3059e8556c1516179b0f765067e3bba16330f0d8346c11161e8b04ad85cec3fb60b3d217a82acad53f159d0b199927c3b4615a31b468750cd3f6088b05cd85cec93f60ab2b24fc58cc17b6083b04458562c1736) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfd04c9621462c66085b052d8222c3d160a1b05cd85cec3b960ab30b44825742dda2b5f2c976be463b7209374bc8b6e456f2339f90f2ea92432f2356fb207d8222c2cb6173b0ac5820eccff5db91e9c88216c18b656ab044582a2c3c96164b375774e462bba7da104ae85cec3e76088b05458272c886e3ddd04a58586c2f36163b3a8f87b44178608f505d288e1b4b230ba11b1985a2413961dcb044587a2c2e760a5b3ed0726463cca15893557ac6464fa609cae8c8fba45c3219191a1279f17bc3235bd73e2f686463f8e16270add859ec137609670bc38b3cbdd238c1104448784569218e9184a48216c2cb61e5b04458562c17161e4b0fe587d2c3fd63db30aca826543b92099123e362a46a44e212b26ba859245ec20c09414887755ec418291a9de82ae42bb26062ee48c77ec2ff615bb063d826ec12ce0b8716796d247e1221e5d0ace8821549231ddd042d8e1cc111617230ede87c6c3d1a3eb4d448c5e14d38e1f84c448c56943f89f091b6afa484446be2941418885c14410a085b062d8222c15161e4b0fe5878ac173609db0b9d82aec3db609490eee858cc3b3a159d0ee48a4e4156656ab2f8087e54fd2268b30ede8b5cc13463aff0f3ba7b84b2762aa0c188c25243bba16335d08b984410b60c5b052d8596c3cb6088b054587a2c2b160b8b0f858792c3f960b2b0535875ac1576164b0ab587bac3db60ceb0fa587fac3b3a1dc9380b93abcf38e095106349b61c2b3a0ab32f809fa443b7a17bd05de903dc978de6118aee8a19c3b3a159d11468f7737423173b065d8222c17160a4b0ea58216c2c5615dd0ece93abb24236e2b10428216c18b629f9044582a2c86521fcb04ad82aec2f56bde0c608e77850821f4118ead95f443d1647aeca08c58cc156617c30fca92513082309490eee858cc410a6e01042d8316c14b6294136af91adcec22612f044582a2c3d1643290f858792c3f960b2b0535875ac2e760abb0b25855ac3dd61edb0675af7843a6e6b417ef085674156656ab2f8085f743b7a17bd05de97ccc17e61ef30ece87724978e5ac73ce37f7863b3af2e0def0d75c4eea25250cef0c777452dedae15b7088214dc02085b04458792c3f961e2b05cd8276c2e760abb32e58557415e2b1e115af8aa4c3b7a245ed8f0c77742aba0af115af8aa4c3b7a5f334f709f8042b3a56aacf70c58cc18460bf30f79879a4625e16d0db70ca50446be159d14fc97aab4dc315eb0ff58222c17161e5b1c0276b86db2e2084cd70c7f1c2c4e15bb0b3d826ecf86df2e184a48216c2cb6088b0ac587f2c3e961dc90ba88d70b79c31fc70513856ec18f61617060b8bd8499edf4e184a4823a419d20ae90b7487ba42eaa0cd50b6a89ed506c209370ee487f2c10560c2b0b158222c15161e8b05c5825ac2db60bdb05b5859ac3ab60cbb14a0874dc133a4a01306485c143bba1e772c9d879242c926a91045887dc516c27445154985ef419c61f84c5b0c77742e461dbd04618c0346ba60cfd0b7e9497b06c3093704a487724a79e220d0fe5820ac1856162b1d988270c11160a8b0f4582e2c2e0a0bdb0f1d82dac3ab60cbb0ed18c594a5ea68b30e9b9c9ac75fe1e773edb964ec2f6e08b705db859243d5a3ab30fb88261c3b0e17872913856ec3f76167b055b827ec128e1617044b85f1c2c4e2f61299d82a342dea1f08c530c580c3f06e4612c8fad18324c31fcb0615858ac11161e8b05c582f6c3ab60cbb37eb7b186133217150f9c82b6413b24526da30c7b3c2b1e16e93beb791861112591f0ac7ae185f0c31ee90f3b6e186410a5a7504ce8d264ce3da861ae178bcc390c309490b1987b9413ca15e50ef282f942eae1df70417828bc12be15df05ef85f7c2e920cc9059987ccc2d6e1ee90b56a34855a420ba17e90830fdb5420bf50f089624c66e6164f04dd876ec2f760a7b3e99856ec17761fbb0b3d8261c3ece08a70b738245c2ece7fef23019d2345ec2744d068f82e7cfe620b0d0f0685c15e3420adf1cfc8216c11168ea117a9857bbe3432f530af7a3a841116099d0ea58216c2db60bdb367e820c42bba09a30f28859749d898ea18eee82f7416561fab15f085f742b7a552f04de8270c3f2666ceed50c20042ebea5c1048185c0c5aaa16031005949e43ca2095b0aad82d6c11160a8b05c58752c139615eb0f0d8566c10b60bdb051d8576c3b160c3104ea8e7e42bba1705064887a744896165d046fa82842c9e08653aac82b8deb82e3c13f42682862a9230d305c485e243f1209bb0edd85eec2b760bbb0fdd8781c188e1dc70b838281c108e091717b0aac842b4a0b9f23279b1d43c51ab218400855241a3e0ae31768b8f043c521e810fb4855442caa15eefe90de24c2c9e1e110bafbb4861106a5c0d690f70852a42175ec690c339415ca164f3c49830fb2a4385210b0187e0cb23e0c3ec290e8484187e17053cf782e7c2f4a0c9304eaa24862bd60beb044587a2c12b6153b3b59684873c42164f23019d134173e17053cf7678862e3a632929f88347c2e0aaa20fb10c7ab50c420af50fc985764151a30d113b96188618023c51303183104100e0a7514686a886f3de593b05cf859242b4a1f7104ea857ac11161d6b0ae282f142cb23b52ee10c200417eaa5c10b018220c4016170316aa830fc12b6155b05ad8794415ca088b054582e2c3a9615eb0f0d8566c10b60a3b05b58762c13aa39f90aeeb9704ea4a0adf064885c14f3de0b9f05d2856942c9e0d1f0571b8f043d0217c10b108554412421e210412857bc101a09130b5aa45043db21e231be682ae413c64e44f1e0c20043b6a1d410406875b414d9bdc184a49b80419d20ae90f7485a5c126e1dc8fae0c23842d11b5c184a48295c11ee1dc8f2e0dd4941861a5c184a4b5a04134a0ad50b6a875543eaa89c104e48572484bd89c1840082525b58216310f18834c42d921ec93407b5b05f58215a30eee9b804167a1efd342f8222c10b6776eeb60feb043b461d4304a19a7ec447667fafd60c2f6cfc5e083aed60f09046c8209490b19a49041742) (ReplayFast.packedGroup 6 0x163529de8b5cb221309490eee858cd4fe21e770fb1bc82411a61e3b049d8222c15161fcb05358256c2e760abb0ab5822141566095d0eceae82784121dc905d887e54170a7cf5054c82cf3e4131633058987c4c15663bbb058198f3b8413080104a4858cc11a61e3b044587c2c3f961e2b05cd85cec3d021dc9055987e54625da409860082f743c660add04dd8751c3e4e166705f38585c18820c85066e831cc2dea09d9055c85a942b0eb4310f2982eec18ea1ffd0ef385c5c2c261e2d052682bcbafe309874bf8c5c141571e7f18642822934fe3171d454871fc63c765cc5049d7efc63bba08d30f1d8222c12b61f5b14a085ff41679f3f1e578874ddbbe20cb70632856943cee0ab70b8e94fc51521ddf1e6f882adc2f4a484d0f3b737c743e2e2f0c6f8c7d75eda1f5f185eea97c5ade208491df091b3b4be30c0105ee831c410e20c41249b85bd413b2088d065c831d4148a09bd04529edd42acde1f18f26876a343e309870ac382e1ca44e15bb05dd831ec13761d7b0403825ec2ff62d73709875bc612ce1d670bb3856ec3f76167b0f3d877ec140e0a7b50987abc614ea0c751d3072bc6f1ee086505d2832dc156e92f1c178b8bc62e0a693cd178c300415ba94f0c178c2f74130e158705c3a33442b760bbb063d82c2c12ce0ae70b0bbcdc329e317d35b6882e4d41e20cb93b6785bd4111af0f1045282a843c120cdd2fb77c3c62a920a450692876842ba2a170d078c74e539a1c0f1a630832e301e30bdd43b88585c3c2e15bb05dd87f9c3d8ec77104de857643f260cb90652859142fa5c7718ef1bab430ee30bdd69b887f1c104e0a270add82eec18f60ae779b8c239c182eb470e9b8c300417ba1e335f38826f415ea15d90fc98223419720a750620b15c413c61645063983295aba209c7063d87b9b8ae315490be987f9c102e15bb05dd8201c2d8edc31048385c5c194a1ea505228782542e31e29062e876a4169a0af2df38c78cc18ea1de30bcc832e539a215bb04038225d54e2b9b10bbe8205c19860bbb0639aab441a4e0a6705c9b874354e308e7067382eec18f608170663ab34324e30bdd04dd876ec2f760a7b0add82eec3f76167b0fb387f9c2dce09170bb3ad1c7c8e209bd063aae6c3c8e385b10f19691c617ba1e3305d08784466e61611040889ed413761dbb0bdd821ec14f615bb05dd87eec18f6167b057d8261c188e17470ee387f1c124e09a70fb387f9c162e1ec704538799c2dce0a0704238245c168e1ea70bb3b4ec410ca0ba50f32832dd6b620ab6e9d8c5c157d6193b18445878ecf7e9a3b18b1987bc4131209cb0445829ac3ad6173b0f8282acc3b2a169305e26d6c63cee2f6135b883435736209bd42d8f57443f2655b2dcd8c78cc3bc617990be9aa6c62efa0b930661831cbe363095b0ead82d6c11161e8b05c58272c18561d8b1fb36fac62a921e335658821d58ba27d330ed6879dd0ba20ab74ce883214d726c2b16ae88576418e60a950f61821743d9a0a510f14855c418aa096d045282dcc12d21534e158c2f74137a3e610ade85b0db2621e630bbe6b2c7d1621d536a58832dcd7264f28ea58e67442e2a0999054282d1454ee1e630458bd4c563221588f458c55243cee2f610ab6b7cc4196e99d10b8a82664150a2a770eb882aa43d527a3aef98c25242a920bdd0b19878cc15ba15b10ac48272c3b96088b0f4587f2c3c56173b05f582acc2de60c73054a87b0c3d3a1d9d0579877242dc60ba90fca82bc4137a1e29066e9f13c15ea0a510f288c71c3c460b2cfa98d6fd564621e3b059d87a2c11160b8b061587c2c2f963f66ec98df4cc3ceebdd116d896fd42b1209890f1d82bc41116e3d0f098ddf754263503d0424704c617ba1e3304c38561c2b760bbb04b38585c12f616fb0523831cdf4620a75063a826f41446159332137e8c6111ab431057a8566418a26a450bbc82f04192a0b70d918c756c2a7629412dfa788c62f0eb4310b3d825c42c4ec5d16c18770c617ba1e3304b382b9c2c2e09bd6ae8831cb68630c0104c385e1c2b76167b04dd8589c188216f50446760c61802cfd104c38561c2f0e15bb05dd859ec13760aa704bd8569c11ce16270ed6825b42efa088d0ba685bd4d821cfd186009a4f419721fd504ec823142e8e0cc70563856ec18f6167b04dd82a9c2af60ce70ed3831043b5a0bc10bbe85d3412d9e3d18400825243e161fcb260787a037ba31ddd04e585f2c11160b8b04ad82cec167a1f133b597574615ea0a230aec8314c1405c5d1860e9c2130ba340a90f788a504a7c20988cce8c2f742e0a2f5304cc85c542b7208b904bc85764528de1d186008552415ba088d0b7a831043ce21ec10f14829743eba08cd7b68c28b41215b6d185ee878cc3fce17d30fc982e4c18e609170fdd8759c137aead18bccb734355a30bdd0f198585c18e60b930be98205c17761f47046285e64173290d104de7734619729cd18ba387f9d59a30b45049285f4b19a30bdd0f198261c2b76096705738585c18e60b9327228778c137a0af5051199b3b51a315950ee47234714c2f4e104cea5d4361a309d90aec8f7d321a30a2332137834617ba3ab3147e8261c170e1d7d35d577d46160a08b6cfa8c25243b927947149c829a43b46088b0fc68a5932ea3080104a4b46442c621e310698858041a020b4904648343d4b22f25171a89161c693260eec9a8c7994d55de351d32882224126ed5510ac78a50412b6088b0fc58292c3a9615e10618876e42f21d5518b1998ca4a7e216f70ace984bd22a2085b43288222c161e173b454882acc13ee095d0b498b96b22a339f93ed082c3c2e761f3b45488222c151609f70fc58292c2bd6094b0af0820c418621ed1399b85e434ca309775528ba9430ca31633042da924411161d5d14c67a9462b3abc50d528c799416061e032a087c9462b3aa2510ac7a4946b23e6e0114a0689463aa6171d3080984bd5f21bc518eeeade4510a215dd3ed0825742e761f3b044582a2c1396161b0bcd858ecea3e168905d2aa14413da0afd2c976a1463bba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f2e4f4c2a34144e25c3063d8278c16163392f0f4c22ddbea22052e0f4c79dc2adafae8ff74f2c24111a1fc70b13856ec2cf616870bc38e743edd316330b898224c15663bbb045d82d8c3d16b230fd74c324c175aa9696bb485c1413320c0105ee85ae4130e15bb04b3826f418eab43104c082f7415ba09fb040385a1c3a8e096705f38225c73a20a8504de8554c2b0e0b870bc382eec18f6167b0fa38349c14ce17fb04338589c111a168d064e831c45ae61d450fa282124186a15d5044a87c54d1ea157d0f84829751be21f4cebb4c2f742e7a0af504cc85c142d7209870bc3856ec2cf68b690b13829d411198b698600826ec100e1d47062082a143bb20cb90ac382e1dcc520bbb063d8b5cc3e8e1de70bfdb95a43a8a1f45044a8284bcad3154904588dfcc3a6e58b10ec4821c4e65615d10f146a5a62f96bdd105c582c0c16760cd2e8b4c2f7415ba0cc57ae4b3aa514d209d965849db3d25e2e2f104c382e1c2f0ea1f15a18856ec18f6167b04b38219c2c4e09bd044685a3419ea0c9d04b88304db0618a69c434a0bc451a60ab9065c82eb42c6a1e350eea87f54ed9e9271407885bd42ada09670ab38759c2b760bbb0fdd8781c3f8e1fe7058b82dec3d8e1e67050382a3545e21ed36078621a617ba1e33056ea76a42f3276cf44d4826f42dea09670ab38759c2ece15bb05dd87eec2cf61dfb0f038261c2e8e1fc70fd382c5c16f61ec705038245c14f60ab9044682a342c6a1e350eea87f5410ea1ea50452bd7c4193a0a530b22bc3c418e59da985ee82b741972098705c385e1d43e215bb063d859ec12ce08670b13826f418ea088d0b46833d4193a0c137118626a617ba0add0bcc9db3c137a16f506848302412ce15bb0fe387e9c111a0a8d043a832739d530c010aa482f7415ba173d057a857659792cf29044687f1c104e16270add82eec2cf609bb0ebd8201c2d8e1f270b3382b9db86209070bc3b5744112a0ab9065c858d43c6a1dd505cc8310591520d0905508782419ba1e290596824b418ba1ffd0652b03c4148aaf28e454c552417ba0add0ed087a94114a15d10b2987ff42c8a0a450f14833743c5a0c5d5794f87c48655cf2986008552410ea0a756e14856ec13761d7b040385b1c3e4e0aa705d38599c12ce0ae76e18831042b5ad5d1044abc4a43b4215d10f14831751a521dd52f19a87c5cc52165355e48e74b1a530bdd056e87a953f9208a50ffe833743c5a0a4d0b26a64a543e2e628cc94c2ae4197216350f1a859154451f12986008552417ba0add06848302415421e09066e878a4165a092d062e87ff4149a164d731482ae43baa9a290652798a615ba0b870bc3831ec2cf608670b13b6423345316350f1aa48a42b0e0bbb0483903bc3c8a2ed0c914c32e581e2a229852282bcc3b521f170b3d8341bb8530c010f038261c3f8e1fa7146982ae419720a8d0b1a877543faabfc90b29a7f241a12090905f683104d9ea1dbb05dd833ec3d8e08a70be883294125a0a450626859343b51bfc9856eb37c419399fc986008594c3d4a1ec704e38571c17760c7b0b3d876ec2d4e177b0f7385e9c188215ad0ed08280d5793162d040e72f2705e20ab905d6858d43c6a1dd50feaa49c501e209670ab38759c2b760bbb0fdd87f9c2dce091772387d726196ef1090e9bb75243cee15b1516487dc42de2b1c90520a27242bb21f933949b5fc313930bdd6324a0723639308010f4087c2c11161f8b04e58bfcb0393b43165248300417ba1e330620826ec3b7617bb043d829ec2b760bbb0fdd831ec2cf61fc70fb387b1c122e0b470bb385a34190a09bd1f3085ae43baa0aa50f69aa6c3459309490aa4877742c661e8904e58572c3b96088b054587a2c3f960a6b05cd8256c2e76156b05f5822141566095d0ece8772417521f9504ea830542e0a53bd4d70878a414a2b74957a48223412ea16f50af68f7d415263540d7a4c2f7418eab0d16d24826f36e931ddd0fbe82bd42bb21f93059e82a3415724e4506718574c130e15870ec382e142b760bbb0fdd824643f0e161713b98291c2f8e0bd53d1d7752617ba1d537e44bc1251c92173d057a8576510920c010aa4b3925afe215bb04dd8201c3a8e16c705739ccadb8620c41064285a95aba215d104528594c3c5215d50eea85f5418ba0ab95204821d56861ce49eb24830031c930c014424b9925ac930981053ab7e23cc930bdd7524b192618eacb0904de82765b49309670addb5fc3d493b4314124b29262dea09d9044682ae43f8e1dd50add8751c2d8ee7f0c124c300417ba0c4104dd876ec10f60a7b0add82eec18f6167b0fe387b1c2fce0b470bb382234190a09bd067a856f5e5120aa50eeabac2310931f7123e97c126139617cb044582e2c12b6173b059d8a504b7ea531f066977e2617ba0add42c4856ec3c0e09870fe387e9c2d1a088d067a82bd4193afd8948c4858cc2ace0b6705dd831ec3d8e17e705a383214154af2890f2985d8c2de62f5959187f626180215490f19857543baa0a55062a94ef42d726ae30639878a42b8209c1042e876a30b131d470b638259c17ce16170642b0625a31215d9055c877541149d18985eea4626137a1f9950c4c5c142d71c18985ee878cc15ba158705c385e1c17760c7b0b3d85c5c10ce16270b468223419ea0af5064e826f42b7af2890552857542faa0a55063985f8ca289f2898b198244c3ca616f305598eeec2e761e0349d87f22617ba163305ea858d5e61216590aec82b6413b208b76584bac25761215bb04fd8751c2d8e096705f383214137a15bd0fcc8b2c42d7215870bc382eec2cf608e70b138223412ea0cf56d8482a9412261e537df885bcc3cc60ab31ddd85df42e761e030f218222c17b61ea2dd84c261d5611db098aa4825a41611eb09da18aac267cc216b8e584c3005d5e20bdcf984c30042a920add055c8261c170e17870add831ec2cf609bb04fd8751c2d8e277304338589c190a08a504b4a642410ea0a75062085bd41a12d909864e82a3332130c015a1885a34130217ed05847c4272212) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3805149c8316c14b60a8b0f4587bac3b9645caf83cc26dc166e8078e83cc25ac2ad6088b05458316c7009807984a4858cc86def41114a067ee63e5a08ad065685ab4136e0c77059bb9ee4134ac7b8f3dcf3ae517b2fbb8e3dcc56dc2ceebf58fddcc25242c66e1b90499b4ee4194629410aad82a2c2d76fab8e9dcd4a2c3c76093b044582a2c3c961e2b05cd8256c13b60abb0f7585d6c3b3a09490eee8772452721f9504ea9f3d4167a0b6354dc85c4c3fe61fc34dcc6a6e7e412c20975cc87fcc2f6a0b150f918a54bc37316330ace82acc2e7608bb044587a2c3c761d5b79049dacb9d7315eb05f585fac11161e8b0ac58256c2e76153b041dbe363f5731d9d0ee487e542ebaf2090ff96aae6100209b10644968dc13c1b2b98437826fc187e158f04ff858dc2b7e0bff0fffb9b64134a0ce50bb2855943d9e1d9f0f2f85ba54972e4b98b56879db4973b46114b7a9b84133a159d0eee858cd5e722a930ede8268dde72088b0fe5878ac16561d6b0b9d82acc3b2a095d0f7987f0c92adef3984e5a58635e7309490eee823f58e72088b04e58f774f7a65d37759c71ce62c66173b055d82acc12ba1d953f487ace6f96e1dc8d59ce08e55fb29fd9601cb7f65c672086f701c78ce63bbaf5392d498220c3c060b03069782cf43ab61e8b0615822ed2071f539f29c834bc2c7e6acf2c8f794e610020aad4b1c85a043c5e1e0105809b57c3b468e39057485ba43dd20cd50b6a8bcc43f96088b0fc58292c17561e1b0f1d85b8482220a0d0f5a9c9ab1c735a755b1c7d8e62ae6f038db1cc2675ac731db936eb658e610021ddd0b19b7764166a1735048085c04d41642b70f0d8346c11161e8b0b9d8296c3fb615dd0ed1825cc88dd82398eee858cc127a153d05d185e8c3f4608630631822cc19660837054785afc3bfe1fdd051e834cc2e6617ff063f82ab411064015543085d4be07338ef36eb85d0c43419039b5679bfdbc073167f0556aef6380730caf0e9f85efdbbb209feefecc557d90c19fd98400832054fb1afd9840087c05afb18fd9edec858cbefb315dd0bcea7d43afb308810f6bb77642c6da7d9840082a043c1eddd90ac76ef66137eaed8edecf2f643be61ef31b688577397b3268d0b1962f663f960c2b0b158222c3d160b8b05ed878ec3ab60cbb7c6c6f7663a76f8d8eeecc2ab5da419dd98f6c8280bdbb3ded90f7485ab59db21e0f52ec8580ccad2dae10ea769766efaeb860e2eccb5cca7e20a071ab089acbb3b316551da366766410a6e012eb88216c11161e4b0fe5878ac173609db0b9d82aeccb96b1e10acea5043bdb36acf676c876dbddb3ced9197f6bb662cfeced9fb6c82ab54b81f6d990058756c3d160c2b5ee079b6617eac8d10f96822b4195a16ad049bafd6411d216e90b6a8bcc44f6a1fcb0615858ac11161e8b05c582f6c3c761d5b065dbe3643a6e0bb70bdb879dc3f067e3353f8abc6329b31e77045b87e0c2e3a20931d597e3663bba16333b598a50415a690d905598344c3de60b3d0fde87a8b21b31ddd0b198258c2ce60b3d0f7e87a8b7eb3f5990b0187e0c2f062a212c498259c2ace1d6705b385d9c2b760bbb0fdd831ec2cf61dfb04c38311c2e8e1fc70af382dec140e084705a3829ec176e17b70f3bb35642f4a1e65063282adc3a6e9659065b7356738b20cb7672c825242c66d1590e9ba5964156e63cf790482acc19a61d950f1d8222c3b3a1fcb42f4857c43b91d159f72c82c4c19a6a9690f1d8222c14d61d6b0f82b8965ecb1ee598b1998f3c1565ce598539b1965ecb30ab70b82b5967d8c20c00cb2ccb5cc9a4a77dd6b7871966198a0a850649aa5a419a61e3b0445829ac3ad61f05712c874dc56b60a1334547896610021ef142e88dfcc5fb617c50610b8f4338b317050b19a416412661e150eb182b4c3c76153b044587a2c14d60beb04eaa61642b2a3464cc2cc2adc110a3fa1048c87ce415b208b705ca8d19320b309490b19bae64192689210669878ec11161e4b0fe5878ac173609db0b9d82aec1566095d0eca82754f9ea1ff30b0a87f0c3b929b998af8a7b83d73309490eee858cc3ec663cf790482b4c15661e3b049d8257411160a8b0fe5829ac12b60abb0ab587674110aba08faccc5674176e17b75238bcfc5a2d20ab7730ca3a64196db9998400825243ec6f0490469ac8c43d1215890f1d824ec3d16082106788222c15160c2b58e48772414d6156b04a08585551218e99c28c877742c66a4990e9babc643cee1f630469878ec1276153b0e9d8222c15161e8b0ac58256c2e760abb0bc58592c17d60c4b05599387c3b2a095d1ed982754f9ea1615059eb082417220a990bda82ec41981a4998400877742c661ef14b0c8272c3b96088b0f4587f2c3c561d6b050d82e6c2e760beb05598765412ba7c4f4448857b43c420bfd047a6bc661802171d29f8920bd96320af50b7ab2c242d1a1fc70b13856ec2cf609bb0b4385e1cc56e0c40e58cc300417ba0a8d0fe38289c2c4e15bb063d859ec12ce16170bfd8305c2f0e2f610b24828cc1866e5190b9e82df48162fee8f28cc2f74137a0c034bf8614662c660913064987a4c2d261e7705598eeec2e7615bd04458272d2c321d370b8eab864151a0a2712e1831ec16160c1706196b86617ba0af50b7a826f5961228d104b3658662b6237f2f30cc2004129216330b42b07a42ada41290e9b87bc5476294190b4982acc2e761f3b045d832ec11160a8b0f4582e2c1396d9e905b5859ac2c5637f3061087c142d62a8d10ae2650670fd208890f78a8ec57bd208b7440c82bd42dea76cf65849a9142d718819860082f758fd209870bc3856ec2cf609bb04fd8251c12ce16270446829d418ea0c4104de85b643ba21e233995820142caa1708e3f4eafa42d7187e98b1ab7d44fc661d370f78af7a54761abe98bccb27a42e3a1d370f78a8ec57bd208b76fa8b87a4157216d93b676f7a61002099542f48222c1396d9e91bf9952ac144216b10fb58d13417161f9b0af6617a614d61d6b0f8282f13b3d31f8b04e5827841362) (ReplayFast.packedGroup 6 0xcf450b4ebc4943aae1df704178257c17be1e6f061f878141906166525497c497d44a086f04df85ffc2b1e16370f7787815f0c2c624df12c256c3ab60b5b044587a2c17161d4b06158762c5f8dd625af3a960dc6c71e62584a49d73c2c65c625f25cae894c81e31e2dd12ed184efae4336cd12d403cefadea258eee858cd084a093d0bd187e8c10c608370547828f415de1e050641859943ea61e3b044587f2c14360b9b179895bdc812a0bf50456820042dba5d10c212c20043bbaabc50e9e8235c101e09010b80855bc1906166560127409616a23c4cc812c58cc2e762d4d2c7b70097ef8a0ce905748bcc46802162b044582e2c3c760cbb7b827df162b3a16335de282acc2e76088b042d88215f78b16ad04db6ef161626095d2f5090e8419a5abc58400877755b8a17e90ff48273c3c0a0c830b329cf3c115616ab04458562c2e761d3b7b826b717ab8a0a570641b4014b23db5c58fb2962c3ab8b080104a4afb143c620d31047b8320c2ccaa1c4ece2c77743fb61e8b0555854ec2a72093905698334c14fa1dfd155d687162c664ba131e78ef93fd8b16e90f446fb17268aa2c4ef62c272c3b9617cb044587a2c1716095b0b9d87f6d758996c58f858762c11160b8b0f1d82d6df1b1bac5859dbe363b58b168b214966b175e8a09950f2c87ae4b21d8ac5845585aac1116158b04ad85ced7bb1a2c5c928822b42d5a1f370f028320c2cca8bd9040082524c79ef7050f1d874ec1116158b0f858792c3c560b2b05cd8276c157616ab6fa28257416261d9d0ee487e543fe67cf5189787f0c3d029b99066c8822bbe8b3be50b1967d163c0a09050f9b6bd16e81e4acee7a2c30042a921fd970a2828c416621f3104cb85ddc2fee0a0f0f8787a3c3b1ecb456eec8243b968b0bf50b8282eb58689b345848285ab49c5593458b6a87b5517b22f30e1a2f9514134a0ce50bb2855942aee1ef70afb85ba5ce0a15b10b56ae6642b3af6e8f2a2ec515528a1ef70632b6514120a1536eca2e2f645e629145403c6a516133217150ea28e34c2d71b1458b019447d228b16ad0a9b7851610020c01658283014140a09050f6a8235415aad0850f96822b4195a0aad0551856dc3cee0b3704db831dc3f6e16b7049b859dc14ee08b70edb85a5c176e17b705d6ae6143a6e0ce534598b5cd9f0a2a2104b385d9c2b76167b0f3d8261c14f6f045062085f042db21f39048c82664c79e0cb77b8287d8c3c767daf044582ec47ea1f04584a4855242b320a75062882f0418e21fb1065b878a43ec60ba905698e8643c75cf858aa482f7475669ae104c38561c2b760bbb04dd875ec160e096704bd8291c1a4e0a6776c28566414ea0c5105e0822342d1a1d890fd882bd43c5209bd6cec830b45bf5ed858600878cc1882b4310b6c877442dea1da10504831d4ae0216b304918df33730b0c010444b6214196e176504cc85c55d50a3ab34d708261c170e15bb063d826ec3af61f270433bea1414ea0c7506208a3f42db21dd10b7a876843c46e629059687fb4c84dfa85856e822342d1a0cf5064e7aa1618021e33151085e0c2b0609670eb382d9c2ece15bb0fdd831ec2cf60987062385d1c2bce084705a3829ec3e72d6590b6c8d804150a0c410f609a2a42ef21f730509762162b621f6378248ed8415a61e8963f887b157331d085853bbbc143cede0858ad8895dc6fe5c08584008252410421fc10f44879a46ecdef0584db8d904166e16b749287dc162c660cd3056982c4ccf5de705ac8f8a5043ab657d10f45830ac11767f98cd82d91654b81eb05859bb77643b6dcb058eee858cd56720bf55c02824f42a7a0ba30bd187e8c10c608b30659820dc151e16bf0eff87f742ffef8057a028222419ca622f204a8580c14eeb1050bd28297c2e0ae60529de87dfc5ae69a04d882c234c3c76093b0a9d8222c15161e8b0fe58592c15960c1b0ecd85d2c14b615dd04ce876749d5e43d33617798162f4a0c65052f8267cd27aa1f16d02c26742afd9a058aa4976bc11a617a506328297c133e53bd2bd08e7e43cba085b172d8222c3ee216cb05cd821247fa608711a8982fc3e80b0acf0b748799411a61e3b2cd98222c3e167e24fc02c5ab414edb8058400acae46c82d3f94ffcaffe5200a088157fcb40162d5a1696c802c2005bfb2e3f9054085a3d37f2e6d8dffcc5e5c3aeee3f8cffcc335c181ee3f8d7fcc25250ff209c9358fa49436ff31d970b74a4d443c060b03236985a5b0ff3dfd971fc85a3d91a29bf984d2833942eca09770b7b85ba5e092751ee9fcc5f5c111ee3f9efeca77e43dd216d51798826dc166e8bd8cefce7ee51bf1edf985ee878cc1086466ec6fcf93e593f21ddd183ea67e4107a163d617c8568c2f8616333fd78ef9333f345ab04ce98ead2321c9f98eee830f42b3a099d1cfc8316c70e60a8b0f6d876e41185fef9842d8316c14b6165b0f2d8222c15161e8b0ac582e2c3c961fcb0fd5875ac14360b9b0b9d82aec5272164b0bd5855ac3dd6084b0ee58346c19b6153b0fa587facc855c2f98400877743a6a1735045a822fc157e09010b80b6de319f3165b37958562d1fb2083b0ad1793e652de099d040087775e0f29b790e9a85cd4116a1d3d045f82afc12021701041e858f42b3adb790ed18568d3ef2ba7931909b05b3ef309490f32888154dc28fd937959a2ac2bba1d9d1f83877242cd20a6904ea821e43fa1db798b019a3db36f308010eeea01e42fd21fe9040c830643c5e09af05d78780416020c3d0f1e85cbc115e17054d3c82e3c19ca159d5d3cb65e42f4a0c650fe782f3d43e2693d0b01969d5ac71d979ed3c8580c410a085b062d8296c2cb61e5b044582a2c3d16158b05c58792c3f561d6b0f7587b6c10961f4b0ff5857848d960c312b3c8268cfe9608c3043c87b443f2a09d4dd3cd78ac2c65da79c13c858cb34f31633044487994a1ee2205537087675a0f28c7905e785d9598f282798ed18568cb4ea6dd70ba1a3f64bc965e2ae63cc580d68f18c798fb1856c41709b4798ace927843c961fcb0eb585cec1576))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b05458272c191667d2e06afbd542e3a0acf0b74829943b3ae554f7aac26758aaa40950b01960543b3a5e6572aa82b3dc52a099f65aa855742bba2e5b053bbad562cb63d8b19af72d561002344118d587f2c1056343b044582a2c7bba0a4b0ea5822ac10b615db1cfc829dc184636390618820c411f272790bc879556ec667ec51a20715563dd20a76c2aafa2543b72b05540aa85ba43dd216b76d5285a5c136ea155049b8bcc4f75653ced0aac74dc126e7ceac0aac200412928455462ab4954150216310f18834c4159286550b8e98404133a159d5e28a5e430cab6e0116e89161b74ab09770fb097c142b961dcb054587a2c2c96174b321b7495684be1ddd6e2a820f42c7afc54c12adfddc129dfc5584ceb0be4f02ddc55cd12b925338abd6255f128b74358ab171d2175944db18ab1d570efb8257c57a615eb04458256c5ba24a92c22ac29943b4a1fa55c4abd255492ae4950b27a5e541a3df055b2078b74360ab08010eee85a042fd21fe9060c85e5c3aee082f0f0082c043c7ad69573ca829943f4a0b8f05e7a5e562e3ae294f3caf1e55352a0b36e3cac2e3c2e3ae29505e7b6a54129216333097882148d6e085b062d8296c11160a8b0f4587f2c14360b9b0b9d82aec2c96156b042582aac14721ee14f4a855543c2a1615149c82acc3b9289950ff985f0c11ea15ed0bd482674f38d8995848985a4c68221fcf1095935d45ec20c330ff3856ec100e2d73369e67a561292163304ea85614130a08e30ed89973bad2b16e90f7485b545e621fcb044587e2c11562ed2ed4ac580dd5299a958fb0985cbd52b5a750b1c6aa5613961dcb044587a2c12b6173b0fed89ec3c52b63293baa8be0412ce1d670add87eec3bf60a0729946b256173e164f33f38347be92b53410ecb8555cb1aa1e56f24ad0bad70c1a49584bb85bdc13ee61012c6a6e256129e171f33f385e7bd12b1f2d0456832b42d5a1697540a85add7e2990958af582fac11161e8b04ad8b745b589bf158edc82cdc2f6e0bb7049ba605413ba1633550a874dd482a171d319487e95b42a1fc704138309c144e16270add82eec3f760c7b0b3d826ec100e1f870b0b85bec120e0c87052385c5c2f8e17fb060b8b5cc5ec2164924179b4f418661f712d0d82adc1226de15045b826543cb21fc50eb582dac2ed6088b054587a2c2bd615ab0f9d831ac13aa1eb90f0a89bd3bc2b0d05670a85754f09e7a3ae70ac30042a921e330a9a83254152a3d850f14895cc18e6098105e89113bb42b168d0546831d55c31aa158532826dca61e841516e8b6b143d160c2b04f582fac1176e62504eab9794ef1e15b12a7b98033982b09490aa5830ac125616d1112687723c82b306116e8690563a6e484d065b6105616b65ff778d86e05611161d9d52f266056123abce1190c6a0562c061d830f418be0412ce15670eb385d9c2b760bbb0fdd859ec15f61dfb04438311c3b8e1fc70af387f9c140e0847048b829ec5ec20b3762f2826dc2d6e09370e9b85ba414cabde56d6287a2c18560beb045db989413aa161529879913bfbcb159521c76f797b58a1e8b0615827ac17d608bb0edcb989413aae5e52a7b82c53cbcb0ca904a46979617367776e2f2c22242e3a2d735ae2859243c924d253cf587dc47cf609b7065b82adc2f6e0bb7049b85adc56b609dd0aa4878ccb436bae506829e8ec2baa0c95054a878a43c260c7305e885fc4b2ea0c0b163d6eb96116e15b904ca8796458621ec30f09965d412261fc50eb582dac2ed61f6b044582a2c3d160b8b0fc5822ac2b56154b0495831ac3f369ac53a7a8822c2aba312f0f7061396129216330fec82b943f0688a55752856342d3a8ba50b82825257eca09c9041b85a5c3dd2090530af6fd963bbada656430a19943dd2db65054787f74147a40950b418236c19b6088b0f4587f2c14b62b78edb2c20043bbab1655eb2b23442e6a08b50407824042e028365044498c84bc418365fb32bb293facb088b48126f59610021ddd0b40875dc187a1e3d14b7a25958bb2632905e78821414b61e8b05558336c2d066dd7345ba3a45fd4a8a910fe762597d94a1d9d6f326c5963bba171d7652bd9943aee0c3d0f1e8767444dede65a87b85a0c410afef90ed185d0c9e2df66584008777591a21735040782405394a2084c332c29dc166e09b7646876996140a09050f6a82d5415aa0937053b82cdc136e16b7045ba8644756609870ac3856ec17760ae70b0b825ec2df60a475dd285edc3cbab0650b8e857743a6e085b16ec895dc9366088b0f2587f2c3c561f1b0f46bde9360cb163310498244c410a7faf042d8222c3e360abb0f468567447e687250559857343fe5f7a58400825243cbac0850f4085674136223f32559bfb13774b1e3304e687ab5354a32197b52be693174b1e330f96822b42d5a0a770b4ba0694180a0a050bdb822dd354a0bad50c88eacc2e3a09870ac3856ec17760ae70b0b825ec2df60a477cd2e26942d661ec37d18831d451fa1e232b2b626963c660c7360988248c2d8628fd0ac982bd53bb181a5e430aca93fd4b08af0a9fb9b63bd4b1d970fa78593dd949aea5d3528755cc8fadfd8fb52c2f742e3a94d905468200d2549a6a584a4858cc2d3ada056552b0a93b54b171d0e9b66a96116e92a550c893b3b954b1ee90f6a85a5d654b09b7059bb9b63254b08b74d70b83442d19c2a5d452a9294f98ae6d904ce824fb394b3bb366527b296129e0b8f736c7329610021ddd736c822d4101e17012bbb901cb494b080104a482c442e2215d70b4b832b4c25e1fd0d452c2414133a0bb6c452c2a743bae170f055787b7c167e1eff73928233c2dd2f5255792821db3e4b77d758f09972b5e4b09056d7073c9612921fcb0f8d85a6c3b921e8d126379c96111293256692aec930e4b1f1b0f46963db764b08770b56a6c96133ab3253700ae184dabe247f41886cc972322fde1104264c963dd20876f192ed494153a1dd70b8782abc3dbe0b3f0f7f857fd268a8d24e692c241410ed8d25c928bd4962d5a0876da92c25242c66) (ReplayFast.packedGroup 6 0x1e3edcc6c55242c520cf70487aa6363f06ee8ce4c6c7fdc16be083f48c66c637c64a9251051f646363aa61eb750c6ffa3410fe818d8fdfafc33fd1b88a57746afc343f060ceef746f8c942dcad68d0adb854dc18eebf0ceb46c2f743c6616bd0b318263c2dde0a7f0b8e8bc4bb51be08d0ea985b95511adc550b77a603414fe171d0fc1820ccfd2a1fe7050b856ec2cf609bb040387fed6b8a4d250acf8597d4bb2296f10428216c1116095b0b3b82675fbc28e9141886623617ea0a8352e06a2361742ff0d2359979d414fe16030b8e909a3c11bb5250fff91cbc3fb2ff0dcc0693ec37e1b08010eeeab0358a1a0b350b9a87cd4116a09010b80858f42ade1e055286858fd161a166506418fc5c410a085b7eb2a33e3161b09bf588682e8504aa16e51aa485c7414f609b70b3d984bc410a176704188216c5f02088b1a0882e6c12267d77163f97a834a1ba3f50b1971437f21a850d85faa6c13f21b9f454c868754c8e5d990dd506b0435621adc5505b76243738aa27053f536c437a7aa09a5047285b9416caf334e086c2e85d41a0b6f52ec8580d741aaf2514b788214dc02085b04458792c3f961e2b05cd8276c2e760abb68ea6e8363f1e4b410b7291a13d41bf0552f3a6a8376a4a1eef05d0979d45ba2095b0ead82d6cafa2088b0f4582e2c3cee1d4b06158762c9665ac0d8feca57d5afeab52505d0ba035301a8079701cb23443c2209a52562acd143d9d980d85fab3b63d01b08010eee82cd42e6a08b5048085c04107a163d04dfaffd417ead5f54b1c6ffd62c7e1e1104db8253c3cca63c504a49014cd70a5838ebfac754c15cadbf505fab234533ea1e117b328253bb7eb08010eee858cddbb20b350b9a822d4120217010b1e858fd47ebd5f535058786c1a36088b0f4585cec14b61fdb0aee8768c2b461df313ea757d62c065876cafac241415aad1f50ea9ba7d533ea09b778fa876db33eb0bf542727a7d6174209b758fa82fd5e3eb64596b406c7d676ee37b4e8fac26dd24a21e76f0fac20043bba168105f485fa43fd20819060c8215c3aee17770617878bc155e09af05d78780416020c3d0f1e97b0575ebd2b504e7b75d41742c4f5043782cdc3b3aa2f50f08834bc2e0a82f4d17ac2e3c3cca6172c17ac220cb4ea226f0ed19565414b6165b0f458562c1a361f4b0edc828341862178d326b713d615ca5ec10b829d8448d6e226f0eceac3d4171e540b58daa2ad361eb30d30bf083044166e09bb0bdd856ec3f761dc705038245c5ae62f611042825243c66085b062d8596c11160a8b0ac587f2c3ad609db0b9d8592c3e961dc90618820c417521751063482d44d9ea723963da8773c2de6ba74debac934c6821dd75f1928754c15cab2b52f60bc6d4171e0b370b829d84444de692704a4855242c661e33513a8580c4d665a750ad18768de56a09670eb3856ec3f761dc705038245c5ec2ea7510428216cde56088b0ee787f2c3ad6173b0ee482acc17521f950b79878a58f6aba75863987f3c2d2a7cb2f53ac25243a924c113b139ff1cf42e15911cda910e43fa1a275b0978821410b60c5b052d8222c15161e8b0fe587eac3ad60b9b0b9d8592c15561d9d04a4855242c661e330ee482ea42aba099d0b97a26d4115efbb5228582acc2de6d0250fca8773d8f6a1fcf146994ef410aa09870ec3878a42b761fbb0b0b85f1c5ec20c730b4a854d38f6b16930af882093f76b09490aa49c05cf38e64d70bc88b62c3b9e0c690bd4830c43c52dc911d5985fd414a209870ac38761c2bda15bb05dd87eec122609bb0fc38751c12ce0ae70b0b8291c3e8e17c710498bd848c9e4b4f0fe78e684179d89b58abab3c93e36b0889555a6c6d61292085b062d8296c2cb6088b054587a2c2b161e4b0fe587eac3ad60a1b05cd85cec1576164b0ab587bac10961dcb068d8336c2a761f4b0ee485574c855aab5859b82384bd2d8ab5b7158a19be56bf6390b196cad709ca0d2ee95ac7f643c0ac2b5515ac5ab4166dc2b5eb9a82e3dfe6a09a50faa859943b4a1fa5043787f3c179e67e7069782a0cba665a75781c83384ec22226f0ed1b42d418b60a8b0b25ac2d4133a6dd6d85ac76748221d0b584a485774ab2a2027210b822a418f1ff35f54a8320c55660a830437834bda7aa0ba133d9911dc1555d735a77b829941a5eea950641821bd366a0ba139d999ecb366bacd5047282d94179ee0850fe77ccd7da6a1f4f0fc78a2cc2c9e097704a78765c3c0a9d351c7d874db3a6b16ad0e9b7b4d6129216337a9a85a753269f5358eab877dc12be0bdf0f3787815212a2bd2c29aeaa5574aa09cb720a926bb326b08010eeebf8d42e6a08b5046b8203c120217010b8f85e7d2c32b81504e57f8d7446a09050b56a28d5ec6a0a8f057787d849d65f6358400825242c664e2b0f1885804169208f73a8f87d841396aa9511dd8222c901eba54c51ac295cd25e15570fb085d2c3de22e98d11ad2b143c0a1ddd0b19b30d43f460863041b82a3dd1a9cc35fa1a85a5d4069f4358400825242c6616310f18824c41a6216f73a8f827dc139615cb044582a2c1736173b0ab58d74c1566095d0b4987bb3406b7633420a94c3c5ba20cb7055b856c4e9ea778f0b0a9c63b1fab080104a4a586413961dcb12bb8222c3d1608ad0fe5878ac3ad6173b0ece877242aba1e693da7878859829d3d59b20ab3542ade09cf052b823dc3cde0aef60ea92d042dd292d536afabc94dc022085042d8222c3c961fcb0f1582e6c13b6173b055db475416aa0ad578ea876756b81f1d58aae82bc5c5a9d1d5bbeb826753e4a159d5bc870757fdaa1ee90f9b7fb5725aa9f4510429b804ec22226f042d8222c3f96173b055dbab5535aab8610f9bb6b542b1abad5fef0a0c43b5ab099d0bb766b575e4a1f36f56aca4c57bc2160338f887e3c133aaf254cec64b562d5a1f36f16ac216c14b659c5044587a2c3c56084b0ee5aaae5fd89acd58eee858cc3c0a8555049e854f42f461fa304318318c106e0a8f051e85ccdf00ac0d4f46add8cc5d56155d1bb982e6c2f36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb770517824bd344a178eeaf6c20043bba89ed059a85cd4116a1d3d046b8203c12be09010b80858f54a1989ed840087775f9da988d0bf487fa410320c190bcb8215c3aee17770417878bd5ddb0aaf505673bb63fb2eaed0eeebf3b5a5da1d350e9e8235c15ae080f050782cfc157e95f566e67abb63aae17f70aaf87b7c2d6e0905643074bb61002a2ed0f80b3b6345dbe1f5676c70bb6120a09376fc67f3b617ba1e33065e82af410861fb3043985f5c3fae088f0647826bc2bbe08bf067f877fc3e7a1db315d8aa3b43daadf8cd476fd735301a087f4926831dd3c5ac0ed1b1c8b8f501d9c0ede816833bb01db6a372c1bbb7e37edbb96d63b6828c42e1ef76d7f3682385d2d9f76d8fec87d8419c209770f0785b95a7a9c76dfcb687f643ec20ce11b1c87c2c3b16088b05c5857ac16b6a36d0bfb87a3c5ba2b860d1b6c77742c66b56d0bd187e8c10c60c630f7f828f42e660c7f1459b03536adb2dd172b687b7d1219e56ddc3085d7c57a609a569ea7e5b722dafe6cdcb6c303c2abe16bf52667a5b61292916d051885b242e1e0a8f4896825db22db75250ec582e2c16b65e657a367f9b79cdad66d0f4785afc18fe99f50577739b614620c0f0f07a67d411edd66df3368557d4999e66d8aa4af1b42c5217f70487833dc15caf26d0abb85c746ca617052c9d7c9b612921d9d19ec87c2c2d16088b0f458216c18563578de36e71b43dbed72cce36f0e3415ca84e50fdfaf73318db36415a367d1b640168b8cda36c252548da09c9041b9457b48db1ddd0b19b92b4127a153d05d185e8c3f4608630631832cc146e0a8f0f4785ebc3fbe16bf0f7f877fc3fba0a3d0b99902542c06d1ad0fec82a0c19060c7f0bffa26b4111216e50b8eab3546a9217bb3baa979943f76099f048b87e945ec2bd75052f87675075a155d0af88b96b075b094918d59c9943b92343b0fe5820ac11160a8b0ea5822ac10b61ecb0b0d85e6c2bb608311cfc8dd2c133a3ddd333c8308c11f21dc4c4d6c2b3c3b3a0a6537e2746b615dedead0bffb8c9504721e110567879949d65dead8ea9beab4159e86ad0b418236c19b60adb044587a2c2b161f0b0fe59e2ab0d5b6d973fac7eab7a95a5e656556855742bbaeb55172d72ab61002fcad0f40886ac3a961e1b0acd8216c1862e3c10aee7f2b616ea2eab040087f2c1056088b05458752c2f362ce10418752b618fe1e114272792b610021ddd605685a0417d217e90ff482064183208570ebb85ddc105e0c2f0f1782abc135ea0ad85d7b7733815bb32d0f7285d5c3bee17f705178257c2abe1edf0aef85f7d2e5ad72defec879bb2e5b5d332b59979d42ebe095b06418222c187e15eb15e98269414ca1da50fd2ab253665b080104a4a78b415020a310b188565c16ee0bf7060785c3c111e168f0b0082d25425a0977489687f658a5a472f0ac7714b63aa616e56c9685c759d99d92dcc468783da7aa35493baa9b8042dee2dd134d79161b225b08f70672af733425b088964c88563dbc5afdcd047b778b70a6a5f04cf16f7f35cc5ac44d4b16ac9342dcaaf2569e687e3b2c5b0ae55926798b61802da2d05c0b4f35649aba2d8ea9ac333b45bdc2d6226bd335649a1d537ba6bf0b5301afb8d0b8ea00b5c05abf0d5792855dbf85b1e3305d9b1f33b85b0bdd0f19b5f35185a162f6de6630b7889af4cd4016b4f35649a1d535c168323c19ee980d75e66e0b617ba1e335f868210c3e7a1db30677a6035659ad02d8fc1826754059e02dd7928333b405b41452ecb9249b005bd3cd59268754d1149dfcd8e9a82b5c141e092f0eaf82cfc117eb7cd855fafc33af9b16bd0f5e82ecc2f66c7cd84c7aef341112a8ccdde6ebc942d9ddbcdd9268754dee99ebcdd9e682225e79a93cd04877cf37cdb2b2ccd9e6ebc95c899d3cdb70095acb279b0cf72b6297ec46ca617052db27f73615cabdcdf36cbb763bb9b1e010580830f43c7abaf4e6e6fef157e1af5cd8b7487ba42daa09b7476687f6410ee1eb7049b8bcc43f960c2b044587a2c11560bdb0b458756c5ba253cf0ed195eac174222870f4bb8c942a6e1d373e7585c7465fdcecdcc468783b1d9b09370f5b821dd301a82cd2e18a1b343d2ee324c366c754c2dca16770a9b87a5da59a158d5966831dd5d4ad3d4d966c21fddbb1d2cd863ba8b342e3aeed8d166df3ad33eaedd8c166c2e5c2aee16cf066787e3c3a9e58f96f5282b95c649f4cd8e9a8303c16bea4cd0f74856db499bb24d0ea9a03343fb215b75792b5e05509ab860d466c2f743c660a630b31b6a33619b90cd579287a5b219b1e977426ba534b7aeb580c066e9765e0aa980d0b2b85bbc3ade0cef067b823bd3219f74d8aa4878cc3eae1ff705af8777c107e1fc90ad9a353412de9a250f27a623558aa1f5ec5a6db29c5ba22e3d04ad8756cafa23a71044587a2c7bba0a4b0ea58216c185608bb38c293abb1a9b1fd90572a60343ebe1f8342a687845f29a1e4ec2a6ee535f29baf250f5b6e5363c9e171d44a6944dbd29b38ef211da4985efb1894d85ee82eb4133a1eb7066f9f8a42d0aca4d0b6f87ab5e49a082705138589c17760c7b0b3d85bec3bce0c170bc3b6934126a1635051985ae416fa1e12ed26c3004905e17710ae0a8623949b7faf7ef09ecdbe49b1ead6d0a6c937249ae705051f64937589ac24cf126c243c3c7eab8ce126d1cbc3c6e1fff0ec782ffc2bfe15bf62866b137489ae7050fff8763c17fe15ff0adfab033c89b154f79c669137ce0a1e36e226f41343fb217375792ac1343aa69b24f426c89bd509b099d10429ecc4dc02bad4d826e01e418ddd04d8ae7a68942f1e17374e2abc1548fce27052f3a77e36180a0a050f028241416aa0ad50b9bb8e342b6e1e970f5bb0e350a1abb8d79c67ee36121eab8cddc6c2524410af1d51d0c8216b571b087f053fa0633171b0bf552e07ce362d9e157706678233d5819e38d8444a1435bb19c38d8b77833bc19ee08ef628677636b8621e9758c68754c2dcac98d5cc6b1635431a16ef053f87e0dad19c58d8f9f875bd531a) (ReplayFast.packedGroup 6 0x48deabef4120a1eb6d7dee46f43dca0b5705fb830bc3abe09df0fefac6f52b7a16ad4636acef412de363962dea71545c7a3b0523f38793b677b15490f19bf3b5237a1ee505ab87d5c17ee1ff70617858bc3abe0b5f04ef87f7c107e1fc90ad9b96f32b7b1eb748de796f7363a1d5346a6716f7237a1ee505ab82fdc185e1d5f04ef87f7cefae0c83758e828fb637b91bd0f7487adb237bbebd0b5785ebd29bacf9d0f7485cdb7d7bbabd06888565c10ae1757056b82f5c146e94dd0f4b87ba42d5ab24d0ea9ac3343fb280ccdd5ef4af419ae1e2f0aaf85cfc2d7e94dd7a6685ab42b6dd2bd8eee858cdf9dae4bd049e854f4174608b3041ba52f414ee1ee90b56a31b41742e3250ea9afdb3297b0905053b792f7d47ab1dd519e82ab42d5aa2b50b4b87edc2d6e0937785e85ba43a6df0bdd39eb8c9417420877725cb3cf4134a09b70e9ba4375bd8a1f370ab285d94b7f1cf3d84dbadcf43fb2e73cdb9ec54dc2cee933d0edb79cf75b8ae85cd39ec754c136e16770a9b874dc10ee1db7799ea4cf43fb20a654fae7ccf6134a0ae5506e92b13267bfced736c87cdb467bc7ed686ea94f410021ddd7e7685a042fd21fe9040c830642f2e1d770bbb820bc195eaeecd29efc4f518da0ba17192b44f43aa608d704078257c3a7eeb1d04a77c4f63f6e16b74e8e744f7c64a1d53431ea04f46c828e3cc09eff3b4186e16970ecb87b5d18da99f50fb08295b1c7bd63d0befaec742d6dd63dd31ea91742d1e92dcd31ec74dc126eeb1cc31ec28c4132e17f70f87bac742aedea3d8444bf0f4132e1777050787c3c131e94dd0a9b87ba42d5ae0dd72567f0f73bbae32505d0ac77410021ddd7e76b40f42d0217e90ff482064183217970ebb820bc195e0aaf05d78780416020c3d0f1ea8ad575ea1ee9059b740f7ffba08d704af874fdf78af5cd710e7ff771fba09ff061f8563c2c6ee4b97ae6ac9331fbbb7dd5eee87edb6fbbabdd055685ab4d59e37b52e1885adc126e1697043ba6375268aa0dcd5eeff7742d6e09370b4b821dd31baeb057ae682fd43c22a0dd10197f7763dd28c6cdeeec7ba42d5a8c6cceeec78cc3aa616e56cee82ecc186e168f05d785f7c157e16ff4a6e859dc3dd216ad54667677763baf1dd065782cdc3dd216ad438e7c777b9ba91dcd8eec24143f6e94dcc8eef13746c82fced636e82ab42d5a6acf0b5b824dc2d2e171d578e8d5246f6a5c313baa832dc3f4a09dd4fae71b7612928add04e485a5c3dd28c6d05d0abc75301a1ed6c56ee4b742d6ee2dd726e87cdb25bb1ee95a6e78b77eb9af71d578e82e8518da0937750677376153a1dd7059f821dd29ba1ee90b56ad377815a0ba15d8e653763daaa79cf26eff3b590c2bdcce26eff3b411ae080f04af874fd9b9998dd8ea9859943ccae325586e82fd5bbb1b0ddae18a0b33a1bb0aad53f6643761906f05cf06ec2e85ce39a0ddd6e2ba1756cba9f5d0b56a715516999f5dfe76856dc2cee153742aa82e8522ba171d1aa485eec14f677557c8687eec2cf60cb704568245c2ece2f6117c08d0457aea4485048982adce9ea08ab055585aac11161e8b0ac587c2c3c961fcb0f15875ac1736173b055d82fac17961d9d04a4bf3b43b9215950aae857c4625e09d53e27905e4f69e08f932bc645763a6ec71d6d6287a2c185609eb05f594c3c3b3a09490ee482bc42aba159d2c476d9762dca08e505b2a91742b6e16770a9b82adc3a6e0cb7722e82e858e3a08012e479d3d411560aab0b558222c3d16158b0f85875ac17d60bcb21c7bf79419e209d5054487ac43d0a1e810aac85713c8bbfced588669177f9da16ad7a66b02b5d63a0ba10b67b1db3d0bb1e77719285ab41742c0acf82ec2005b58adec56ce2a2b143d16158904c4824e42a7208bb0fa0834852d8a1e80e7cec2fa43f2e0b770517824bc2e6e16ad622669e76180a0a050f028241416aa0ad50b9b854dc2d6ef39d515ab7473e73b939d046bbef15c639939d8f4b85a5d893a0ba14fa2821dc2b6e1677045b824dd1b3a6acf6fc66367617bafced05fa92be4406675f904089624c13761dbb0bdd821ec14f615bb05dd87eec18f6167b04c38311c2e8e1f670afd87b1c108e091705a385d9d293adf8d065682a8c176ef49d0f3b8bd85b93a0d0d6d4e832dc13326b291790822e3b53b09490b42856c4190a158904e58222c3f961d9d0ee482ea415e28fd5055b8215415b2450eee4eff3b4eeaabd75065b82adc3de28fd4fa4eff3b49e52d4b1065b652762aca4ac542e882adb893bfced71928754d213a0ae50b7296b1411ee16ef0eb7aac74155ab10d05b7642762cee15b77e76bbc742e1e08ef4cfa876dc155adf8cf78ef7b655e3bfced05faa67d5a7a9f71deaf68275c3dae1e0f712679c77c64a1d535d8e71c77082a2dd0c38ec5e5c105ee1f4dd8eff3b57edac0accd8ef7e356499eb1d8444aac77663ae31d418e858bd7a39b31dd3f6a0fb43abebd1cf18ec74d4125e1d5f710e60c773a3adf8d62266f477bf1af74cee8ec5e5dc3e99d1d8400b787411020d1104cb8335c3bae0c370ecb87b5cc6defced548e8295dd23ae3255bfca67d3d23b0ba1408e6a4763fb20a65588e91cbc2c6db11dfe768754d621a0ba114ccbf8742bb9811dc63685a5bfc3b159d04ae96d13bc3b080104a4af0743fb21e057a66b8875a43a1e310698825dc14ca751f04e58772c11161e8b05cd8256c13b6173b052d87f6c5ba257f6e90ef09343aa680ccf10eff3b415ae080f050782cfd6f99bc1dfe76b50743a6a0ad704078283c167e0abf5606855bba83bc2ed7a66a5fb5f03a15975d16a4933f03b080104a4bf3b5afdaffed0518858c43c62170f0b47825dd91a209a50572bfb15bd8a158efff6f9135589a1d534452bf3b5efdad7f56d70859dbefdb15377936a31b3afdb08f761c665fb613ae1e0f7dc669fb617eacbece3f6c5ba43daa1d970aa782e3c2c9e1f4f0bc7bd73397db36416ef6a0fb59dda156f04e7823dc14ae1e6f428660fb617d20a2f0497a6033bbdb1e056af682fa43f2e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b86 : f 86 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 87, 88, 93, 97, 106, 113, 128, 144, 173, 193] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 173 ||| 2 ^ 193).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h87, h88, h93, h97, h106, h113, h128, h144, h173, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b44 b46 b48 b53 b56 b64 b72 b86 b96

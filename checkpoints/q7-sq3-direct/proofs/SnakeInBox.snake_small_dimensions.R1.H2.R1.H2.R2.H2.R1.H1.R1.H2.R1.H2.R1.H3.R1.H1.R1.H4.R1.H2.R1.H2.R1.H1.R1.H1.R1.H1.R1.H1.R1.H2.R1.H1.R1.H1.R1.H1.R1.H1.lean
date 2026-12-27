import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 21442020368391)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 18143082815497) (leaf 82208726765350394861289480)))))) (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715094462601))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 31338833174565) (leaf 22542605918217)))) (.fork (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 131403519221903) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 33538661720085) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 65425170161715)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 48933166964745) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 128107668906121)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 44535388872717) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985)))))) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726246480931749908)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653084887))) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 122609976533143))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (leaf 123710025212113)) (.fork (leaf 123710025113761) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 147498100659037338362216616) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 141303419363537) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 70926621139033) (.fork (leaf 70926621024345) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 70927023824991) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4227457) (.fork (leaf 4292993) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543863340)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 100065759117336) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11544059948)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16644333688) (leaf 100067101294636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14227824724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x595b0513a3ff81ffe59972ca581ff00eb2075a077703bbc1e6e079c03e081f481f4c0fd703f603fb81fde0fe743c436641095805192cbd9665c09f03356b1f30ffe07ff81ef10f80d94d6caca1372c884289d1ffc0fff2cad83fdc0ff80eef03ce01f041f4c07ec07f703fbc1fce87884256165ec982e85250527026eeb714289d1ffc0aae2caaa26ec149c0ce623cb239b91cde8738439ca1ce90b2a06d5036b036bc0db006da2a6ba1b900e180e37071d838981b5c0e4603888375c15be0556250d8fba8513a26faca6c289db29a8675026e591c87ff03fb80f1089bb043781654a1028adea9af593e2ca5226eec884289d1ffe0f0e03c203be81dfe0ebe03a001e190f02067504ddd56b8513a19091ffe08e604dd96475149c0529033a819c00ce407f207f301fd40ea8075503b903b981e5e079803de03de80f9a07ce07e703f3c0caa873846d79647915bc059033fb0590a9af553749fd164550ea20ea603b801e11871d50f6b0e48e8f03a483b38aff03bfe11cc04a8021b0289d1ffc0fff2c7c01d641ddc0f3703e001f481fae0fe76c7f2293866ac84f9982f0a276c3921494982e84f9153e4cf68200223e9144e8fff2c75a2038090c090e03aa21d581d6c067504df57b08513a19051ffe58e34324819280fe48675b1ab0fff2c6e01fd00ee40f2f03de01f361bf4289d0cea58d2047d2289db1a8848404df5872997d04feac39423e9144e86414597816600b340ea6076f01dc00f28079607bb81f281f2e07e903f681fb80900090603220323c137c09ef02c681001b0f60ae7176d81f6515be587d023aa11d9b108d89e0453a22995b14844204438112019dc07a44204ab66419dea99f033c0343c08d8cc5c42f532d385b3a3ff81a0c8d074342233b80cf0067a033b01ad40d900d67036301b2886fa0abb455d21108110e060042e8840190b6a05ce031e211a8318c1fc1875cad4e02fb0aa98b0e8045e1f7f068856c6868a8573961dd0b1055971f7f07f061d72b53a947d5ab90daab83e16ce864147ff1602916ee05bc05bd02fbc0bf005f902fd01d581d5e0ee703ba81e681efc07d003f503fb90ff005b602dc03238b01684a82c16a1618086c09ef2c2902b9ec25c15c00b124787058781fe91f6ecd340fc504004513a3ff85db60fb7456f8caf87228b11906832341d0d088cee033c019e80cec0d670362160bc0ff485f002fb133e513ec098f426421ec112f6e382b01858140fc5581d03fd210d813de0ae702c68289d5db605f607dbb33e5722889f6034221ec10cf5416209f25818456f02b7c5db83ede086c581303f12163015cf565eb01808a7445321108110c2a5b4677556ca78c0684abfc0f0e85b3a3ff8afe48b7b02df030d81d6c075c03bc01de81e760f8703ea83f780ff20ff76bfb81e25163d50f60b1a51d8456f02b7c5db63eee08008b6747ff15ec114ac0a570296014b416fc0e9603a601da00ed4079103db03e581f3e07d243ea0201c080c0b6f02dd15efcaf8ed7c84473012a009f257d1456f02b7c5db83e3aaf920ae716cc8a67caf940f8e42c6a3439976cdc884374d2ea7dcd7b187d735f0c0f028596af6308e602540cbb40b1d5eee0b0c57b14473012a2bdb537895a9c0ade056f8bb4c7c74cbb49bc48ae7056f8bb6c7c7550f43c0c100116ce8ffe2bcaa12b412bc095f03a103a1c0ec0076203c701e400f2a0799079ba3ce815ce579b077d22c7a847cbb700f248adf021b0caf8086c7e06080088fa47ff15c8510ec0877021e021ec1cfc0e8603a403a5c0ea40eae03aca3adc080808fe024082b9caed2577e456fd07b82c690dd9aeda32aa468321a1119dc067a035501ad41af40d2f2bb581d0113de30885b7d8a7fabb5810d83a04289d095918e20ae05752075db5d850b0c05962b96a21b83a04289d10de32aa4683a19e01ace575503a735c8c0e8084ac04fd45299281093dc85ba9b3e144ed74d42c301624ae710ea210de32aa4683233b80d7c26c5027c02d9d65548d0643422b81c19dc067a035501b300d5c06ca1351815295d7e31ea1ffe0b0e2b988caa9151c0a8f26ffb29b86832341d19dc0678653f32aa468321a1119dc067a035f034bc0d5c27c0027ad7108254021b9b15c100111f48ffe2b712115008aa0456073f81d840ecc0769076f81dd01ddc877902c682b9eb85c2d9d0a948a965b7d8d4585bfd5c11ae060ef742fb0feb4086c4c5c8a05508f1d7d054427e8a12a009f256e742f5017d00be4108f4908839194bd28daf03442345d0dd407380677033e8533e06be03660365c0b648b6653518e7149a261db6adc885882acb876daad1a10ca7fd416d10c848ffe2ab5a2398095056ca461f030fc0ca20652075d03bd80ff88ae702c69476115be07de62132a67d0dd286d6038d238587ff01634a3b08ade056f93efcac5456a607dd23a781e4c0f8f03b603ef90f7007da02fb0feb4086c478807a3b5abd0daa072107370aa2998aa1cba1caed9220e420e6e154521cb90db00e3f02d93344c5b34100511f685b4432123ff8ad0e841503a203b181e3e0f2e03ce21030170e0f3e5281093dc0bec0619430d299617f5a060c065d098100caa9f384737212240b5206d555e108fb4513a1909ac56be582b3922cd80fe2afd753a6217d80a4c0e3f480621b60086c0c16039711e202422a7780f4b0401447daf9850bec5668448f82058081c244912182432847da1909ac6285010281028181d9e0917064f0289d086c478816a701e857c8c84fc2b268b254aca8564355a505b4438621c350daa0daf039081cb5aec410050b6885420543084290daa06d40390810595910173208028aae0553a15410a700a6f2b1a21b540da80e1e038901c84082c8556042b1f4086dd81bc01bdc7c2e080288fb576db574008b00459aba5043699ed04014513a16d11ffc044d031c813e4abf0075a077781e700f820fa603f603ee94a042506021b1305d0a4c0522082b816980a824aee42d92849d0ad20e3b438f238f90daa06d606d781c481bde06dc039412e110bd4233545e38215808748bee5011020d80baa201f04d3cafe8200a23edab2a55e94413021f80880091f024802058081c0e9e5218091249ed890caabb68ed607b701f301f1ea50611f3236dd0db886d506d7816980dd00e3e9b8f0401447db572508b004590247024780ed8d5d002d30150458341c650e3486d5036b0395c0e440e6f470708fb4321356e90b3807da53a6238ed1c7c86d506d781b500e24072103868423e5c2556a90f70854102d3156cc6036860e420d0aae0847a1c891c8c86d606d7838980e2005565f512edb2acb81f610b104ee5021b141f89beead9917558a67c0b64ae5c6628a36bc0daa070d07230395d979cb6645d57397e080285b4420a81d101d8c0f1f079701030103e0b870793294180a8205a62abe82ab8089a557b54cfa1ba10daa0db70385014e91efd55e8533e060e424f0aae037421ba51bac86d5036b01b601c760e26038882d790aac260443060ad7834426948513a3ff8aabc075a077781e2109580b1e07ff12900a1248fba456f544782c69556d8e1554feaa8654d7456f02b7c7a3a555443a6cf858513b54f909581d3d2aa6a1d281d9f423eaa92508f43b62baacf26c100511f68a27443f021fc088074c21d740ef62a2522b7ea23c1d12a9cc3afc0f0a078003a08bb6c78343b18a11e3bee1ffc0fff03f903f981fce87f403fa81d500eaa0772077303cbc0f3007bc07bd01f340f9c0fce07e7953b11ffe04322a6ca239810de25ce433b233bd0cf2867c427a833b80cf0067a067d01a940d7006c906cf01a900d1c06cd03600a920aa128adfa9b10fff07db33f349f90244915370d93caa00059048530a274320a3ffc0bd405f60847a1fd90e42a6a3036a8e07c0dc85495427d03d7d8814c575235222c591676325a16cebcff4517814645490d257434621a39110e47884677019e80d2c0d3706bf899817a0425f30dd80b7f821b078682c854478513a3ff81ffe52522a23952241fcc0fe743fa01fd41dcc079807bd01f381f9e078647db31464a91e54bd03fb227e89f9a13fa21e9817d9630423e9144e864147ff813e04be64fcd09fd13f2087a62449153713ed16c9e1f07482d097391b5e06764677a19e50e700cee033c019e8470686a50364836780d48068e036681c85549026a3036a81b90a92a84fa22bd8f5f8200b4d5808f88aa742aa22a18f8f4289d149c05291e79a1ce19f9a73da144e8ffe0557151780ff80eef03ce01f041f4c07ec07f781e211f7484ac25202293866acc7964673013e01cdc8e6f439c21ce50e74cc1767e681b540dac0daf036c01b680864231c037201c301c6e0e3b0713036b80e220dd702ab4a1b847da289d0cea54524247024780eec0ef603b630eac67be93faa10d544a2a2583c3c0f000f06457304fea846d3f36847c1e290fbc8ae6a11f0a2747ff03ffc0ac2543c477b01ff10fea878a433a82b9e847c289d0c848fff29f3a14840a480a4e0294014a466acd3f4433a819c00ce40fe603fa03b980f300f7a03e703f3c0f0c8655628c813e04be60e6e4737a1ce10e7286d5036b036bc0db010e64cfea1b901bdc06e106fb036b80dec061506130cb2420b4047c6a01aa9210d18868e4677019e80d2c067912e70b4484c7c100599f0a5ce433b233b80d2c09b744db225e810be04ca42632105912ce041e134f0ffe07ff83fdc1dde079c03e083e980fd80fef07f3a13e0982e886f90ef0ffe07ff94a24a51c53d507fb83bbc0f820fa603f603fbc1fce878862cb91e4890ee4cf6427c4c178513a3ffca5e40fe603fa03b981ef407ce07e781e1999f0c519021902198086825ce433b233bd0cf28cee033c019e81a0c06860348034dc0d4a06c906cf01a900d1c069a0366813d4a6b813fa29a3a1480148e364f44ab012a40dd086e9437521b540dac0daf06dd81b901bdc0e570370837d81c0e0dae06ff039183e0e908f026494e5866c81fda1ffe25f3135194e44a3d61e9a080288fa455701134a702048869c334ddd088a841e023888f687ff83d7d11f4c6a44493c5af8320a3ffc0892316e422094ddc1ebe850e028eb15d4ddcc10050c828fff29b2a102811be04c00279223d913be862e0270a31dd08cc04e903f0b341d188c9792080285b44226810590898387a02e62305c098226de144e8fff04fd01fd94be626a3a61108fb42fa0423d0e42872449cea1b540db406e4038501c300db2047c48be823782494289d1ffe531f03fb217d813f408fa47ff81324a67407a64443947a23aeccd9011f488fb4513b4cb51b5e52fe57e58144862dc84924224824982444100511f68dae03730439908f8d325197604928200a23e91ffe093702368c53024443ffc0c7225f3135194c206550908f4390a3919273a86d506d781b900dd4047c422d14c348b5e3d7e11f68a274288011b88eb6124a11f48a2747ff813e81ebec40a62d7b1a91124e0aef08c30a27432121bd41bee0e0f039681ce05f96052a58b722858111cd90a144ed2ed43bb03c3d09594956144ed2e847c381e010959498e11f68a27696e2293c095804aa04ab83afc0f040785024922b9d6ccc100511f68ae7284204fe8a56e8414048f11464a57252ba52f994b384b9d149a0cec86794677019e81a0c0d37034701a68722884c9021908ca5a3d606e4437321d910daa0daf03908423d81d542603be4279809f14216a11e078203c291464a55c89e6027c03c590bed33e611f488fb694a219d90cf28cee033d034180d1c529d63aea11240910ad991755824982cb016ca0efcad99175582d990b6488fb43213317161e6423e4b9c525803bf318f01e2c85f698b90fff076301e611df6c70aa11f0fff0253014645490868e433d019e41afe5276693da3b180f308efb6385508287ff949c50eec0fe6692a8f0f87ff03fdc0f10c59712e74c1787ff949b50fe88ae7a1090a2747ff9498ca4ce07ce04df525e89fd149791dac52550f050fff076783de90f00c50b984b0fff292a03b981f9e25ce292bb2dce3c44e6cd0bd4e49215cf420a4b9c463c99850401447da289d1ffc0fff020881048104c043e043f021fc123e049003aaa1d600eb4875c075d024580e828675025611464a4608519152421a310d1c8cee033d01a580cf225ce132cccc2a91603a7915cc13fa9e4d0a27690681d7913f413fa0513a2b9c0bec3e202910930b2624c23e9086425ce423e219d90cf2845a0677019e81a0c069003470baac16cc8b3a28f381d15110e475d422493b2827c097cc15ce13fa0513a19098a4c843212e7219d90cf28cee033d034dc0d1c069a0264947ac0e8ad1e74847a1c850e448e46436a81b581b5e0dee06fb01ce06baeb2b0032aa148952e423e9110e312d4224b07f8513a19096c90b03a472ba36bc0daa070d037d039b8154eb2b0032aa2a1c142cb322144e8ffe07ff8239809505186431c813e4a38c875543ac01d690eb80eba033a94690086c13faa32950fb4513b4701149c0675021b4c178321346e1186c065103291469067be51870fbd064268d823298194e07f928d20cf7ca30e1f721ffc51a843f623f78a3480ae712841461c3ed43ff8a3420ff703e0d1a382c4d09487ff010da5c04289da334877a04df010d88a3243fea32b13fa021b0c46487fc5193270712c4e85042d9d0c828c37030e01f54a21c840042c482f7c9f70863c67a2854a821b4b138513a2d9d0c828ffe07ff8cd58a2188c36061b818700c3a075c03bd03cec1f0e07d507ef01fe416dc05b90643819181fee87f447fda26f811f68436228c827bc87fc2d4e28873443d15cc0fbb5c8a2caf88e980d064683a33b80cf0067603460351c0d220d6706bb81b18a28c513d42f510b750c280721472321b541b5e0706073b01ba80e7047446ba508fa4513a27d81eccd13f02442141608fc143808d213ba1ffc5135030001ea16c2207e445878299967d4100111f48a27432123ffc110e51170244224dc08924746688c01f91167e05a11a5b236bc0e70073c1ae922d1c169c1805432aa14f00c500a170204abbc065f42c3d50ac2498141c2a1823a321f91169e34b646d7b5d2a76bcf76a85022b9e76bc3ff81ffe50fc03fe01d681dde079c03e083e980fd80fef07f3b33d910dc33df243b8fbaa87d010da67c4289d0b6886426871a17280c3c0c3e0328819481d740ef602e1019300ffcd0ea44dfbf38a8440cf7c15ce05f603ef210d813df3912a13c0436188c90ff88f1013fa270693ef0a140856126f88e45113de0684433d01a280d740ae70200a23ed144ed0a7285e210f810fc087f048f82058081c091603af21d150bec36325b24228f80a442cc8460baa8b8200a23ed144e8fff285193b5d08b00459040b812280ef8ccfe1755817d816ccccfb459d027d80ecace0664a64d1e83d2a1fc54e9885f69bf908fb424883b3e76bd3f349db13dda8828086e09fd14225722889ef81db0a27475fa12b013f5311e09504414a1210ffe284787888437508b8513a12b284153ed110de93be87fc04f992f509ef8769441404374e5e8437cfb4a6238ebf83bd01e2588811c22144e84ac02cacc818473012a009f341ea0b1b0dda11f68a274321226f8a09a503f428081408140c0748048b8327813760401455701134a0ae85f40847a2a7c0e42cffd036a81ee11b6e0dee03948395c0c1c2a8c430c221580c0aa10d0875068a9c0d505142c913ff40f70860e1aba301ba82701ee10b1aab4a0b1b3ff60ea4363f44dd838ed1c7e86d5036c01c840e5c108f180d8d9140fb4cb750f4b0400447d2baac5b32299f2813a21dc087809bb044fa34190d088cee033d01af80d98068a069781b284be626a3023b2132109ca31ee080288fb42da21909155c058d1845016c916ccaea905a702d3c88648492436a824980b44070c03948395c0caa873846d7836b81c8c108f262e018690c0a85d802a8210b4082c882e04dd93ff40fb08f47550a8221c113ecef387330adf198e0c46676bc100111f48a2747ff8203c08100455022b0241c09080485073f81d980ed20edf03b923b9c0ee8077803bc819d4137c054427e8ab664095004f9023a2a67c0d108d174677033e80d7c06cc06cb89a8c5d56058d17548e0683b6c289d1d7ccfb502564c8187ff03ffc4bba288b42b90fe7837421ba91bae86d506d781b681cae0e46039d23838513a3ff89f743fbe1ffe4e071fcd0675548b0b1e0f0309bb21ff1117854b4165475f43ffc9eec84a604a7012a00a320a36152427c686232068c43472347919dc067a067b835980cf206b202aa93e200fe80755077301e600f9c0fcf07db21e1987682a6e12248416887a64f8d42f50263d0990b91b3e3739b342aa21869110e05325e5d4f8666428efba7bd4f83876b13d507c7c23ed9efc891e03bd13d183b653c598880250843c4c3b48200a23ed082204909e4d0401447db3d019e7ccf6842090209810fc0440074f2423d0e449f21436b0e268200a289d9eb88415076303cb81e764f5e077da12b2642c26ec13df3bb29ea48ed603ea83e3d4a10cf5444f7826ee1ecc289d99f41e0a9e9aa74c471da1b540e42423e9e9684f89db509bb188c93d099dca877a21da33df8c1081b250a686f521f76076c9e354f04279e826ee67c53cdd0fb4a74c471fa1b600e5cc06e137631192798a1d341dac2f981f1f04016791a104408240816020703a79486024492793223992194289d0e8284ac3b9b4f1d43b62cf7d876889e604f7c3a4a77693c3c9e244f1644734efe833d01a2a7084289d1e0c84ac02a24c8184f3133e409f03efa0c84a4f7128101865427c060c032aa1ce90db40dd714cfaed387ff81d700ef40fde03fa2be607ddd3bb09df487b861da4368a7768be609de447881f1623d1d5a9d317219dca96e4be6212007a3aaac4533f31725f303c9a0bd44ed92772a3c994dc8a12021d62508847da19090be405f40847ab66424220e4654cf82d9961e416ca0becf8b2590243680f7108fb432121584657c391446832341d0d088cee033c019e80cec068c034881a280d7406c4036513aa50a020502050303c7c1f0e0917064f103b4392607c642fb01f195a9c08fa4513a3ffc9d5a89f607ab338190b14845e134c2d508513aaea50a54a896696d4e72274b103b49be21c9323c40b138144e8fff262e111b188c489f6079fb38190b14845e26fba2cea68f42d9d1e760b6e02dc93a199d1e8bdf77710a2747fdab53888c489f607b333819161e4e770fc904004513a3ff89cf40ffb42f80b53888c4898f4264227d865b03d9a9c2007e456270b83d5d5286d5071fa1c8623842d9d0c8285ea0937a30dc0c380f3b0bffa17d80be405f4072323fed24220daf031e216200dd407e454cfaea982da219090b940c36030f030f80ca20652077b01fe00b84064c04f782b9c9c8cb2be1c8a339111a0c85ea06770e6fd0990867624db07de61da25089c8a2724c0ffc863e47332399d0e688735436a81b581b5e06d80374038580e380e3e039681c38533e0b6642d92186516740b470303042f911f488fb5c8a31d901a0c8d074677019e00d180691270da168409248937268504888200a23e9155c0b4644930122108920568453b0154132442a9e0b102a07542b058992f505b445cb81d341edc07d103eb4c188573aa458200211d508ec846a0234822e8608c102619dc0d6606bb31c0871da38fd0daa06d80390ccff95588a67c20188b6643068305d6ea410050b6884b00258812c80e880ec6078f83cb81e6c0f3b03cf0207c170e0ae74b67040045b3a295814ae052c0296814b80e98076a03c881ed81f2c0f9e07cf83e9c0fa80807020302dbc0b744da3427c826ec9b5633df07c73371a6d54a67c2d9423e90c8288870453a34191a0e86854677019e019ee068c035a81b300d220d6706a78c2541576855e57b70c1f0192cae01449382838822a86657a0105899a5d4d6166a382299114e844904430bb4534a4289d1f5c89bb04f7934349ae633df0573817d81f1cc462595f027d81eaecd7b03d12aa986c908ffe072ba1cb90daa06d80737038fc16cc85b2459d1344c0f90845e268f0b61519dc0d6606b781b14157485794627060087ff0221c096808a7426421a110be0867a0d894d2e458781f219a680f8e66b0a2658110e31104453a11241a0c8d074677019e00d321006434e311c8320a3ff81ffe4d4716c322299114ead854346a1124110c0cee033c035981aec06c5035b035ec1b1e4d4a464301694181e15961ffc0fff03002f91847d23ff81a0c8d074677019e00d1806b506c70359c0d8c4d38422481221110cc0f61ffc4754594dac7f056742b9886cea4f712810183085ba186611f48548435621ab91abc8cee033d033dc0d02068c0342034585b0c08a6423aa1270225423e91a0c8d074342233b80cf0067a034601a440d144d0a5aa108fb4321216800b42065542d504928513a12b05a9c1e06110c08b7028284958557011340dd0b102436a818481b760dee5a13072e6c8b0a2742560b53875fc2b9d7edc12b22204feb623143ffc0fe8f3fe1ffc0ff703fe01d681dde079c03e083e980fd80fee07f783fe9998a078844dd9339099ac4ce21f750a2742934cd2a66e22b7820ae108c11ab881b25b4c10016a268402188c8cf7d13df290a15be351342241334413df305e144e8ffe04fb01ec908d409bb04bd8caf872289f814683225bdb25c289d13f404f5982f0a2747ff0129809500519051b132e0982e8ffa44fd07888200a23ed98f84c8f456f015c0992acc80264293294990288af022c01238123c0776077b01df10bed0576080288fb4513a2098123e049003ac03ae8102c091603af23a79989285f604fd026fde83c1e280f000f0f03c101e141df6fabe9904078a03c003c3c0f04074103c283bec1d7e308a1e0d074407631110079349774f6ad110237d43abc0eea07d022170fb785b3a19050ac20adf2637217e00bf205fa075781dd40f340c8e078731e1e612c289d0a884c5003c483c590f140780078781e080e820785077d83afc8f1005f6057381df9137e303a46d7839186c8a8e57439721b540db00e3f05b3216c9169d16e298482fde2625a3ae81ded3096988e13fa987f075c23c40745847da1238123c077603be2fce915ce05f67c414c3d43ac4c258200a23ed144eafd72612a2098087c087e043f8247c0eb8091603af31e2015ce05f603a2ab3650a3c35d75545a36bc182e073458430ae78e050a274292827e81e7c077c03af01f180ffc07f107fb03ebc15cf1456844a3ebe1ffc0fff07fb81ff00eb40eef03ce01f000f8207d207d303f5c0fd80fee07f783f9d0b1a0a2747ff02ab89574863925daa14900a5005290338833988f2c8e6e4737a1ce10e72873a436a81b581b5e06d8036d01b901bdc070c071b838ec1c4c0dae072301c441bae055625efa26e8146c0f4f64bc928f87dd43ff8976c0fba65df22b789436078842540100511f68ffe02d307c850a820b5f444b8225815ae84924f9481059135c0926024c83f1d40440588150a813401e9e8887044fa2238f90c3ff862324bba42544a1c87ff097cc42404a3e1e9f0adf8f130ffe25a992e99094c04a8051b0a9210f10ca40034731c211f74867a056f035fe31e4289d13764b6265cd2293c973a8adf188c897ce2ddc3ff81f74a5dd96d90ffe055712ded533e86e84374a1ba91bac86d5036b036bc0db0070c0713036b81c8c071102ab12e0515bc0adf07dd281c90802cb663e430ffe188c92c4c1f74b3df5362cb1787ff0151096e20f4f65b903ee915be311912f9b2bc82b8cb6c87ff12d9515bc0adf07dd2423046ae105710392100595dc854141f30ffe19ef925d47dd4289d1ffc07884256111008e108fba456f11e48623225f322dd83ff892ea32bc1e9f0a2747ff02ab80bd44b1242530291c149e04ac04ab8a67d0f1086e84374a1ba91bac86d5036b036bc0db00dbb06f7038981c8c071102ab026ec080085b447ff12c4c1f74cb17456f12c801e9e888702d3015043e428ad7444702f1c113e85cc4342217340cf42004469781009330416d10b4c05410f90a2b5d178e09ae02e6217556794c46487fc33df42c4c40f8e49b91487ff026ec95760fba52ee9290146ae10571281012a0960685a602a092bb909a8849e8a508daf071b01ca00e652be61ffc0f4f44438227d111d2bba08028ffe257303d3d110e39fa257722238112c089f51dc04168557016980b648e3b436a838780e2405563e4304016567810590b4c0541119aa8088106c0a2742da219090b64a127471da1c790c200c1f036a81b5817dc8e6e06f78175549c41005150c0896100408cd510ae0a2742d3016c9424e8585471da1c81183e0638436a81b680a2006e80384add3856fc7558513a2d9d1ffc335607fd329bd94e407884256111001f748adf1a89a1120954a85ea04dd91464657c098f48ea04c8a53a22538129e0a2f051b0a9213e34289523a611d906232068d4347219e00cf40d7b069f8289d09bc4a8846d7836b80dcc070d072301cd021cc905a2486847c87ff01ce08e484a7d44bd81ec909c00471023d2116824da139a16ce8fff04c7a13150ba00b7f5b7d82ee8654cb08a144e84de92f304a80513a137a53643ff8882289ba1e9f09bb2208b29901ffc054419ef83ee9811925de08028ffe056f02b7c1f74a5021283081b0948e299f22942415c1b5e2072470b81cd00c80a1c40200a16d1082c8a8602a8217680b98a2a7460f818a04da099c60dd08dd7436a81b681ccccd724f80272588050ffe222007888513a3ff8155c066d02908149066ac8ce623cb239b91cde8738439ca1ce90daa06d606d781b600db406e406f701c301c5c0e37071d8381c1c4c0dae06ff039180e220dd702ab128240f10840142da2977420b42072423e32840082cb865454312681280423ed155c0462023281249168c05a916bf040142da23ff809f2043624c8a2b78137649be44238105993e625f324f601ec912f6098f64f5a107012ee2022534ca072835f233b81a0c054102d307c85404527964be727821a5e867a0342015040b4c1f21456ba2238135c089f422084d087ff013884d2604e1134a03f1d0a7049c604c7a1a6119ee0d9624e7a15040b4c1f2144d78ad782782277d0c5c08cf063ba239d0c42045a02bf057c85b3a16d112f4097e027822dfd0b9a0c6f0b99040145b3a3ff8933e25f324cd81ec9932404164417042a50cec8cef4677019e00d100696036481a500990898f44bd025fd09c405e10270831dd13be84e50467a5e982eb05518200a1b0119f4067c932b25f32203210050d2c8cee033b042a5105c0416444b1f2184dd914644be626e751dbae6fd088449840854b26090cec8cee034b44068200210956e1442a50cec8cef4677019e00d9206941d2b097f9362c40f82b082b7c0a8809bb07ff121dc657c4764188c8e4511a0c8d07434221a1519dc0678033d033dc0cec068c03490351c0d5406cc036801a440d520d67034501ae81a9e491d03c43247c13de08fa47ff925190a28494b0808224e8553a88e74e49811782c54a8601ffe1c93045b8162823b4289d1ffc1c9307fd2d2cd0890492503d92144024de85ea249ca36be490423e911f68a27432121ba81bbe0e0f039c014a9140e479d02850285809248655449b832fc0b54048863892d5d84bd811a809d884c544e388e7839a289c99ab213e4e49c2398914e04f524742143491c0490346d7836b80dcc070d072301cd021cc847c4e49810051ffc0ffa5a59a81b018fe8847020b210840b022a9a11f488fb4513a19091ffc06ea070781ce00a54c79d02850285867240492432aa42a5126e0cbf0e49849bd0890048847fd217a88e5a845a2392047ca4731238246fc1104110c31dd0808224dc903520d23926cd5a080088fa447da289d0c82864247ff122fc0a3aa6a307fd2d2cd080404482412a36bc0dd40738245ca1428142c0492432aa24dc197e0488464b31c484d300cae02b02d4585374281c91728daf0e4983ff8904a3fea11f68a2747ff01ba81c1e32a34295219580a240510024921ec9124c10104e4991c7d11ac34b31ff50a2747ff041690da88dae436ca1b541b5e06da0383038dc1c760e66037501ce00e4847962340a2a789110488a5351813e04be6051d42642263d140e452566b50ffe18318ffa847da289d0b68864247ff02ab80a1a0515029521428142c0492432aa16a8392605b0638b0ffa8513a3ff8086404360433114644b9c8788433b233bd0cf28cf642561165c0b2a0cee033c019e819ee0d060348034dc0d4206a5069301a901aac06b6036881a380d3406cd03500a9208f4e04f50200a19051ffc04c923f621104110e31dd1530a3d3d126e481a241a2287c0a1c0c9643d9213800cac481546d7836b80dcc10e6423e2237c08b4041642328273d189c3f1e11f68ffe028ea19b44d460ffa6412a36bc0dd40e3e039c01249619a86e46305c72482da21c341c8c07340873281b00c808c7f42c08bff10bb42a9a0c828a07028c0145090266ee60e704796216d08fb45b3a16d1155c0cbf02d201281119e39e2447ba4e7421cc8c0e037221b951b9c8daf05bfa1b540dac06d8037501bb80b9a0715038c910c81c2c070e024921731126c846205438231c0a7405750553217902c2423e908a4888e022481221124c05050320a3ff860fa0f4f63e3814750cda26a307fd31f24192c86601863236bc0dcc0e46039a043998f66047c50360233c0f64845a0320227790c42098709d108fb5a39b6e38320a14348f7c0c965b71a116808f886e646d7b0c68513a19091ffc0cbf050f01ec98f668daf070781ce08f2cbef608028ffe06d701b9821cc847c446f81168082c84954232816787e3c23e9144e8ffe1a66811490892048842648137860fc3d3e11f68a2747ff02218110e101057df0f4f8513a19090ce20ce60cab450504dd821bc09ea441421ff09f006698c501684931198c790996875b040063b211dcd19dc067603460a92072288d07433c0359c8eee0ace429e0102508851d9e0800844818ee91d9c204c34181acc2fc144a70253c5490868d433c035ec8eccb1dd1526a14d02af43ffc0b4a2b3e0d6a86b64677019e01a0c068d15242fc184dd0221c229423ed144e86e40383011f1125e14aa8a33149a0acc86b5435b233b80cf00d0603468a92045341a850d448cee033c01a301a0f1c2e11f6b364092505ad0b2c2289d124c2895239d814a90a14265b0f5104004513a19090a3c0cd7032aa32f90c5007e44533013d40a9284c8429e11a28320a221865548d064683a33b80cf006cc0348b91383722373d0daa06da0390b5c78320a253808922a7262f283419192c8cee02d22a57863fa1901168c8632513508fa4320b179465548c96468322cf8c00ca921c8a43ff815ce1e720a884702479b01e781e4c8adf4b970ffe237d21e380f20079503cc83cdd1e7518e20b68864247ff11a250b940c36030f030f80c400651032901de41f0c07d403f701fe00b8405c5032601ff10fbc8adf04dd914648d2246d84219041690da886d50733031f80ffc84f88c7908fb634f016c916cc8b3a236281ff918fc8e66439aa1cd90daa06d8036d01b500e1c0dcf047ba4e7823e413e04be613fa2350a36bc0dd40a276293297390cec8cef433ca33b80cf0067a035281b241b3c06a4034701b34549026a3235203d9d536a86e4436a838180a2008fb4c0422518278c19058aea4570192d08fb4873225188cec38f98bd8c42306d7817a80bec43fc037301ff91ece847c427c0116a2d7c23e9144e864144f3027e809f407fe62c60f6787ff11a0515be07dc07c781f680f7046381f7508fb4513a19091ffc0fff0557118ed092209fb0280814080ecc07b607b703ddc1efc0f7f03e0a3e1c122e0c9e03dc226ec8a3246482326227980a4a09fa04fb813e88c8092d003e323d594b9c85b245b3297cc0cec86794e9f233b80cf40daf035c01b240d9a0e3a135182d1988148576162d0a274cfea36bc1c1f1906144e8432082d21b510daa0706232004fe82954289d13cc09fa03e3297ce293518c88c6ac6378a59455f144f07b503e8462c87ff01f001fdd18b2144e8ffe03b483b7c0ee8455f1ddd0ffe22b483fdc0fa40fa607eb81fb01fde0fba62cb917b41ff4c611482d21b511b5c86d9436a836bc0db40e3b073301ce00e4805b245b3281b1e85d18340b648b6662edc609871db17b10daa072140d908fb4321317ed192e05aa0fa71177d0daa06e803908124940d804981f10047c847da19090caa85a222f8a81b11c8c939d46d782518f8e423ed7a16be2022de4388827c45d28200a38f921c48daf03868439908602a9e0d9886ce4677033e81a0c0d1f62d106e40386023dd22f011f21cdc8738439d21b541b5e06da0372036b81bae975e11f6864244dd914644be645b746d781ba81c7c07382294216c916ccc5bb421902d380caac5b842d101b54092486e404a308f78513a3ff865788606169f10ca1ffc0dae03730439920b4047c422d110490c82c52652e7219d919de86794677019e00cf406a1035281b240d48068e03668a9204d464575064b2311c0a0c0c7744e7a275c28ec23e9144e864147ff0279813f404fa07fd21ec91376451912f9914994b9c86764677a19e519dc0678033d01a940d920d9e035201a380d9a2a481351915d4192c850622b821475167cc00216ce8c5f1ce2231dd097cd92616ce8c470283031dd0cb4863002ff0b7f8513b158c8aba8a5607cb03e7e2afc289d0faa0fde03fc914790a4b145608028a2742da314b114bc0a5f07cb81f300fa20f8f44dd9146427f42d74229aa3ebd13cc04fa12f981eb18a4c843212e7215450cec8cef433ca1c3519dc0678033d036bc1b3c06d10366838f80b648b6645a382ce8eb74b5d08a508faf46d7813e04be6070d02a8a10ca293514747a3a43d88a3d447c88c508fb62348642995f45229c8dae569129ea25624de9c93144aa253d7e0cf500513c289d0a4a2a450de1451583602c46519f4067c4b9d12d002d922d993df61f0746d781ce061f6064256b3109b84dd910504f80086f21ff04fea236c2f7c1376086f89c143ad1d8f040045b3a3ffc129c094f05178a921512a068c4346a33b80cf00cfb0683034dc1acc06b806bb01b14855c853c02a2829dc0812aa6105bfa2c5d08a2bcf1056302aed5edc2a7a5ef9441421ff10ebc891e8cee033b033fc1a1c068c0349034f80d6a0d7a03660a9204d4639144683a1a150cf00cf7033f01a881ace0d9f06a7827b8080088fa45b3b12b0091088860282912dc08128534045f010690a9289765b730b674224014f061b4308842a4a2dfd155e0558208f2311c32d42d9d0c828449224f214f00a928a6705bfac7e5155e0558224f8756064b4303984cc100116ce84095b0f211080a680a77187602dfd09c008d704bb018945f468514139d040047ff834181acc0d7617e0a2538129e2a48544a81a350cf006b606bd8cbd80812aa61029a0c708228c23ed0c848be702f890b7524220e4642d922d991b5e06ea039c4464873701b600e5caaa209eb11ae875a1ea66578367e684906ea071f01ce00b648b6657792129177ecf5791b5e0e46039a445a85ef83fec0fe007c5889f05b44320231fd888a444e02d922d997a168e6e436a8395d56b510513e0419091c768e3f436a81b601cdc072e032aa32d830d419090cd00ccf02d92402030cc10050b688ffe02b0910b914be053007b701f300fa20fa643eb0289d137cc2aa11f686424374039b8825416d10c848ffe220da30f8187e07fc457301698470ac3a50b650e3b471f21b541b5e06d4037301c3420b47d5a1ffc43f103ce01f040fd80fef12eec40983602c46d88cc11c43d943ff8875a3d3e16ce854a599ba2a5914f4597e723831ea46ae108c082bc3f385b3a263d099084be23a7040044532109409eae6fe0d58b2dd5f7708fb471da38f90daa0daf037401b980924846e11ef438b482d23358200a289d0b688ae621e5212c409640f1f079703cd853348525051f018383d0804d9437d237d90daa06d6071d816c916cc85a84d05311987690a2753a626f091c7c852539ed0e574396a1b541b5e06d4039081c3420b4108f40e508fb4513af47427f412d00de1016c916ccaed34e7ca7559122e09f7082d223bc262e86d946d781b680e5a07240847b01b9379a1104088408860443a85e858726f483d22221e1c6c4fe96b0c3ff81dde8ae60ed9074e43a0212b18454be1871dc100511f68a274457811600ed88ebf42d3012b008f4a0060b650400447d234180d10089f423b211d51176045c02120127080a416543c24cd580a090d8a144e84ac082ba5eb87332399d0e6886d5036b036bc0dd02682071f0a67c5b343f39e7fc100108ec8475420c010250848084f82330ffe07ff821d81cfc0e8603a403a5c0ea40754475701d651d6e074e52eeaedb83a524ef8593094084c0824f7216ea658a052215c08610858621a3b0d2086b24357618b07f087ff8d88c3aa43ffc869407f643e290d30114e8684433d01ab860688a77868304a819a08f1687ff8163a19f50ce877bd0d001dee07f0075d81f1462330832549c1522862c433a867707bc1e7fa12a17d850cc21904100111f48fff022a811580ee48596075f212a0431c11d2080088fa47ff810f00ea8b2aa4593034190d088e9f4677019e814cc06be035709f0054b43ffc8634859603de0f3fd6233082e8614b2fa028c8c466052c23e90c828fff02cc016681f9c8b2602cb03efd0f088a6602541b2d997d0c465379c100111f48a2747ff03ffc85568454022a822b8120e04840242839fc0ec2076603b483b7c0ee48774077721de41deec2dc076ba2b984a0424f7216e899617f5a0b3a216fa14944c122d52536022fec0b4204b403b6a299934049a314d7279364d9216d2856c08a746832341d0d0886854677019e00cf40cf7034c81ad40d7c0d86036601a700d5c0d4f05b3a19054f803d0205bfa29dc0a9284c9184b81335132e8c9642ac030380aca8cc6033101998178c89860a3b05192157a1af91afe8cee033d034ddff8c9f01975c3ffc0d5a06b9532d05b4432123ff81ffe4274430f030f80ca00651032903adc1d740ef607c301fb80c980c9f03fe21fd50ffcb11920a581f7915cc40a5447da289d094c04a8152421e290d188d1e44fd033b819ee0c7e46b301ac81ccc873442aa81b541b5e06e80737038f80b648b66485e82ce809248abb42d0829983f2c3ff81ffe4268475701ef80fd20fef47f32c464829607dc45733d1d87ff109651d0c0f1e03cb01e711e7cb11920a58289d4f8041684253012a07de6be56080088fa45b3a16d10c828ffe07ff908ad10ec043c043d021ec090c090e073f01d201d2e075203aa21d651d76b2aa46832341d19dc0678035a81af80d98069c184b81335192c8bfb05ff02dfd0bb8422d03a722b98590605cc45f384fe96a94303814ee2b3a842c87b507cb8c4648418c223814b08e616a72d8084a78fcf10d188d1e4677033dc1a0c0d37069b01145549a84c9025c899787ff03ffc83ba8b2f07bb03f3d0fd887f1588c90828814a85194de74145047d2289d0b6886414453a34191a0e86854677019e019ee0676034601a640d6a06cc034881a701a9e04c9181a2c25c132e84cd42ee029dc137c0c965b1c03038668ab099071da38f90910c14a436a836bc13cc072102e622f9c655826980fc104004320b05e90bd441a71ebb8229d1a0c8d074342233b80cf0067a033b01a640d6a06cc034e0359c0d5c41b159a6306ec09923034584b8133514ee0c9642a4a30380a680558143f0ace8200223e90c82859802cd02aed0a6805450204a112208cc16d11ffc0fff20b423a980ee00f7707e723f5d830e1fc2094c094e04a781464833e07f003e28c6fd373c23e90c82c19160cd2140196bcc6fd11f4864142cc016640b3440ed0228a112206a416d11ffc0fff20c209b9d1d4c077007bb83f391fae87d945f3817c57cd43ff81ffe0749076701ef10f808f6f45f3817c415cc419282ce874907530c464814a894e04a78146454909f1a0346233b81a0c06ac06b3011454de6b455549b2c9d79dd0401447db054d115e0458024703b380ee0077c588cc15a8513a12980950fa5e144ec0a54253012a01d7e89fa1ae6847a87ff105080fe007c503e303fe96232414460a2c0a5820030479822a84480417840993e031bf8513a26f97d342d9d8164c10d1ebb8229d1a0c8d074342233b80cf0067a035a81af80d3806ae13e00f40842408b7f44f78279c824c0a2747ff8f3b91eee0fce5e8f07d9847d229dc79dc84800483104650890bcb2116e273e0c828a77208c83259181cf4aa11f4864142cc816682b3423e90c828c964244212550ab4056543313d28847d2289d0c828fff025302538129e04a8028c9039913f6050003de2cbe913f404004513a26f8602a0f6f607681145089040ee435f21b0119dc0cfa069b819f04bb2265e4f80cb5e1a0c86844677019e80d7c06ae13e02f39847d2289d0c828fff205aa16600b32059a07bb83f390f0889fa04df0c0540fb2c0d44224014f205c4ccfc81a027c01cfd40c8820021af90d808cee067d035980cf82f3b1577040045b3a9f0016fe8a7702a4a14d0081290064677a33b80cf00696035b0263d177e1596655485664bfe0d06988c89f0065749bce1ffc07c007eb8d44d623240a5428c8a9210d188cee06830114508909bce593af3be1ffc0fff1ff201ff00eb2075a077703bbc0f3807c003e083e981fae07ec07f783f9d1ff4aa562047a2b7881009776144ec08242930a67d0dd086ea46eba1b541b5e06da0733039180e74cf7a80d48adf195f0c4646a26844818b70caa91a0c8d074342a33b80cf00cf7034601a640d5406b506c301b300da0069c06a78a921eae41001144e8b6747ff03ee94a0c2502082b881b040e4905a03c4212a013de3d274447100890a4a403b469ba1a711a74869e4677019e00cf40cfa033b0357c0d7c0d2e067f01ad00aaa402e05bfa2ff8096c3516055fa13151674042505b3210251c76b4591c7d3d02201c2ffc833cc2d9d80520b7f601721a5919dc069902648265d096a87263eb6840045b3a2ef8084a5cd208028d7f433d01a6809920997425aa1c79ffaa100111f48b6742da219051ffe0d37434e234e91a768cee033c019e819ee0676034081af81a5c06a6067f01af07fec0b7f42e682ff8096c351602e627e054d008c1f02a1025e8084a1fc64225210250a1a047e020d2147511760caf167f3fe516cf3d021ff8235fd0cf4069a4ad70b6745bfa12d0132e84c9434ca1a6919dc067a034b019e46ec27d6e080088fa45b3a19051ffe3fac1fc2a21d80878087a043d81218121c0e7e074301d201d2e075203aa23ab81d6e0ebb4573816500bec3fad1fc601d010950089f46832341d0d0a8cee033c033dc0d6a06be036601a701a9e30970266a325917fc0b7f5fda0bb6c3a74190515be0c0e0567a19980cc409ef0a3b3f96144f0400447d2289d1ffe0454022a811581cfe076103b301da41dbe077243ba01de41dee8ae702ca017d87f163f935fcaa1499eb9cfe307f243afa5db63b5e15be08a74342219e80d1409ef11cf3f87144f0a274253012a01d7c89fa04df32af8513a3ffc7ebc0fe603fa81d541dcc079803de01f381f9c07f65e7fa17d8094c094f02540a9210f0ca5e303462347913f40cee067b834181a6e0d361fb2a2b780ae43ebf51170a274cfea36bc0e5a04c90266a26f8f8fc289d7e6e86964697234bd19dc0678033d01a300d32069c03420fd110e880ec6078f03c7c0f2c0f2e079b01e781e7cbe7f1f928e45015cef9d60b1a3f381fa022b9de8ecfc09094c094f02543f2383da83e5d524410057e0223ee15cef5ca7dfe86be46bfa33b80cf40d37034701a687e0484a604a7812a04bc63f101f928fc8d1f0c07ee54910f1e03cb2a489f88a2b7c15ce3f0b1f860289d7e2889fb03a483b3865f487c544fd04fe80beccabe54908f771f6687f092eebf0e83df01fa55244fc2c7e14beae0fe33ebc1f5f3f051524227ec0e920ece5df90ea603b803dddeafcf5dd2b5c22bc08b011ea15ce0a275f4321298129e04a8028c8978c7ae43ef2479f2a66913f43bee7a3a0a275f7203ebc0ef807f103e301d787a8c8f164292828f80a4409f726850a2742fb0fb6d13f60749076701ed41eec3ec865f50a275f5a22b7c7d783eae1f66a1d281d9e078044fd067f51b5e0e0f09fd10d48513afb1d1d4c077003c2227e9f584a9210d188d1e4677033dc1a0c0d37069b01145549a84c96907040142da2297814be0ed607b701f3027f4bf827d628ed607b725fd9f573ea584df2eee875fbe91847da289d0c848654075381dc4091a078544fd13928513afa750e940ecf03dc21e0113f413fa39f30401447da289d7d2888af022c03afd13f43e2008f50a275f47a27e80e822ed31e0d13fa1f458bb4c5ddc3c1a080288fb440b024587a0e3a7a7aee3d260453a227d15be088e02c6be7e82ca0f3e9eb90f9c5144e8744076303c7c1e5c0f36079f23c990bec3d754292af9882da219097cc88bf605fb817f01fec87dc42fb018591cae86d503891f219f2c0f9800fe207c67c5908fb5f2da12440bec3de97cab3e5942fb3de99ef5be38876b03db85ac83ebe11f68a2743212f8e10a020502050301d28122e0c9e03e321ee10bec3e3a04df0289d155c052a562f838390e108b66436b01b600e38072e15aa8b468513a293daeac289d7c56852005238293c095809571f162b5080bec0ebf03a0aca283be3d209f1401df00ebcf73a080288fb4513a17d87c2a881702450f8383b641b910dcc8dcf436a836bc0db40e6e071f01cd816ccbd0b0b650401447da289d7c1a8816048b03a79137cf41e144e8b6742da2bb4c137c32af1eaf23c191b5e070d072301cd018fe86405efa2173459380baf06278f46516fe8b6642d92f4e10a225fca080285b442e621798179e061942a822a9d083aaf9a144e89be5faf0a2745b3a27980a4a0526051f0f7710fe2aca644fb017341ebcbd3716ff040142da2f75514bc0a5f076b03db97e94f7340fe0077c03e301d787a4c391417698fbe8513a27e813ec3da6047da2d9d0c84bdba1ed62281809681f5b4264225e8177c3034456f894490c1c1ee216ce84b40fada1321177c0b7f581a22ff86a2c0adf03b629a010c1c0b3a20193d995ec021a710cf00d071c8a2ab9847d22d9d0c828598025a07d6d09908bbe05bfa2ff86a2c2ff8456fa680820022d9d7b008d37434e234e919dc0678033d019d81a0e0d461c8a0bb4c7a7c0f0643d6a2dfd0968126f4fada2e7812f604e8445d040985b3af40816febd3e456f8bf051a0c8cee034ca56b847d2243d7b5c289d2fce8a4f59450a2742da21909155c061e061f019400b84064c03ff217d80c7c8e67439a21b581b5e072a039681814aefcbb4c3ecc23ed1c7cbba608008b674320af40816febd36428d014540992309704cba3259096a04c404c303038081284481b11229ec73c48cc6178d0a2743be01f180ebc0f164256026f85e14cabe144e852604fb0f4e15da6bd371d1d07ad425f1f5b820022d9d0c82a12058470dbec177404c90204ac25c08900c9642b42dc580ccc1476113e8d064683a33b80cf00699034e256b87df21d7976dc26f97cc4289d0b688b8f04df2a458513abb6c1f7c89be030d2b5380e58872e436b01b601c7e0b6642d922d3d3414190918fe864043342ffd82da2b17c58c0ac7242e02be685ff012d8267413e5b2543ff81ffe0fe607f3a1fd40eaa0ee603cc03de80f9c0fcf027abcd98513ae6d432142ff80974133a4f80040047ff815c0114eafbb181a234191a0e86844677019e00cf40676034c81a700d7404c904cba12d408128a7a532d0a2747ff8eedd0d7c8d7e46bfa1b0162328cee033c019e819f40ade056f815c01a0c0688034b034dc0d4a0d8706cf01a000d04069406ab0363c0da2068e034d01b340cf80fb65df601e99137e04004200a2ab80c1c3c3404c7a25e8792c908f4391239190e4886d606d781b681bec0e26038801b640aac3865020b220b80812897b021289d0d113e8897022081571e40c289d0c84b9194290819c00ce406554737239bd0daa06d6072b837d8185e84d944dba267c111c089f5e278110882441001080288fb4513a19091ffe0aae04bd02138789e908f42fb01c850e448e46439221fd90990897b036a81b581b5e06da04b383d7d1b6c06ec06f7038981cf606ea038801ce00db20510024921558082c850a04d3a309c180c06555d02a149809f407864473a758008b424da144e85b4432123ffc723285240338019c80caa84c844bd839b91cde873844b383d7d0daa06d606d7837b81c9e0e4604d3a18080b988542063785e982002100511f48a2742da219091ffc0fff0557017a87232866d029081490149c33494338019c817ae06554304039b91cde8738439ca1b540dac0daf036c037b81cae0e0707130393c1b5c0e460388830bd0aac06021c3281731082cab2042a1020b8111c0ad74204a227d168e04410443012210a7c3bf844bd025ec0bd28c6f1ebf08fa47ff81315085489670467824e811ac04d04dde23d7d09aa69ca080088fa447da289d0c828887044fa1324137c060e184b83259777a85ea1ce50ef2c098a84b50204a223c0910892605070133517f60c2f472ba1b540dd006f4037d012490a24e94a080088fa45b3a3ff8084a0bbe04bfa11290c1005f042870317c127c26a3199d040044c7a1321084a04b52091058965fb0401447da289d16ce85b4432123ffc155c09be1cf4a2b7815be057007db2183876a8866d0290814a4669286700339019551cdc8e6f439c21ce50e74a5f3036a81b581b5e06d8036d01c301cae0df607130393c1b5c0e46037b01c441bae108f02ab030bd70ca0bfb020b220b876ac07a64301017310bb82b2042a102dfd111c0897056ba1249124c3b7144bd017a515f62072420e85508200223e9131e86964697234bd0d308cee033c019e819ee0676067f81a300d5406c203420365808128488429f0227d0c4a042a455b011a0342e175274a4b9fa40090a2745570a9b85b321c7d1d270eac075c83b061d94aecf00c328e57436a8263d73f406f2070f01c481a5eb01942ab019e80bb8ecb6144e8aae0847a17c80e448e4644c7a1b581b5e0d2f46f3038980e20067a02ab01a1070ca3a524edf3ae98513a19050c848fff055701e99736685f60847a1fd90e42872247232263d0daa06d606d781a590d308e570713039ec0e2007380677033dc0c308556036603658180c392a5351819550a40e8a616ce8641432123ffc12f43a24433b219e519dc067a068301a580d9206cd02642eba40f4cb9b342fb0423d0fec8721472329a8c0daa0daf072b81ce074b61862132c088702650227d111c136a16ce85b447ff82ab80bd439b3430ca221c1cae872d436a836bc4be60e1e038901c841cdc073403fb215587594897a05df0e1a416fe85cd0b993ac81d5f301982da21734096c05cc4262aac811a5e888e033d01a1044fc289d0b68864242ee0173175688a26032aa313c163e190274a48684433d034bcfadc1001080288fa447da289d16ce8fff051f01488750485ea1cd9a2658110e3a524265034191a0e84d944db233b80cf0097a04470225c112c0676067f81a300d32069c0249210590992092604170e72809108409580ca177808548468046b01e1909f43d7e080288fb45b3a19050c848fff1d2a225e8744884d944dba19d90cf284ca444b8225819dc067a04cb0e46509248416434b01b240d9a05f60847a1110099087f64390a391912ce26a3036a836bc1bdc073804d3a30180caa8cbf064b2474d16ce85e140e73a4f1d22a2658110e04ca53f318940d0906f4437aa1bd90daa0daf036c0395c1c8c073947070641432123ffc0f4cb9b342fb0423d0fec8721439123919131e86d5036b036bc0d2c8698472b839ec0e700cee067b818610d980d96060309a8c0caa8cbf064b2311c18ee862e73f90a2745b3a19091ffe097a1cf782dfd73f407a65cd9a17d8211e87f64390a39190daa0daf072b81ce00c308bfb060301955144c09b744470e7ed156c126f49368189596dc23ed0c8490b6424b0e7f10cd00ad742a682a5c42342d583364724c44fc221c096c0bfe026421a591a5c8cee033c01a640d3804c909990401425f025f84e869048444b26c187ff8e71c66ac07f65cee084800bece6ce08008b674667215a10bc0084f14ff0b6742f50e6cd110e08a746832341d0d088cee033c019e80d32069c0697813247394301945df1f5b85b3a17380ba013324be639b6737f05884d570c5f050f013b518ee89c60a3b08fa44c7a1a593e34a8e64677011f84dc8844254b7097a736306700339065587ff8e4643d341001144e8b6742da219091ffe212003d32e6110cda05210338019c80caa8e6e4737a1ce10daa06d606d78395c1bec0e4f07230423c72560fb65caa218380ae4042504bf030bd114ca8e605bfa18080d0884c845d3017310cf4054202f4a1b29c92c2ab87232908f4390a1c891c8c86d5036b036bc1cae0df6071301ba80e20073802ab0e57472e2b95a7297040045b3a19091ffe0fb65caa218380ae4097b0212825f80c3088a6547302dfd180c0d06434221321726c1956144e8a3e0290392e97e0acaf81a0c84c84677019d9c8dc3ffc1f6ca6e4430701108136e904844470a38833b42d9d0c848fff1c9583ed94dc8860e02b909d0d08840618444703018114ca8e6032aa34190d08a0044ddc01321197e0cee033d02e980d9006cc0365018c5bb043ffc72540fb64e49afc18307015c870e40618460332a383170c77952421a310d1c8cee033d01a580cf20d7f24df363118f70400492b8b678513ae29113cc0a3e02913912856fafc19b718c969c81a3ffc15bc0572188c83ed9657c38d617e0a341919dc0676067f8e30d3926e37e08028fff05570c0e955620daf06d701c341c8c3645472ba1cb10daa06d6037d038780e240def02ab0e3b562328adf716338b3456f8caf871ac2fc14683233b80cec0cff1c672e30d111c2dc271bf1a2908130a2747ff81fd913f409f603c323d7d12f6362a69c90a2747ff8253c0950289503c3227e84cb21fda16ce85b4433b033fc7186897a04dba305c0b9885cd1bb08b7f8513a2d9d1ffe098f4262a97cc0ba007f645bfa27e813ec36fb03c323d7d12dc2cf42091040147ff83ed90c1c3865020b2d919080288fb42da2225c092484441c3d0e2002e64100511f685b447ff82ab870c68ade056f8c0e955620fb646d78183848922a6e16ca839180c328e57439621b540dac0e1e0389039b81bde05561c328105970e4387802492111070f405cc55902150870d284d50268284340844154a0c040977134f08fb4513a1448112e052a4250856e847da289d0c84850a050b012490caa889702d6056e82a1069c5420c8afb15af0a86044b056d85b3a19051ffe31191b41013d4703284a604a70253c0950051c028b0a9213e340786434621a351a3e8cee033c033e81a0c0d66036481b440d9c381f1862215c81f6cb8210228a2238549ab7635c118c065345205cd1a8b013214be6369842e701fd90ac80ac702b02e0a8192c8656059d81f85696cb14906d790b68667218b818fe873457c2ac5241b5ebd1216ce8bbe62cf04410221299787ff81618164e25e343f0a97cd355c23e911f68a2745b3a16d1155c378c422081108110c2997181d2aac45b2a0daf06d70379c1bfc070407230d9156c7c0e57439621b540dac06fa070f01c481cdc0e7a06f7815586fa685cd02e62305c6fae28e604532341919dc067603460412109108847049b812490a1437524513a3ffc089a097a04bd83d7d0a2009b74295211316c9e054203c3284190b0cd8661ffe088e18ee8ac807db42d9d0b688fff05bfa17700b9886021bce83ed90c1c37c344bd02ef8097c200419ada7438200a289d1ffe37af44470a96d0ada8cee054301a58082c898f44bb897cc134e87f642710147809c228a754cb0a27547302299098a8d064683a259c19dc067804d3a1a300d98069105038291c0a3c050a050b366f847d22d9d657c289517e0ac774510c36fb0824234194008848844bf033b8177406b519a6b6228200223e916ce88a746832341d0d0886854677019e00cf40cf7033b033fc0d18069206938351c1abe06b506bd01b300cfc0691035101aa41ace0d77036301a281a5e0d4f1b622dd5d089204480244210256ebe0b7f5bb1025b8262c2d9d177c49be4d4631de11f48b675a8b012e00990841a42e70249c2b042d9d6e2685b51a8b0dd40131e85d0098b0400447d219056e808c8602ff01581167c06590657812210a3a893f028706015085025fe080088fa45b3a19051ffe0c965b96812210b480a1f025022138081284b8020d213210b9c056042300b3f847d22d9d6e4804c845cf017380ac08927024a04e88200223e916ce864142e9012e00ac09048424a010a06e2c051d4332819982b4419050cc206620ad10400447d22d9d0c828ffe05bfadbe0192c860006070dbec0ad085a40333019880910851d424a015816df88bbe0ddc210642644db30262c2d9d0bbc05e2131f0400447d22d9d0c828fff0643019586dc21bb844c7a1321105e05e2170fa2d1c6dc60488449d8db604bd231da0fed0b3e0284049585b3a3ffc4be60bba02ef01fd90ad08b4702d2a23e9144e8fff049d824fc6a4e0f5f431b02c7c0a200c7f52fa35dc8200223e90832104845372d8894d30093b0911040145b3a16d10c82864247ff83ed94dce85550307015c854dc25f3181d218650fec8daf072ba39180e4c06d507370da6016fe85dc05df01731098a860204b386ebc20908847020b214e4176e8629062781f850caaa698065f8a96c6d2c325a16ceb516549308fa45b3a19055edcb51605bfa2ef80bbc04c54dd78412114dc842a428302cec4d3016674244232b8127414764f80367e17dd813d583342538129e0519152427c684e00868c4677034180d580d661a2a8a1f550e0044108a308fa447da19050c848fff0557018651cae872d436a836bc0dd00dde070f01c481cdc049242ab01955126e05ac065f812210adc8c96459f09a605aba04a203f0a1e19164e439a11f68a27425482558249433b9b1149a8c28ec18945bfcc0e94866d9160a8215b60b6886195b20861a995b065583010305c2e6416353a641b810dc286d5036b0395c1cdeaaa2144e8fff07e7a1fc509582d4e0f0b0594587d0b674320a317c0c600c9643110b7f9b02b627822081108110cd7ca080088fa443b810f02284163875dc2d9d19fe06be1486042a8200219d80d7c04095362af4b8200234190d088cee033d019d80d14292508130a275a5b236bc0e782fe55ae922d3c0b5a10b6450b030180c5032fa1a0c8d074342233b80cf0067a035a835e81ace06ae1afc8c22597242d9d14ce055e57b7017385c028b0f152d04004204aa9850cec8cef433ca19f1126e094e0677019e00cf40cfa068301a200d2c06a806b301a900d6206c004ddb5c6832121ce00e7c35ce0cab2c500b990a27580586428513a12b05a841e02144e873e1851a289818cca21e0dc88dcf436a81b680e420e6e039b3063847d24fe8512a08a6552382238093c049c1add216184bc689ef08eb0fff1ad08d6d41fcc07556b2d35b25522a2b983ee4100511f6b59642090209810fe091f024801d791d3c874545730289d557285f6028f028f966cc16d10c848fff030f030f80fea87de43ff217d86036afd80c7d08fb47ff8d639091c091e077321db15112cf7e1ffe35861abfa3db80f9807ce47c7ad6007d7c3ffc1e3e0f2e03cc23c991e7c85f65f31355a07ff8a65c51122fd71ab981fd91f6c860e02fb018650a82841a6a8e357056cca99f847da289d0c84b55b576983d1d556e05f616ca812495c68050a05b3216c90a54acd9466b813584d048619436b072c91b90fbe8513a3ffc13cc0526051f0d5400f8c07f647df21fc58454289d13f409f61aa32a178532e3548528407da9a9d293683dc42d9d1ffe0fb647afaa65c0c1c352705bfa71f412de09b744bd04c582fb0d48d16ce85b4542f0a65c6a44109b46d7839186a4e0b7f42e681731182e100c459d02ae912de86a216ce84be04c7a2eec4ef4be603d6c2d9d6a2c0b7f45372d469177c0bbb04ef351884c7a12f81dfc845e11cf0b6745cf82e9c26441001144e8b6747ff03ffc1fee07fc03ac81d681ddc0eef03ce01f000f8207d207d303f5c0fd80fee07f783f9d1ff4b4d044f3027e813ec078843d9212a0137631191a7221108110c0409552b0beec0cec8cef544a833b80cf00fba434b0355867bea7c0670b040047ff8b5e4114e8d064683a1a1119dc0678033d019d80cfc068a035d010251174096e023b210690a6c162a696684dc1a652289d1ffc0887430334c60513acdb809bcce0e08008a2745b3a3ff8657c04de07a7ace0d129e051915242cae9512a0409425a8c22d861c16d15ff885c065590ffe04dd8c46454ac34a042530a67d0dd086ea46eba1b541b5e06da0733039180e7433db07dd215119efc10011ffc345344a70253c09500a2f028c8a92166dcaa610f8d01e210d188d1e544a833b819ee0409467d834181a6e0d3604170caa90992088e1a4103d3d096a265e11f68a2745b3a49bd0bd4345b1a38014a90a14096e0262a2ef816fe8b9f020d211684ba83149092504014513a144868be8daf085b2cf200c808e66439b21b540db406d406e78105920b4047011ef040146d70439908e0105a0e0c8e0f436a836bc1cdc073467a127c0029a2f3197dd8ce0d67848daf072301cd067bc8e6e439d21b540db40dbb06f701c181c760dd710360100111f68a2745b3a3ff80c808c7f43108d08d4f8004f51a1209b9108842a614204a24dc0cec8cef4249233b80cf0050a034b035580a54898f428809c9c67b81eca5e72bf06080088fb4513a3ff867be0fba595f0bf051a0c8d074677019e00cec068c034901a881ace040944170110867d4052a4286814400a2407b242492279c124c101042248cff80b60b3f804c7a1321097c68a61ffc0b4702502160008d210e60f110b6747ff02ce84b5005a107e3a14d80ac08bfb02e70269d16fe8967025f04c5847d223ed144e8a07028501249126e04f504b701221117c13a20ac2cf7640d8c18e4bba91fa097c2dfe0800afc146832341d19dc0678033b019f8081284421036019091ffc0640463facf200caa8632195633c687ff018a01f8e85360230025b820d4100111f68a2747ff01ba81c1e0e3e039c0cd654bbaafc146832341d19dc0678033b01a300d2406cc034881025088433920295214340a200512051301ec90924b0a3449302d1c2020844902502233c08d2078849ce881b060c68e66439b21b540db406d406e790d5847d2289d0c8286424503828580caa90b6465f824dc192c8488445f2fc284c7a12f9381c10011ffc0f4f583da221c114e8d064683a1a1119dc0678033d019d80d32069c069781025099204b51847228b84cbc25385490aa61034621a3519dc0678068301a080894caaa0dd086ea46eba1b541b5e06da0733039180e74c18e111c229a54f61eca11f68a2759a9064287ff03ffc4bd033491fcf0b6642d92bbc90a240a262095093b0ad10a9642a5229dd7f24289d1ffe0675067387f6847da1909166c0b370b610fff058f07f6835621ab519dc067808032359c08840534157704005995a2f584d8a86c0588ca33e81374067c182e010250a68152208008b67454b215290a6830334204a17800cec86794677019e80d9206cd13518c7a820021ab10d5c8d5e4677019e819ee0676034601a101a2c04755986810255b02cc2611f48448023405fe99554100111f486ac46af233b819ee067603460345808128488445b0476820022a595d88bcee11f4890f077fa12a17b5c11200a78320f655505b44573818650c348554460b9efc821b0781823832a78282012d065ae84e64264a1a8519dc1a66080088fa45b3a21dc08780eb612f532aa867701a31524417511a5c86780d85097b23450887025a0265d2d8013220800869606b301b14131e84c8502b025ec097c1f3b34650401447da11346584044c420b2128995fc100510ac042e11ef311608031f1a4224a8e690902253c110e31364224885454384289d0c1a0a261958230b92fe614aa63f6289e15ce19fd46d7afe582da23919586c1145146c11426542ca6608c4105a197e0c0e12ec30a38513a383d7a343ffc62221d5265368d6702a28bdb9700c1ad41af4c222080288fb45b3a16d10c84b1db422081108110c088718ee8c870643c322a027c0c8e5086425ce4433019d90cf28cf6433e2a98519dc067a067b833e8126e0d6f035c01b240d9a0d6e036009a8c0ae8325157e5a36bc1b5c06e6072301c980e6008f7423e211c0082c846502108108008c40464024921ba10daa0dee192b82dfd0bb805cc430102edd134e865c0c590fff02e68189418f68b16429ab24f87ff8c4443d34100511f685b44320abf2d1b5e0dae03730391811ee847c42e6211c008b40c17020b215e508c40b3b024923259197ec40a08008b6744dd813e051cc3119144a81321131e84094427025f812f60b7f5914291c87ff8c4443fa42d9d0c82851c152421a3119dc06c90937a30dc0c3831de1ffe31110fe5320d44a70a921113c2a61434621a350a780cee033c01ab00d6c0d7b02a4a15658444100116ce864158ff217e40bf409bb043782299512a0d064204a33b80a7806b5159d086f04ddb1f482d20c0f8306828984db423e916ce85664567224ed7a3c100111f48b6747ff0a218114cafbb144a812211a0c84094677014f019fe06b506c7015250ab205664567224ec0b48289b085504480224aa619888b1a8820022d9d1ffc0fff18b701149626c25ce06832341d0d08b1191473033b80cf0067a02642263d0d980d67036301ae80d9426a3630b054945630bdb96ff41001129e0a2f152421a310d1c8d1e4677019e819ee0d06069b81ab00cf20d36188a0132408a2aa4d44cbac30d08320a770a930fff03f901fd01376040045b3a3ff81ffe04f8189d01e9962ce316e12e70c46408a2a8e606832341d0d0884c844c7a33b80cf0067a034601b301ace06c6035701ae80d942a4813518bce462f69a29425c010640bc20c7a463ba2c59188c0aee5b77040045b3a3ffc0812a00444bd82e980ba40ba71492231ed0ac0859e162d0676433ca33b80cf40d0603470a92022941001080288fa447da3ffc111c044802248c4f408128676433ca33b80cf4069003470a9200910892618a4812490dd4a5d446d7836b821cc8470020b211944d301f86144e864242890237821cc8daf06ef8383c0e7004a5429522d5d7de410d03e34096e0991313642248c4a508688546625aaa48434621a3919dc067a0683019e44b9c114608a4a120468325fa12e74100111f484480224810250cec86794677019e81a6e068e034d012210992c1fa19f4067c622926f1422102219436c23dd106e11ea08008867021a8409986b3091820022d9d14ae052c029681e89137430b844a70a9210d1a8678035b035ed844419090dd08dd7436a81b681cae073a61db08fb432122b9c211e92d016cc816c916cc8e4645a702d3c1b5e0492439c1f0c93610c2e85b3a19051a0c8d074342233b80cf0067a035f01b300d8406ca05bfa9b1412ec062502ea2c33c63bc219c0a780a671362af4985738c0e925a00daf02d922d993df67c1e18be05fe192d08fb447ba11f1119e0498025022d1c2d841ba81bbec2ba607c67f616ce868c43472347919dc067a067b834dc1afe0d3618348b7f8229234191a0e8cee033c01ad41af406cc06b38c1f1844423e911f6888e0224b0a682d30183815cc1cfc5f510488584182498249423ed144e86424375038f80e7005b0432aa16882d8248c6089205a40ad10a0f05ff84cd847d2c1f01576859e09110ae709680438c9c942d9d424084b505df04c585732ed3853b819051ffe05664567219902d2c289d0a2408de05a784a58244228380968265e0892428a08008b6747ff03fdc1e9e89ba04438bb2c114e8b7f46832341d19dc0678033b01a640d380409426482ff8097413325ac226f3579c88a782da2190918fe8640431a0319859f8173208008ffe1819a17b40a8c26c5435f235fd0d808cee033d033e81a0c0d66036281ac40cf8040942210114160762a47607b08fa433b219e519dc067a034401a38350e11da1b5ec0ea5edc06000abd0ac65f910642439681ce00c32861a4306a6c297f90b67820022d9d5e860b7f453382a590d5886ad4357235795f768cee033c019e819ee0a37033b0359c0d080d96063da10250ba204425fff060e0573061985b3a3ffc0fe407f416ff0642430702b9858be0b66430ca1cb53ef08daf065ba5da837c037dc1c1e0738180221478144ca976144e864244db2bd3029541438244411415ee6157a196e19560b688e46039a0af042e6426e8110e0bfe0453a34195fd4341e1374088713788229d16fe8d064683a2ff819dc0678034c81a700992bcb65fa0289e16ce8a6702a2814f17efc1d356ba4bd0c5bfc3ffc0f308ae72fcf2bf01610aaff937861cd21ffe07cc07e7a1fc515ceab920e9a2d741f5f0e3e02d922d99213685125de504411530a24dd7c842d9d16fe86be4677035985edcbeba167c12565b0c88a742212886849badca82952285832ac1ab10d5c8cee033d01a300d082d860453a2299393e088654b70fff02c8878687ff034181acc06c502282180179d4183815cc2b5e1ffe07f657cc0fbe85b3a1905089204a042d2015885edc055e42fc0c9682e622b9928142b980c1c24f70c330fff03cc25f9d15cc3c9a167e2aea144e86f8070781cb4216c8c06050b02699185c84d60a5506d50e3305b4473321cd10daa0daf039081cb40b988c17185d0400447d23ffc09108b3f434722bbc0cf4041a41ed0ac602aaa15010d6086781aad064142af2196055dc23e9144e864147ff03ffc13f604fe04ff027fc0e920ece03c683c780f6807b507bb01ef11ef607be03e021f081f0c08ff0241019140c900675177003bfd09580ae75e3d0a1659f70442029a0114121701526177e10aa0a548512216d0c06216d0400435f21b0119dc0cfa0356019f0152c853408130ac60abd0d07434229c950cf0067a029a0359c1a5e05494264229dcd14c2fec2af4221c266c349c5b1490064683a1a110a680678033d015251ace0d2f053b868a412fe263a27f42efb458f0289d5e1a89e6051f0148813ee09bb0e498712026848f6f434b22b7c19dcb62a11f6af0a177599fd847da190933fa92d00847a4e751b5e0b6642d9225180dd407380c042335c8254bb4c7b7c289d0f8a89fa02cb0bb901ede8adf04dd813d572d448c50b5460220a680bfb0ac108fb4cfea17d825a00daf05b3216c9213684a402d51231927b8b14058c08be720c908e6175d03dbd15ccbb520b1a0a275281093dc4d448a4f14cfa7c8d1c1c4fe975f4940849ee9a8a0d10868a4677019e8200c8684305b0400435f21b0119dc0cfa0683019f0c17410010d1406ae023aa213c2a5417802a0418380b1a2502127b9c778513a2b7c5ca0858604df026ec144eaea544f3014985cb4858803dca2b9c5d528e3b56c98e3f82d922d99169e0b4e3e53040047ff03ffc13de2e5a42c401ee515ce2d9914cf8ba19088408a74683a1a110d0a8678033d033dc1ace0d770363034bc1a9e0b3f028ea31d80990a120020c812e16ddc100111f68a275734a33b81a0c06a504532229d0a3a888e02240221c0c74040943d02b6545b322dfd4677a14280a3c067802492b74d0d4808cf0239013b83d543ffc1af42d8a4803216940d0a8448067b8353c0a3a8c760ddc06084c02c38f821c6426e1ffc0fff1529a33b85b148685467b8353c1b4e0cdf0a3b2dba03dca27bc144e89be170901f1554e02d4e17222b704117411da5c382e20447da289d15ce05f61717a33b854a689ba03d02b6645bfa850a02492438d1c7eac9c0908a1b600e5cb2be08008fff035a835e8200c844802350213c0f5485a5031b015a118fe8606152c873496e0847585b3a15a1177e6016144e89f603d5226ec54a68cee06a38401908d4097b09d92dc1023aab7ac23b419091c760e5702d922d990c32866a05a79f29868321a1119dc067a035f01ab96e4c3ffc1ace0d77059f8abb8513a19095b2a052a4289028983e520b66471da38fd0daa06d80390839b80e5c108f032aa301830d4100116ce88ba16e2233b80d422dc242240102519de867c433c033e81a1e06a403600b7645bae2dfe0c4a096f139d046c4318012f8276c7b78908c23ed144e852a428501249169e04a542d9245f86ef4142824942d9d4d8a054a454b229dcb2fc4019089009bb470d06884345233b80cf4068404ddad8a8300056084ddadb8853b8b7f96d0a34190d088cee033d01ad41af4068a04f78100116ce8fff023aa11d9117610064427811200b4a05684c02a16d417748012114e88a6422101120200c8cee0344027bd17141ba955628daf0723108f838321c210daa06d80390839b80e5c108f55510cee033d01a10114e88a64221011208034aa4c47d4229d114c88860224900682212a728200a16d114bc0a5f076b01f3054fab5d2114ea6f1068321a114f809b4e0c84a89802fb015410e18870d436a836bc1cdc0e3e03968426d0b648b66430d216a8e30c2b7815be05f64bfb044102210221850daa1f6110c08b7024aa1a450cf00d0703448114111ce888e046784a58573093dc30d4122108d2239e144e852005238149812ae2d4243a683b581edc07cc153e8a261562423e90c82ad134597816600b340ea603b801e501eee07ca03f401fb4533e86ea46d7839180b282d2c03d22b49515bcab125a5085f11651216b9676416d10b988be75a230b6742da226e8110e08a746832341d19dc0678035f0359c157c8bfb05ff02dfd0bb805cc45f3ad0a8573ac4d84bd09b782da2a67d0dd48daf0723017310c04b4225a10a67e088a269e0c8486e846eba1b540db40e57073301ce8185c8640463fa333c189e19560c1a19561a0eaa15433c022180b3c0d670ac104480235042a8200a2ab8089a09a64268a20f8222c16d10dd086e946eba1b540dac06da072b839981cf6073a063fab3780bcc30ba0c8486120603019550c6419b20b688642565f0b3204ef00619430d21731180c0721472321b541b5e0e66039c031fd199e19560b688e57439621b540dac072106f78173109a085d9134d06425657a395d0e58872d436a81b581b5e0e6e06f781cd0134c8c7f4603018c832ac16d10c848619430d218280bcc0c06063faac5432ac1909155c064e0b09274c94cfa1ba10daa0e5707332abe84f7ac8b82da238f91c7e8daf036c01cd00e5cb14a59100aae022689de10c04072c436b01b781bde0445134d0887109029bc53e049de10c040977039626900268c21d81cfc940a13f6074803b301e380f6c0f7e07c3826ec13de2120137221104088408861436a85e82da21909155c2c60472ba1cb10e5aab13036a81b581b5e0721073701c700e6805cc43202313d2144ac98321416d11c768e3e471fa1b541b5e06d8039081cd00e5c2c5002e622f9c0c808baf0c3505f1060b06199558a99f9623a21d81cfc074803a9016515624100511f6858d1572017d85828891f040b010380b68844d16192170057cc061942f30ae4d18fe8735436c036e821d416d1089a2c21473321cd10e6a86d506d781b600e42072d06dd01c380b98861a42ec22b282d2856882da219090c808c7f560d0186557ee186a0b688e57558981b540e422bff0b990401447da16d156c88adf15e92116008b2048e040b8afc057fc8e574396aac4c0daa0daf039081cd00b9886404627ab7a82da219090c32861a55fa0190118fe8baf065b0333d21b439990daa072107372a8282da2170057cc061945e70179818fe8e66436a81c642c2416d10c848aae072ba1cb10e5a86d5036b036bc1cdc0e16038681cd00c808c7f431902f3c0caa85504314053a847da1909558889fb050301d980f1c07b607bf03e1c193c2ba955dcaaf010e5a8daf039a018d063fc16d10c32861a42f302fec5728ab1418ff05b445570ac4c0c32861a45fd8ae510daa0dbb0378037b80e180729073301901175ead1e0b688aae15bd018650c348bfb15ca21b541bdc070a038601ca41ccc2af04320231fd175e06055089014e815fc15420e42ae320b688bce02f302a9d18fe870e436c073584dd827bc182e0b6742da217310b9a277803d0a221c424088a753788947516fe844905df0a398fadc16d1155c0e57439621cb50e5c86d5036b036bc0db00721038e01c340e680e3f05a30190118fe8b5e431a02bf84876173256022b3202fb023ed0c84ab3b450303b3c193c07ba43dc2ad5556268c1602a121068557018650c348c1615a221b541b7606f006f701c300e520e660320218a40c54060550891f0b82da21c840b988a6f0314819010e6a86d8038721c38200a113455888817040f01db10edca44912182b278200a23ed089a091f040b010380ea08e9e5224890c00bec043a5615061a558f284f9196c0721558a0640860b015082b6c16d10c848619430d2183048748baf032aa19011cdc86d51ccd05b4472ba1cb50daa0daf039081cd00b9886290c8105b442aa22a9d14de05421223817314874162f0e430401447da11340aec2af8448f82058081c2ae71d3d08fb43212abb5140c0ecf064f01ee10becab4a155c0e37071daac58200a113455888817040f01db10bec24491218243182da29d310bec0e3b471f238fd0daa0daf036c01c840e68072e0320231fd0c32861a45d7817982e642ab80c1c06194e3e826d90e58872e508322b580dac06d8038e038fc168c2d7a533e86e8436a8395c1ccc05f60321218650c808c7f4667a64b8200aaa3c47dc16d10dd4aab146d782f9c0be27e020dd086ea46eba1b541b5e06da072b839180e7406195541061a837421ba91bae86d506d781b681cae0e46039d2a8a847d226ec13de0475434421a2919dc067a034601a10114e88a6444301124244421f810fe0e9e4307071f44db416d10c84a77802e6217d80c32861a430526c282da219090c1a0c17109d065582c70faf87ff2a548288052a85b3a19051ffc0abb42af22cec0bf005d20c010adf0224845083e2a2c983dcc1b511b5c86d9436a836bc0db40e57039c01c911c1c16d10ada89b742f41e8e8200223e90884088620290655460309a682002845847d436bc0e5a18660d2412821ffc05941ff5058e1ff50ffe07ff81a940da40cdf351d0a6654970400544aa87e82c7016303f3417382af49ba447d42d9d4ce419060b68864242e40172417de0bf605fb82fe8194c0ca7075701d600ee8077603cc81ef81f3e07e903fc817040b88064d08d0a48441cae872c4396a1cb90daa06d606d781b600dc006e8037901be80dbc06f106f781c140e3806e603840a67c0b1aa81a110c059e022e04958200223e91a0c86844677019e80cec068c03450122108ea84764234022ec204c117023b4289d16cc85b2459d02d1c536007b154fc228f8080284d944db22178261484b444fc23ed537229d30787a12a009e80b4f024926045124c0499024d016840a1a09a607e323d391374088714f1a2b7d4d8c23e9114e8d064342233b80cf4068c034901a28091084690250211d511ce844902bc1f61847da289d155c29c4424481290128c0b464295211e908cc04650286296a00978134a080288fb4226812490930047c423d2215c0b4c04c2022604da847da10c8086c16571e1f08fb447ba11f108dc40560b4c1f7211f68a274288026d9533a894704f3027d809f4049247fb23c3d137605a1021b03f194d269a5211f6a899144f08fb4c08a251c2d94289d1df684ac2fcf05725327054942a52299858bc289d0c848fff14708a5e10cea05240338019c819ce061503fa83de81f9e07a647db21fd90caa84f812f9839b950e006d51473037b809908967134f040047ff8a22d513028950204a112051cc296e457387f5847d23ffc15ce0755077301e601ef40fcf03d32a46c526c84a604a7012a00a32048843c321a310d1a8cee033c01a000d6c0d7b14aa099654954289d16ce85b4432123ffc12f6181a4262a97cc0ba0096712f182dfd0bb80bba02ef015a1085488cf087324e740b4a8daf02e6232fc0df00738030101955142c269e11f4a8860453212210d08867a03450a4b513cea44a525284f804f78978d46fca49051be858612f1a11a023ac100116cea5f302642263d40089bb8042702e9947bc289d1ffe09e614858229952240f5f44fb0724c3fb42d9d12f6098f547ea13150ba00a7b16ff08fa4513a3ffc129c04a8024421e190d1889fa027d033b80fec8f5f52f9981a847d2a218114c84884683223590c6c23e9510c08a64244234190d088cee033d01a480d9006cc036509a8c18ee8631450f81690250434bd3e34867a04a7212b932d08a687ff82b9c7f341001144e8fff14448a22d512a0409422402b9c0eaa0ee603cc03de81f9e07a643fb23d7d0bec09f60288013d409c4289c447d223ed144e8fff073321cd10daa0daf0374037ec1c0c0e6e073d0383c09c228a7029521298510c08a6424421a11126e067a024921a280d74095603c3211a04bd2845e02c50475847da289d0c84850a050b012490caa8c670306819b1128c84aa0c6c31fe177e303e0c52173209549de61ffe0ae70f9d0daf1c1f08fa433b219e519dc067a068301a380910894e022488a687ff897747db49f0009eaa1f60c1a19b20800868c4347233b80cf40d06033c8229908901026080088fa45b3aa1794e4a28700453225383e34048844c7a1a314df041ba11f484480224907c8200223e90d7c8d7f4360233b80cf40cfa068301a380cf804884204a2538111e229a080088fa4513a2d9d0b688fff13e009c014e4a093704a702299111c049e0447824f809380409433b233bd0cf28cee033c019e80d100696035281ab00d700d56036881b34131e84c8539389c2412f4096705bfa17700bc404be05df8178409c41bbc42a4a15290cda0532053301618162e88e7422d09dcc4feca80907df21eb50ed807b803ee03c981f1e07d847a3a27d80a2006361408017310e448e47436b01b601c0e0dff4fef060205f3818a418fe8bb74733a1b58392c289d1ffe0ae6139b03b981ef407f647afa9d0d0c6c09f60288037d91bee86d606d781bf80e0804e109e127d1539b09d984fe211a14f7f05b443212395d0e58872e436a81b580db006fa0390837bc1c5e0e3f13a1a9d204e9827d913ee22fd817f404d21e9d05b442e629f5d27bc23ed4e9e190a080288fb422c81df10edc86290af908fb4513a3ffc1f6c8fbe43d6a3a780fb4076c03dc01f7013ec051013dfa395d302286d549e3167c16cf0400447d223ed144e8b6742da23ffc4e00893704a709c94114c888e024f0223c127c049c0204a19d919de86794677019e00cf40688034b01a940d5806b806ab01b440d9a098f426429c2412f40967139382dfd0bb805e2025f015250a948532053301618162e88e7422d09dcc4eec0fb647df21eb51d3c07da03b601ee01e4c0f8f07a3a27d80a20277802e6239191b5e06ea0c042255c2494180817ce186a4e14273613b3275e8513a16d10c84861e061f030fc1ece87fe43f2a15f113ec0e2f52fa8c7e8200a289d0b688a5f029801eb10c1c051037c308fb432129c6124220721439121b540dac0dee06fb01c684e86a74813a609d150a020a06026807a1847da1909166c0b3716bd0401447da21fcb9149cf80ef8940a144e8fff07afa18380a2026de080288fb52812116008b2076542d3018d8583c1005144e85b44259025981e7c878c4307013690c6c09f60288037dd09e08daf0e090b6742daa7028200234190d08a0044677019e814ce0676069781ab80a9284094214098f820022d9d0b68888f0204a19d919de8cee033c01ab01aac270a02e621771381c9b1d13442d9d4d46270445df81784dde42d9d16fe8a6702a005498200223e916ce9f1a02442263d0d189b984677010a012fc06ac30390a66152d0b674b3e26e7847d21af91afe8cee033d034180d1c08a744a70253c24449b91129c094f4dc108a74683233b80d7c9b5a080088fa4f8d01221131e868c4dcc233b8084a0d0608a308a7468321a1119dc067a033b179988bf2083830ca18690c180c1605fd8930d337417c417ce17320b6885d549b70b6745eb017b45bfc301832ac20b820b423ed427c06194b05818300924a620422f0a274321298254cb089bf065b819091c76871e436a81b581cdc072a12f9065585b3a190518f68c7a43120311816fe8c5e192d250e0c8305a60513a16d1137c060e030c21865424e85d502f285cc8443014140b3c08bf092b04a845c70688468b233b819ee0676035f01a6132cc99610c808e67439a21b581b5e0e3e02d9216a00b5208fb4fac06428200223e916ce86414267234dd0d3c8cee067d0357c0d680abf4296816680bf4155616cc85b242d42604847da289d0b688642509f017310caa9ede039d22d990db404aa04ab8375c249410010cf20d7f0204a97ccb99c221cb42433b8683497cc937c289d0c84a6391315a99094c9617e745b3214941c76861a436a832d91a2c23ed144e86424527812a812ae061a4249232d8f92423ed144ea6274513a38f91b5e073403202149526dc289d0c1805a8030ca2d790a4a09bf038f238f90dac0daf039501cd04be4190211f68a27530a8988016cc852602550255c0c80849248c40e668513a19091c768e3e436a836bc1cdc0734032aa19010a4a84fa144e85b4432129825149e0b66471da1b541cdc0655465b0313cfa1416d10c32861a509f02ebd21d41680144e86424f94a1955095405a93ed7040142da2297814be074d03e603e3d4a0c15420dac399e1b5e1cd225562d9e0b68864245570325c0c18061645d78605882d2072908c0b7f821b08e78513a3ff80cea06741ff50cbf192d0fff12ef81e19165c1fda0b2a05941e2d0ffe0573815c47dd41cd0320412d4204c2d1c2b4423ed21cc905a2cad06e8437521b541b5e06e406d713858200210d010cc102608028a2742da23ff8095a04b00258812c81d0c0761076303c781e3e079103cb03cb80f34079c479d8207c170e25b3452781494bf3c289d1376255e42f5017d81e7c84f812b005f9d147c05224b4908fb4557011340932111611f6864245570964009b286fa46fb21b540dac0dee071d81ca41cae256a437482d990b648618464b816a92a0423ed089a06110306895a90daa06e0037d01361111c044c449b8251c0b64871e436b037bc09a20f174443895d442408452421a021981a0c97e8214b08fa44a7828bc0910868c468f233b819ee0d37069b012d09fdc38ec16cc85b245a7823ed0c849f59022681b841bec942611f6a55b144f08fb4513a955109540957024921ba50dac06e106fb250d8513a5f9d147c0522047da2ab84a24860d129ea1b541bdc0e3b03948395c44ee0b6642d9218692c1617980302a12490932134211f488fb4321211340dc006fa0737013610caa888e0226224dc128e05b2438f238fd0dac06d806f781cb82896061a478ba2fec110e251d0228a11490868086604a787d88852c23e91a0c8d074677019e00d180699034e0122109920a0e099b0619426ca395d0daa1bea0cdc7c76144e844d0290012a8089813620ac209bb49df08fb4513a1c3149e68d5e11f6a4fc144f05b4432121840183e90da1c8c991546d7812a812ae7c7211f68a27472ba7c550daa04aa04ab81ba0249423ed0c848ffe126d22cd8166e0f2e03e603f580fd88fdf05af238ed1c7e86d5036c01c840e5c108f09fd0183830cc23ed144e864247ff091f90a020502050301d200ecc0ecf03c703c7c0f6c0f6e07bf03dfc0f828f8703e203278137c249849850b3a157d060e02002100516ce85b4430ca84191cae872c4396a2a180a8406d5036b036bc0da8072106f781c34082c85cc5039220b8422405cd0219041680f4287804443812a0114e8d064342233b80cf40676035f034bc08128b7f44bf1f5b8200a2ab8211e85f40390a1c890e4886d5036b01b681bdc070c03948395c1bec06d90307026d90c3088960302a1059421a054102a8a808908741005144e864247ff02ab846fc84a605238293c095404ac04ab89095104e0414022a039f80ec4076a03ba81dd81dde877a077b0205c103c0ebf521809124486485ea0847a1c850e448e46421b027bc0daa06d606d7884801cae0e26038801ce00ec88556030701861180c065542d40150456bc1c31485c1c360b68864242a10173124220721436a8395c0c32861a42b5032e85af417682a8416d10c84860c060b019550b98873846d78e468226810e9214c36dd0db886d506d781c841cdc072d47070541154f065545a3016a05af4100511f685b447ff02ab8089a0492437421ba50dd48dd646eba1b540dac0daf036c01b681b6e0dbb06f701c280e180e37071d8395c1c4c071a06d7039180e22073a11f308f79095a04b0025903a180ec2079103cd03cd80f388f3b03cf01030103e0b87077da111409a00f17421d010d813de212042f501551154e86194b0c814e90ad41f2916bd040142da2113414bc0a5f02068104008741546080285b4432123ff8155c238c07fb81ff00eb20eee079b81f000fa40fd707f703fbc0f108556021b027bc476685ea103603fe9476e8656032aa16a00c20238e056ba15b90b988a86044701734082c88a644172004911c21108110c2229470d05b447ff081c943000f4f51cc219584384844102210872519dc0d06045322238474005cc42a10307c2b6c10050b688c0704d3a25dc176c04164543055082da21909155c065542d402d79168ca38e02e6229bd0e1c1508183c2b5e0b68864248d088e0d187c0c3f470b1c93114d05a602a0858283212423c0c32a13e0306065582da23ff846e48b8f02e4017241fde85c102e20289d137c12113c9b040142da23ff846868a56052f0297c0a600b97074b81da41dac079003e803e990faa07d60206810403e2a235702a8a15410bd405f607d7a13e11ab48540fbfc289d0c84844d0219026f80c1c1f18030c28d1111cc04a8021d284801b6e8f46436a830181cdc19563d941e0a0c848ffe109ca19300cac2312421908cb81dde079c0c8a8415c42a0207242d3015040b6885515093a1758178e1732463e231d119288ca442a04112080288fb44578116118a41b991b9c8daf036c040b40e1c2a9e4638108f421b20c18200a23ed0e429915436a822bc08b006e4023c810d875fc1001144e8b6747ff0851845c28a57029681da80f2207d24c8a8415c3e2a21500847884f940e48a4604df841680f4487814443827bc095008a74683a1a110cf0067a06b381a280abc8abb45fd82ce83e888b66438f21b581cee0cbe462b0313c0f908fae42c40117823b410051ffc21a010d388ac50ec20ec603cb01e680f388f3b02060207c2fcea0c14f8a8854013cc08e6025408b210bd42120078ba301913441909089a061a45fd832e8180c0b66478ba38f9110e0daf0453a1b701a0c8d074677019e01abe0d6702aa815790a64043a0aa90401447da3ff844ce877003ba83bbd102e081e024522a282da22ab80a7405cc42a1055082da21909155c044d1139056c844ee86d50390884f90e58872d439721b581b5e06d8036f037bc1c2c06dc037301c341c7e044505b322ce8197405a0113da14c80a748bb604d381d91110e1f610453a12a03d843afe089a05544fb4a739821d419091c760e5705b3232e830d41909211e85f402f901c85242206d505b32395c1974060e0c310401447da289d0b688ffe0c8a8415c3e2a21501109a17a8211e206c07fb83bb80f800fd707f703fe909f0223f1090088e11e9e8441111ba2858150c0542020b2173112ee0c0704d3a37b91bde86d5036b01ba00e3c8526080088fa44a70253c4052848842011b988e4988a782da23ff80884088610148724c114ca22903c4241680aa285d602e622f1d09447fdc080088fa4320a1a200d2c06a504c7a1321084a10a94837019e52020867a024e012780d9a08e7464b219b809c814761ffc2072509f041681fee0eee07eb83fb80f1084a80200a23e9144e85b447ff027bc43000f4f450b087090882044210e4a33b81a0c068806b301b14114ca1dc02a8214c8083a04164423842a519de8679433c019e80d0406b1022521554093804754473a87740b9885cd0537818001f8e8aef15750c1f4251040142da21909150c054202a6010590b98841c06038269d1bde86f8436b036bc0e3c072605b3232dc5dbc10050cec10a9442381059083a05410aa1040145b3a3ff80a8208a742a8234191a0e868442990107419dc0678033d010590cec0d5f06b381b181a5e08470854a15540abca05603002173826443ff8095a0762079ba64543e2a108f427d0a2747ff014942fce219a44df0f378513a3ff8432c89be1ddf0a274c8a8415c42a02162103924168137c862e2e52229e19dc0cff08550a2747ff03fdc1ddc0fd707f701e21095009ef10c0013787a7c100108028b674443884810a8208a742a8234191a0e868442990107419dc0678033d010590cec0d5f035f0359c1a5e084702aa8157908128bfe025a82dfd177c7e06144e8ffe02f5081b0211e0ffa47fb83bb80f800fd707f7013e009bc0f4f50902253840529f1a2e6708fb438621c350daa0daf0374038f816cc85b242d120f587ff039f81d0c07594c8a87c54211e13fa02da218650c348c16030085cc8513a3ff842628e8603aca3adc3ef01f903f290ffe107a21ff10c1c84b2111c26da0a8284a20d08229a144e851009e305a60557016c91c7686d5070f01c480aac2b5e110e08a74342219e81a5e04c8425b012d500247fe0683416a42d9419d80d180409444784888200a84340aa88422041f84d08200a1070106c13421c760e5702d9215a830cc1005155c0e574396a1b541b5e06d4070f01c480e1a055602b6a2a9d0aa08856020e8416833c840982d484928200a289d0b688ffe0fbc07dfc3f2020c04256812c00964076103c881e680f388f3b02060207c2fce89e6029281488418288e6025401909089a043602a088344154e8619421d218303f2436de0bec0f3e4e49818380c8488a64453a2238088208870f42a3c5d0b5004d0432aa7e446f747b5477dc16d140d68432105aa423c0aa88aa742a107dbc0b9885d80c2d0b6742da23ff8155c0ff7077703bbc1e6e07c003e903f5c1fdc10571039217a840d80ffa421b02198086804f803c4242a50cec8679433e233b80cf40cfa036081b240d9a06c002a0815450a6405d602e621770178e0b7f503e0820d0daa06e4071b838ec3eac047c4b110b66832122ab81c3c07120737015583f122b5e144e864147ff013e80f64896f0312817510bfc78e2188e31de080285b442aa22a9d150c0542207520590b6905b447ff07e541fee0eee077783cdc0f8007d207eb83fb820ae200142f50150440ae84f807fd22f980bea1732403e813e0800864147ff01108083204b8025a9ad58e4f83ff8405208a7445321104110e088e07a7a23ed144e85b4432122ab8401004de032aa39b91cde8739439d21b540dac06d8036d038ec1c4c071106eb816c90aac05a902b6a1249183e050a02e622eb900cc2538129e1f1a0f8da4041131e897b20dd04014211010702a8c34190d088cee033d019d80d7c5e660b68864247ff02ab8114e88a64443822381e9ea008032aa39b90daa0dee03948269d0baa18120b5006103d0b0e3e46d786e685b3a341937707fe61ffc1fb2422081108110c088707a7a1504ff942dfd19dc1afa19dc06760346042a5111e4042080288fa4513a16d10c848ffe0553a154120b4041d03c4210590950084702160215821528676433ca27bc19dc067a068301a200d1c08a64808224dc09380475426f07f01147c05220fe32307c0c2005cc432aa1760176c0e6e44d3a1b546f742ab837c289b742ab237d90dac387e0b6890b646d781cd03f7205cc460f9e8f82da23ff814de05da07e3a19000b103fea0c82864247ff01504154e8550482d014c80f1084a80453a34191a0e9f614677019e016740d5f03660359c16cc855502af238ed0cb006d5064b239b8197e1956144e908f04df1f88832aa1b54737419090e428e46436a836bc1c7607383ee305a80cab0642430ca30580c1806554f74a36bc39c427bc262c39182e6419090e18870d436a836bc1cdc0e3e3ee30642472ba1cb90daa06d80737038fc0caa85a80b6506424306015a80caa85b248bf0e6e8200a23ed089a08af022c0205c08f410ea202412221a0c8d074677019e01abe0d673dbf04f5025a04c5836b01ba41cde412a11f6847c447ba126022fa8b66438f21b5870b423ed0da88dae436a836bc0dc80e3b0375011f1202a2d9a0b68908f02e62305830b416d114de054c02e6230582b6c1b0108128cfa0cf906424557018652136860c06d7819551c2e070d0737214e80aa086d502b5038ec2d9423ed0c8485a102d0012490caa8dd7436d073a82d3015042b642fec30d4108420b4337864b41ba8249462a4dd741a59300071320b50060c0e7e0ad7847da19091cae872e436a81b600dd00e6e071f904e82d10655855701134088a04bc09a105b446d701c341c8c105a084782a9d0aa88619430d22f380bb0173211f68a27472ba1cb50daa0daf036a01ba033fa905a04fb87bb109120498097212dd847da4c5d128c124a0b68870d07230423c0b98861a4f6f017600b64856a0aa1055515770642471da38fd0daa06d8073701cb80caa86010c350401447da4fe83d8e1ec20f6522098123e049003ac03ae8ee3c7b1514ac0f973d69079103cb1eb48f6107b013d706f0a0ed407703d691eb60f5c07ae938908f9f03f49eb483ec83e38f5a41f500fdc7ad20f6c0f7704dd816d10c849e1f42e502e58186c061e061f819400ca20652075b83ae80ef20ef6079d03e180ff005c202e281f79217c1e7b0f420795c144e919d44f3013e813f40f6743ff2724c393e1bf9444701698f42c1005155c06fa070f01c48136e855602b6a10c426142ab8f40c2ab80b52089702d9238ed0daa0e1e0389015582b74100111f484320433010d0081286764677a19e519dc0678033d034181acc06c9034101a380d6206cd02aa879783cac8daf08cea24dc0910844a04a7822182294289d13cc04fa04fd03d9d0ffc9e5546d7838f8f26c36b81c2e070d038c079310e5c86d8071f816982d941905155c0619430c217a817f61e22459d02d991c7686d50374038780e2405560f1a82bdc0fca8b3b03130325918be066e18ef0401447da2ab83c5485a902492231c08c4053a020b22a182a8c100511f68ad742b722a18112e041642310492855d214c80a821546080084014513a16d13a7a1df44256812c409640e8603b083c781e3e079a079b03cec1e4c97e74e9da183813f40a3e079f2136510cc0434037d237d9081286d5036b019d90cf28e3b072b839bc19dc067a05b3218611b3c06cd059d1d608200a289d0b6886424eef22fdc17f4075803bb01710234287dc4e8da395d09f40a3e036a870b90de406fa02050130826cc100511f69dd2420a022bc08b00e7e03b6274ed0c1c04320e7604798ee6a21d80e900e970e24074e847da74ed08641dbd0ed3a247c1d3c8401447da289d3890887e043f81100081c74ba0a20130a080285b443212297814be053007b703e3d0aa2860e038621c3539f806d506d782b5d1cdc0e3e0396816a016cc9c610c310400447da4b4016cc85b2459d02d1c3aac07b807db83eec1ede0792076b8219808680409433b233bd0cf28cee033c019e81b3c06d10366875e833fa8daf0375043450be8108f4390a1c91273a86d5036d04e5c0dc8070a038601b640924917d08f908fb4513a13e813f409f703d6a3ef93adc8daf0972074f909304b4e0c828642439681ce03ac006184303019a80caa8656064b2317c0cdc0a1e199d0641432122fec19740655465f8325919bc0c470283065a847da289d0c849cf9427d028f813ee1c4845030245c0c1c1c7d04db21365112c1d3e46d781cb40c3285f20847a13090e4486d61bcd12e4262f077107971bc28200a23ed144e9d1f42090209810fc087f02200247c0eb0040e074f2183838fa1cfc04db213690ada851002a1013091bcc8de7436b036bc0e44108f205b1ce60bf3873d43a2a85b4432121720194e064d09d811a1847da74140f700f8f096802d990b6499fd46d781ba821a2908f49cea4e5c27249049216d040142da273e514be053007b70183839f805a615af06424389271a87134616521a88e0f46d799fd8200a23ed082808af022c01dd80ed8847a430701b910dcc86d506d781c840e5a71de08028a2745b3a279809f409fa051f0148813ee1c9244138105008a80762076701dd40eec077a03be21db10eca860e0e3e8724c393e1bf94447026dd12f41cb20453a6f74110c1cbb4447842b10cec867c4677033e80d2c06c00955098f847d22d9d35d2048844c7a1a390bdc067a06bf8b7f847d22538129e044e024421a310d1c8d1e4677019e819ee069606b3019e41afe06b20937a131517ae6a4e080088fa42010110808a288a744a70253c089484884341219e0346c4acc5b3c23ed0c849c7644fd828180ecc078e078f83db81efc0f7f07c381ee11eac87c64307071f4136c888e0dfca1108e1a41be91bec86d5036b0395c0e44108f0c33040142da2190938c084b1025903cd81e4c860e026ca1be91bec86d5036b038ec1cae0e6f05b3216c90c3085a8065d065582002712c0fb80f6f07c781e481dae1342434b234bd19dc067a033b01a300d081c4c44a702299114e888f307f18af11f51c4643b481dd020ae191537a504004200a16d138428806041701108385c10570c8a86f4914be053003da810400b8c060e0dff823e926ba845144a70253c3002341a080285b443212172017ee0bfa08d0a395d0daa06d4037d01059112c26da0b6886424e0822fbc17ee0bfa03cc81ef80ff211a143d8a3fd937f28e57444701b540df426da080285b4482b8645437949bd2452f814c00f2007b503e801f54082005c603d62183837f2888e02b6a6f851c4e84c246d78de7847d22d9d37da894e04a7812210d18868e4677019e830348d7f25570b674dee822991a0c86844677019e80cec06be069782dfd0bdc49be136e856d46fd21b6838a4100117ae04be0ddc06bd5131e88a6434b2223c19dc0676081312d0082d0423c0b64904442d481c351b5e426e1f5e105a084781838208886194386a36bc396c23ed0c848b36075381f3025a02d9a0c82851d46670141864b410011a0c86844677019e80cec0d2f0204a25f84c7c1108dce423e916ce98b90d69216e00b6a1b6f0dc106e24371e04c844c7a25f83730048844a78221835ea88a7425a8341d36546b8a0d18868d4837233b80cf00442068301a08089411460d2c9ae9467701298129e068c354b0a2747ff03ffc0f7887c0477fa12b0c2bc289d1ffc0fff059783a980ee0079607bb83e5c1f9c87e907eba1fb80f5c87d943c2219d415ce04ac31750400447d219051ffc04a80d94a16600b340480032206d2c099086964697234bd0d308cee033c019e819ee06a906b381b180d080d1604532229d0884088708032180008480aba423aa239d0af029ba08008ffe0d9806bfc131e86964697234bd0d308cee033c019e819ee100643548359c0d8c0684068b02299114e842404438239d0c00045e05370aba820021108083208a7455da341d0cf0359e363c84420453a341d0d088678033d0359c1a5e04c8425a9ae28200223e90c828ffe07ff86bd511fe0645032406bfc131e86964697a1a6119dc067a067b836181b1c10064342035381b4c0d16045326a3908480cdf4304811d50c742f1a0800897e0204a401919de8cee033c034180d04044a114d0400447d26ba4131e897e0204a41b80cec84884677022181a0c229e11f486964697a33b80cf4068c034217fb8200219051ffc0442020c8229d1a0c8d074677019e01abe06c602aa81579157686580c0104004d42a34191a0e86844677019e00cf4067603460357c0d7c0d670345034bc0990898f4d14868c808128425042706a88357284a835190a2747ff03ffc354a894f044306a4d1d5e077503cd01f401fdc87f2478721ec127f406750573813e80b2a48b211f490104c2b8488847d2289d1ffe04a60d4606a5c35268886024421ef109583bfe144e8fff03f9212b078742d9d16fe855502e902e9c2af423e9351619063512239e09fc09fe0a3b08fa4d43022dc24443dec937c1001321a8cee034b035980d9204c844c7a259c12f41a6c0453a2299088404250204a33bd0cf006820895062e09e50c1602a1017a50c32967d1c9d04004513a1298129e04a8028e06471317e98570347234790cf40cf7033c835fc0d641a2908372109408a28441044384fe834641a52433a9a4e87ff83f980fea0f7a34411a3f0d25a1fe0936c16d10c8499c64d10215c817ec0bfa08d0a3d3909a4872c436b0def847da289d0c848501050301e010f428f564268213e81bde90d4436b0e0e847d22d9d0c82859802cd01fa016fe85d205d38aba820022d9d0c828442025c0106416fe85f802fd055e82002211c084a045142208221c27f41a170cfe17fe8513a2d9d0c848fff033a829380ce00672067381fc80eaa0ee603cc01f381f9e078647db219550fec8b7f42b901ce1174c0daf063da161826c8439a0b6899b80ce3215c833ea8f2e05c3996b85b3a3ffc33d207f207e782dfd0c1c05cd030ca65651cae86d50e430a2745b3a16d133ba19d145c30173416fe8eaf03ba83c3909f4648611f68a27432122cd8166e0ea703b881f300f0a85b1427d016548714289d32b2999a4390a39190b2806d506d7837b81c76073833010b6747ff83ed90ed80fb7079303e3c1d3c0f0645738165416fe8555096819a985b3a3ffc0be805f602f9066981f6c8fb7079303e3c15ce197f05bfa1554242205d205d3865245b3415c833468f2e32d708fb432123ffc33348b36059b81f301f9e92110b630a2747ff865650e428722472321b540dac0daf06f701c181c760e5706fb01ce03304078643d3213e80c1c0510026ca1861133c14aa144e997f0288197685b3a16180b2a0592078b23c381e0e8c7b43120b7f8513a190916cc85b242d40195524628cba032f013e8134e1dfa08028a2742da23ffc082a04b204b301d101d8c079843cd01030171c0efb43c622b980b2a04fa2ca9191e0bff22d9d1ffe05720ca421f390fa0078242ca82dfd0aaa060e080621748174e0b3a15750a2742da219091ffe05cc460b015080c328e57439621cb50daa06d606d7839381cdc0def070b01c340bd2862e031a831b80caa992c03d322858180c269e3250858602ca831e878b41005155c100c4553a15410b40041d0a750595081c2415c82d4423d0fa049b61ffc0fee080821a390cf4067906bf926d8513a19091c8c908c46d7819c419cc07380cab068c035f0641c114e894f0c5f9010847d2289d16ce864247ff82ab8110c08870808262fc114c888e0c768122113f60749078f01ed41eec07bc47bd81ef81f0c0f6f43d5263703d04289d16ce864247ff82ab8165e0ea603cb03ddc1f2e0fce43f401fa40fdc07ae43eca1e910cea0b7f4573026fc0c1c051002e6863110daa0e57030c21865180c108f4391239190dac0daf071301c400e700556032aa16a02b7416d10df4072104dba13042e6423e9144e8fff0253012a0c34413e8c2d4100111f48b6744af01e340f28080602028132120dc0d2f4244219e8129e0886034208a7820022d9d307c18800c448627912bc04050264229f931021a5a080098934677019d80d1806aa0c38229f90d088428033d16858200234180d2c098f4214029f91aac8678067781a34c384100111f48877021e0101008a28a7e4683233b83554100111f48b6745bb01788131e86964697a33b80cf40676034601a1030e08877021e0451847d2289d1ffe184142530253c095010104c2b81221165e0ea603b801e581eee0f9707e721fa40fdc07ae43eca61243c24165420ae108c30870a2747ff827ec0e920ece078f01ed41eec07bc43df03e181dfe8f6f43d5219d40b2a0ae7082b8423009f4105a08479038820026084c1741108204c100111f48b674240825383042182c45bb01788131e86964697a33b80cf406760342010250884229e08008a7e43552355d19dc0cfa034b01a540990898f4257097f8200210a0084c098f4a6808a685bfa299c2a4c23e91a0c0696045321145131e894f0221025ec83e423ed144e8e57439721b540db006e80384038fcbd1c23ed0dd417f909250ffe035a83638181e15a209108cee0d1907d5211f074603d8126f867706b58453a2218244423ed144e8e0f071f014a909342d9a133c132a11f68a2743212327c0b54066a0b05812490c32849a2f870cee0ced040142da23ff81ffe04150256812c0096204b204b303a180e880761076303c781e3e0796079701e610f340f3603ce23cec0f3c040c05c382e382ca80efb425405d84086c0a274bc8026f82f805e820e5c852a436c0708847da289d0c8497b0032aa39b90e7486d5036d01c181c760dd7029522d9909341798092508fb4513a19090b54066a026ca1be91bec86d5036b01c181c7606e9029522d990934124a0c8485b2471da1b540df40e6e0a8d86558697926f847da19090b540947032aa13611cde86d61bed0a27428681478147e162d04dd823ed0c848aae0bb42335c0caa8e6e4737a1ce90daa06d6036d037b81c760729072b837d81bae0b66424921684093209260793a13401e2e8605027b01178110e061a42f505c8519dc5c9a144e864242d9238ed0daa0e6e05130655847d2289d0c828aae02268195827f416be428681478086c16fd42f505c251c76871e436a81b580df40e1e038901b780dda0def02ab057501e2e844604dd0221c13de16d8449301688126c845a0b90a33b80d1806cc0244232592e4c17280b990f268204a12d42644289d0a20060e03c6215b908d2088e0473a227d277a1a2a144e85a42e490a2745a3814402e261e320c1c136a11f48d06034401a58114e889f4473a1321131e8adf024e010a4096a108a1e4d08fa434601a4809108469025022238089204da43070f26847da16c916cc967a02d105b61092489ba037423c5d0daa0dee289708fb4b6d819050c84873404dd827bc2db085a205b321c791c7e86d6036c037bc0e5c15d4030d23c5d17f60cb60443819001e7c8504025a013391a6e869c4677019e00d9806a60ae10c9686d7838f82b6a426e11f686424b63016c916cc967a065d012490dd086d506f70395c2ba8061a478ba17a8110e04f6280908fb4513a38ed0daa06e8028904928697219e034e423ed144e8aae0226859bc2ce886d806df81be40e5c061a42f505a20088a13b5078ba26e8110e168c436a81ba0092489370b3d016c90e4086da0384814a9140e04f6021b023e9096804c8434b234b91a5e8cee033c019e80d180691034e01a10091084ce4453a22dc156e1256144e86424383038ecb384289d142e05a22cd70d2f131f08fa4437812d009ea04c8434b25978697c1b5472bc17b017bc2dfe11f689470252059d10db006fc09b10a27432121c201c7e159b0a550a274321232ec1974052a45b321c250db41c8208a28d064683a33b80cf00d5f06b38155455f4299c5bfc33b80cf4068c034201221129c229e169e124a11ee847c44a310158513a56b42c02162904df023ed144e86424b05858b42136849246d781b981c2e070d0b1ba38ed1c7e8720436a81b600db40e6e039701c240caa8619466b052a847da2ab80b648b6642d0812600a7415c508f506d5072b8619847da122429b214ec0b6508fb4513a29182c161618024925884871c15e85a3419091c768e3f436a81b601cdc072e032aa183430cc23ed144e8aae024d0142816cc871e471fa1b580db0072a03970181430d419090dd08dd7436a81b681c760e57039d016c921201866144e95c40afea2918ad94289d155c044d0ae92168816cc871e471f238fd0dac0daf036c01b780dda0def039a01cb82ba80f174223026e8110e0936422d0231c1e4e8504027a812d02bbc09be0c35064245fd832d8099c8640069d23cf90cf4062606a304e88513a26fca25c23ed155c0492437421b540e14070c071d855fd0b648b6642d0014e815fe1542144e89be2b83066e0a3b08fb4513a19092b6415b4465d018690e5c86d80384038fc0a5484a40b650a274ac10b6683212197819760b664804061a847da19090bd405f6079f226ec09f014b90aa12325c0cac1575424484fe82b3486d5071d855fd0cbc2d9a144e8642437d038180e3207310ac4214780cbc09df05b3218e01c7c8daf0373023dd0a9a0b4f0b0b08fb4ac1816c9128e04a409b10a27439021b680e1248ca0c8486e2037201c001c76047a45b3232dc0b4009d6119d13fa047da289d2aaa8b4702d9238ed0e3c8e3e436a81b581b5e06e806f781b980924847a447ba285c08b408c702190512c1e4e8f174313012d00a0804e8426421a890cf034ba11f69546436a81ba0092485a205b321c791c7c86d606d7837180e020e5f0373146f837101b900e000e5e28df08fb4513a1909299e951a452301478125e152c024921ba10dd28dd7436a81b580db40e3b06fb01ce80b648655433504d9847da19092a4006554737239bd0daa06d6071d837d80b64894709b105aa02d9238ed0daa06fa030684d9847da289d0c84950005b3238ed0e3c8e3f439021b540dac06d8036d01ba01cdc0def039501cb80e1206554a81a1224137c53b211f68492449714ba847da1909155c044d024c04fe829d805b24a6c812490dd08dd7436a81b681b760dee038301ca41cae073a29b706424557011341c76871e471fa1c810daa06d6036c01b681cdc06de06f781ca80e5c0709032aa11149de423ed144e864242d5012900caa852a473721b5438344ef4697c23ed0c84847a437221b950dcc86d5036b036bc0dd00e6e06f781ca81c1e0e3e0396819550b648b6642d504f0424944fe89de423ed0c8494af46d781ba81c7c073802d922d99128c4e1e11f68a274557011341b8e06e6038101c580e300e360398023782836865609fd051bd168e05b2471da1c790daa06d6037401b780dda0def024921688142e144b078ba111829028887049b22fec08b408c70793a12d00a0806260267213a11a74867a1a8d08fb45570113416cc8e3b438f21b540dac06e8036f01bb41cee04924223032f9126c88c60463862d847da289d155c044d0a2502d991c76871e436a81b580dd006de0376837bc1cee0492450b8512c1e2e84460443824d908b408c6046383c9d0c5a04b4028201898197c84e845fd83519099c867a1a750c0609a308fb4513a19050c848aae022681688196e05a0032f032e8092489d60793a1ba1119c0626036a811f11b760dee03830395c0864044509da814a90c308f1742868181809680504026421a591a5c8cee033c034f80d9806d0035103259139c866e02702317c667423ed0c8493f945a7019551cdc873a436a81b681bdc0e3b06eb82d9909248498024d0126408f8843209fd013401e2e8887025a01410099086964697233b80cf00699034e013244cbc26f8513c23ed144e864242d9238ed0e3c8e3f439021b540dac06d8036d01ba01cdc06de0376837bc0e54072e0384812490caa93c209efa24b8125e4efa144e86424557011f10a9c054d09e7a29180a12050a062b8181415f4061842ba8333c2c14289d0c848aae0226813a8126c8c57022322be8137e05750295219a42c1423ed144e849a024c826f89de419e83424289d0c848aae02952134019ac06050c310a2744df8301826941221141c12560e5a93ad06d790e6847da395d0e5a872e436a836bc0db006d4037301c341c7e105a023e216c916cc894622f10721439221b540db406e4036c90d5847da4d91128c0daf071f05b2847da19092708936446d781ba81c7c073802d922d99166e049242d112de882d047c847da16d10c848aae0873236bc0dd40e3e072b01cb40e7005b245b322cdc0924849802d1011e90caa86e446e7219a80daa06d8036a01c840e1c105a0847815510c2c85d80c0b040146d701b980e1a0e46082d0423c8b1c289d255289e604fb827e8147c0522095e02d9d1376089f468321a1119dc067a033b01af81a5e12ef098804d09186c0eb703bc81f500ff012ac0ffd0401447da1909155c044d0968016c916cc8b370984a1224128c094702d504c5d1b5e0dbe037a81be01bee072d039c019551974061a42f50423d0990898f4390a1c9112ce097a036a81b6809b086e4036c8132920b409a7423ca1078222c10051b5c0dc703868391825a6905a25f70b6743a401d980f6c0f7e07c384ab03e34100511f692f7096ea126008f00492437421ba90daa0daf037101c301c8c108f02aa215e80842233a11f688ee047784b911b5e06ea02492168897442d9d17de0eae03ba03e7c0ff212ac1fed12dd447784b811b5e070d07230423c15fe2a9e0c84873805a706558969a36bc2136908f4390a1c910daa06da037201b64968c36b80dcc105a08f305b4471da38f91c7e86d506d781b600da80721038681cb820b411a10847818650c3485544553a2f380bb0484616ce8a56074b81da40fa007d507d7a26ec113e8d064342233b80cf40676035f034bc24de8bd702f70b7f8200a23ed144e85b44321248b114ac0a5e052f814c41d2e076903da83db81f2e07cc03e801f440faa07d604dd8227d1a0c8d07434221a1519dc0678033d033dc0cec068c035f01b300d220d2f03650353c24d4127546d781ba81c1e0e3e039c012490b648b6642d1012680caa8cd70a55070d02a8217a80bec0faf427c01321131e840045b3a25b88eac100111f488fb45b3a24dc0910925344a3011b80b6487ac471f2279c1b5e070d02a8217a80990898f425f025ec16fe84b8081306414871a1c791c7c8720436b036bc0db40e2f037301c340e12047a42a8211680bd405f607d7a13e024680495459d01678167c07c9464b22bd90cdc0621028ea331c63bc289d140e05120a550a2743212383c0e7012120a5508fb4513a190922d885ea02fb017c80be811d2424601234126e12090908816c916cc89460252016a821cc8daf070781cb40e70052a48d08197832ac16d11c768e3f436a81b600e42072e08d085cc82002100511f48c36075b81de41f0c07d403f701fe00ffc89bb027c0227d1a0c8d074342233b80cf0067a033b01a300d7c06910697812210990898f48f1a36bc1b5c10e64237011b41ece841644bd820b8204c100111f68a2745b3a383c1c7c05b245b3212901674052a450381255105e040944bf025bc5bfc100111f488fb4513a1909233a8daf03750383c1c7c072d039c043500b648b66459b82d1c0924892602d1012680a54850d066b846840caa8eb703bc83e180fa807ee03ff226ec09f0089f468321a1119dc067a033b01a300d240d2f0244212810990898f4427025b8204c16d10c848bf605fb8618847da16d10c848dae03730385c0e1a0e4608732416808f8917d08c38173117ec0bf706530329c0c308492472ba1b54374423ed0c84865103290193022f0049245b321ba10daa38ee08028aae0463811880a7445b6080288fb455701260092486e8436a838dc168c857a02328457c2a8c10052250115e46d7836b80dcc070d0873241680aa88aa7423e210840860105a11f488fb4513a16d10c8486ea0707838f80e5a10d402d922d990c32861a459b82d1c16740bf7030302fec21368492475b81de41f0c07ee049301268093009bb02952227d0a1a0d064683a33b80cf0068c034901ad41ace048842502233c21a2847a456f837390ad08560436c029d80a64070e0aa10400447d223ed144e85b4432121230091a0937087e016c916cc89460252016a821cc8daf070781cb40e70052a430ca197817ee10bd432aa2b7c1d6e077907c301f500fdc045046832341d19dc0678033b01a300d220d6702442439421f010261c7c90e246d7811b48734100111f68a2744a30129021cc8daf0707838f80e5a052a45b321869140e0b3a05fd81255083015821b5c435a108e10e205a785b28200a38ed1c7c86d506d781b500dcc070d082d0105908f884210aa906e6082d08f7847da289d2180190a11f68a2742da219091c1e0e3e039681ce016cc8619430d232e817ee066a085e842f8213685010281052a830707de847da1909091805a903ef06558342219e8357423ed144e864243750383c0e700492432aa1428144c14aa0800876203b50409820023ff81e6e07d208130400425681e44204c190515be0abb42af215990cb005a4192d08fb432121ba81c7c072d039c012490b648b66430ca16880cd419560b6885f202fa05cc847da4170321423e90be405f4083f8420820f68f1e03c8907c847d21d240e9841f211f48ece03b5041b8244423e911f685b44321241bc0910906e452b01ed81f2c0f9f03ea105d83da9064820021a310d1c8cee033d01a580cf204c844c7a12b8204c23ed0b68864244fd83dd80f7c0f8602e621c8520a6391a08028438021c8416847da19090da88dae436a836bc1c7606ea039c016c916cc85a802d4819550b44124a08008fff079781f34204c10050b688aa742aa21508150c102d46d7836b81c8c0416429c85cc8200a408c154e85544543040b51b5e0dae037301059084211f20c848e3e039681ce00b648b6642d4015a80caa8cba0c2d08fb438621c350e1c86d506d781b600dd00e3e06e7016c916cc847c42d481260249412210812868e433d0679847d23ff80f800fd709110a27433a8186516cc872e436c0e3f8200223e90cec068c0204a1ed00f941222

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18869 22964 == neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 100 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18869 22964 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 100 ||| neg 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = true) (b100 : f 100 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 53, 65, 77, 86, 168, 175, 201, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b100 b107

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 44532435656719)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123317222723171364021371016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 57728185999369)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 1515577))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 43435608825863) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 56630151012359) (leaf 127008023060679)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 42336231399437) (leaf 59929625469003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597)))) (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 52232641470487) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025113761)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 135805324288227) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (.fork (leaf 132507192107217) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 70926621024345))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607285)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4227457)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325761) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4407723) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 113261375242286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 113261912113206)))) (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116562057658446) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f18f528e3c62eb628f187038c3c6119220f184368fdc619922f7184968ddc61b1227718f12824a276e32d5115b8c2a1466e31e8511b8c36147ae338d116b8c7a946ae30a6d12b8c36e472e3099114b8c36cc62e3083310b8c36ac7ce33d311738c86c46ce322711338c320c74e3175f1538c7dfc64e3235105ff489c61a123c7185d18b1c67ba234718436891c618da387184e68a1c67562307185c4881c616523fb18b568bec67b6237b1868d89ec6188e3bb184e38aec63fc633b1844988ec63fba08829ed8c30045b63091b1ad8c5e6c4b630b7b1cd8c7c1c53632bd118d8ca2046e6121b185368fac619de2eb18b0f8dac63e3e26b191a88327a75630c011558c3424656333311158c90c479630dc91658c5fc4696308c91258c356c7163175b1458c286c61630d1b1058c366c7e630d7b1798c7c1c6e6334811398c2754766309f51598c5b041161333186f88a4c24663363106004f4c614da2d3184de8d4c614be2531847f8e4c646a20afe9498c3004626324311098c2fc47c632c311718c346c6c63085b1318c2dec74631f071518cd20464631ed51118c328478630c8d0bb84b0c63fba31809a18c5c841571243195e88e0c61a36283198c08c0c66902203185838ff46110e2fd1850d8df463e3627d1862d8ef462e3623d095e8c246c67a3165b11e8ca20410113dd18b368b746180e35d1870389746120e39d1850d8a7461a3631d1858d8874618363ed185838bb4616f636d1852389b4651023ad192488ab46690232d18f8188b4611063cd184ea8b3463daa34d184ee893462cba26909c68c7a9451a30a6d1868c285441a3165f1fa8c7d7c5ea30adf1ba8c36e44ea309911da8c36cc56a3083319a8c36ac46a30c3d1ea8c78f42fd92d5186008d5461a1225518b368e5461746295197488c546162a21518b8a8f94615de2e518bcf8d9463cbe2651846f8e9466f222a5192c88c9461a3622518bad8f14617762c5187038d146138e245184648e14610da285186368c1462c5a20518be48fe463fc62f918ba9830526f233b9113c8cd6441c0d3b9186848ae4610da3391863688e463e523d918b568b64653223591868d8964616f639918fee8335253230ba318c8c2eec432309c71f48cda4418292e918fee8a4426d230a930ff149a462cda3a9186038aa46120e3291850d88a4616363c9185838b246148e3491864e892462cda389185d18a24610fa3091863e85c0a41230a1b06ad4fc4614360c069788c30046e230d091388c2f5476230dc91588c232466230d5b1188c286c7a2309fb1688c78b46a2309f51288c2cc472233411056a4a4461802311197308844648223e11868d8b846123636118b2d8984616f63a119b108a8465102321184ea888463daa3c1187048b0462d823411865083102482309091c08c342450231ea51808c59b440230ba31ff0c5d6c5fc30bbb1bf0c381c4fc30c471df0cdb0457c3086d19f0c31b447c31f031ef0c220c5bc309cd1af0c24b44bc30dcd1cf0c31f453c316fd18f0c59f443c331811f70c23245dc30be71b70c7f5c4dc3171f1d70c2efc55c30cc91970c5f2445c30dc91e70c36e459c30c151a70c264449c308251c70c36cc51c30bb31870c20cc41c30a331fb0c5dcc5ec309f31bb0c30ac4ec31fcb1db0c362456c3092919b0c32c446c33ac11eb0c30245ac308751ab0c796c4ac317b51cb0c7cd452c30b1b18b0c215442c31f151f30c5dec19a92e6184008d9861212266186848e9862cda2a6185d18c9862c9222618f248f18610522c6194508d18610da246186368e186165228618f948c1862d5a20619b108fe861a362fa185dd8de86188e27a184e38ee86182a2ba18f818ce86152623a1863e8f68666822da18ff18d68610ea25a185f38e6863fae29a18b8f8c6862ebe21a185df8fa861b222ea186d98da86176626a184198ea8614662aa18fe98ca862ee622a186158f2863de62ca18fe58d2861b1224a193108e2865e4217009450c381c61433c211050c346c7e4316711b104bc8610023721868489c8616523b218f948ac866c423321868d88c8617763d2187038b486188e3521860a8948618da392184418a4861a8a312186e6884862cfa3e2184e48b8863c821f349b10c246c7d81262186e08e88678422a2184368c886187e2221843a8ef0278430c011610c301c68430e071210c286c70430d1b1410c306c6043165b1010c2dec7f83288117e0c31046f830e0913e0c5b0413a93bc186848af06125a33c1859488f063caa3dc18bda8b7062dfa35c18f81897063f0e39c186238a706143631c1868d8870618363ec18b2d8bb0651020a089b60c34244d833b4105d14eb061a122ac18b368cb06174622c185dd8f3061c0e2cc186238d306138e24c186368e3063e0628c184418c306112620c1863e8fd061aa62f4199a08dd06187e274198c08ed06148a2b418b228305266830d0911a0c2e8c7a83164916a0c30fc3fc535418f52895062ffe394186dc8a506132231418bd9885063c663e418b058b90618d63641842c899063e0a0b3c9d20c342454830ba31920c5d6c44830bbb1e20c271c588308c91a20c7f8c48830bc51c20c2a941829284184008c1062ffe20418f878fe0612be170097c0c20046f03086913c0c37dc2e013b8184008ae063c6e3381855b85c0247030da31ec0c21d45b0309351ac0c34d44b0309b51cc0c784c53031f2d04b14c6061a12218185d18fa062eb62e8187038da06188e268184e38ea0611922a8184368ca0618da22818f818f2062c5a2c8186a987f8a6903166d1240c7cf471030abd064e4a206180230818530882062cc20c409f80c7f8c5e03162d04644dc06100227018fff8ec063c1e2b018fcf85c0266030dc9046448c0610023d0184848b4063c6e3501845b89406156e390186c48a4062e0231018479884063c6616329f00c24245c0317ff1b00c247c4c031ebf06c44e8062fa62a018f818c80618da220185238f006163609069600c2004680309091200c7f4c700317731400c5c0460031f6f1000c267c1b11) (ReplayFast.packedGroup 6 0x317984c7885e61b863e798ffc8b9e6189636798525899e610663a7985198a9e6169632798fb9889e619d63c7986c48b1e612c634798b54891e6118a3879866982d9250f31ea5183cc2e8c40f30bd51fdcc7c4c5f730c2d1bdcc224c4f733b391ddcc21b457730a0719dcc381c47731e1b1edcc346c5b730b9b1adcc22ec4b730c7b1cdcc596c53730b7b18dcc231c43731f791f5cc7e545d7309a31b5cc7ddc4d7308b11d5cc27545573098f195cc2c1445731f691e5cc302459730aa11a5cc32c449731e711c5cc23dc51730dc3185cc206441730c251f9cc7fe45e7308591b9cc312c4e73083306054ece61a122b3985ea8cce61652233985568f4e675b22d39850d8d4e62cf6253984c38e4e616aa293987018c4e61a06213984238f8e6188e2e398f0d8d8e61a362639863d8e8e616f62a48951cc342464730ba3111cc976478732fd9161cc224c68730883121cc291c70730b1b141cc5eec60730907101cc30547fb31f2904364bf6618da37d99d0089f66180e3bd986838af66143633d98f8d88f66130e3dd98fdd8b766182a35d986528380a4bb30ba31cecc2a4c53b30c9318ecc31b443b3220104414fb6615260c6c976cc2c6c148d36d985d989b6614661f8a9d6cc2e8c55b30d9b196cc316c45b31f3b1e6cc301c59b30c091a6cc31b449b31f131c6cc30b451b31f7904584c366106620d984858fd6615162f59862c828e26eb30ba313acc2f5476b3089115acc301c66b30a0711acc241c7ab30d0716acc286c6ab31e1b12acc2c6c72b31f1b14acc5b1c62b3169b10acc28ec7cb31687172cc291c6cb31fbb132cc7f8c74b30be1102c4a9661a12325985d1889662d5a3c598f948b1663fc63459860a891662d8e3859850d836ea50b308fd04ec4c1663c6617b2902cc2e8c7f330bd517ccc30546f331ed913ccc2d4c77330afd0b814ae663ff23399869c88e662c963d998f1987a2a5b330c011accc59b44b333b711cccc5ae4533317b918ccc7ee4433309e51f4cc26445d330db31b4cc2ecc4d3308331d4cc28cc55331773194cc27cc45330dab1e4cc7bcc59331f0b1a4cc7e2c49330d6b1c4ccdfa451330b15184cc5c54413317a71f8cc7e5c5e3308ef1b8cc2bbc4e330b9f1d8cc5e7c563317cf198cc293c463339911e8cc24245a330d091a8cc7a944a330d7b1c8cc2dec5233177b188cc286c42330d1b1f0cc2c6c5c330d5b1b0cc381c4c331e5b1d0cc21b454330c6d190cc3734443320191e0cc302458331f511a0cc3724483308c91c0cc20a450330d89180cc23141391201986848ffa619622fe985948b3c26fd30c0113f4c59b477d30ba315f4c9ba467d3216911f4c30747bd31e1d16f4c2d8c6bd308e312f4c7f7473d33e1114f4c2f5463d31e8710f4c2e1c7dd30c471774c2bf46dd30e03068149ba62cda3ae985d18aba610fa32e9863e88ba61bc63ce985f18b3a62ec634e98fee893a61a0638e986238a3a641d230e9868d8d88241d30d091fb4c7e1c5ed30c471bb4c291c4ed30a1b1db4c346c56d30b1b19b4c306c46d3165b1eb4c2dec5ad309071ab4ca2044ad30e091cb4c21b452d30c6d18b4c2ca45e21216986848f9a617462e6985ea8d9a64d9226698fa48e9a63e3e2a6984248c9a62c9222698fb18f1a615c62c6984278d1a64c5224699b788e1a61a36286985fd8c1a6100e206987038fea63d0e2fa986238dea610da27a986368eea63c5a2ba986ba8cea6665223a994d48f6a61c122da9862d8d6a6143625a985838e6a6690234a894d4c7a9463531f5110d4c5cc47d530caf1754c2c146d531f691354c2d14755321b11554c2b64655317791154c5c8c7953097d1654c35f43c8534a98b36892a617aa38a987048a2a6621230a98f2d882a61b2a3f29858d8bca615fa3729864e89ca62ef63b2986818aca613ba1ed49994ca20446530c1b1e94c5c6c5a530a1b1a94c7c6c4a530d7b1c94c5d1c525308871894cd20442532e291f14c7bd467912e29866a8d8a6191a09ac9314c2f54745336211514cc92464530d1b1114cd20478530bfb1614c381c68531e871214c311c70530c6d1414c78b4605323c91014ca2047f930c1b17e4c286c6f930c5b13e4c5d1c77930c0915e4c37d4679309a310d848f262cda3dc985ea8b726141235c98f2d89726163639c98bbd8a72613aa31c98f6a887261b2a3ec9857e8bb26193a36c984ee8340a4d930d091d64c59b455930ba31964cbe2445931e491e64ce124599336211a64c346c49930e071c64c2e1c51930c471864c271c4193086d1fa4c31b45e9316ad1ba4c7f8c4e930c2d1da4c224c5693324919a4cd20446930d031ea4c380c5a9309dd1aa4c7fb44a9331491ca4c7b5452933e0905044c52617aa214994408f9262cc22e49860d8d92614362649843d8e9261af62a498fca8335264930b071124c221c78930a1b1624c7c6c68930c5b1224c5c6c5d81384986848a1266de230498594881261a363f898703821b25f130d091bc4c2e8c4f1336091dc4cdbc457130d1b19c4c5d6c47130e071ec4c7a1c5b130c471ac4c271c4b13086d1cc4c31b4531309cd18c4c232443130dc91f44c58b45d131fe31b44c32b44d130d531d44ca224551334811944c2c1c451308871e44c286c59131f1b1a44c316c4913171b1c44ca2041c11288986008c2262cda208985ea8fc261a062f09857e8dc263fda27098b2e8ec2662122b0994408cc2612422309860d8f4262c362d09850d8d4263c36250986bd8e4263cf6290985aa8335262130e091084c27547c131e5b1704c2c6c2ef536098684898262cda3a0985d18a82617aa32099b10888261a363c098bad8b0261c0e34098f4389026188e380984e38a02610da3009863688026139a3ff184648bfc61b9237f18b1689fc618123bf18ff18afc618b633f18f2d88fc61aa63df1850d8b7c6163635f1860d897c6160e39f18bbd8a7c6510231f19a40887c613aa3ef186818bbc62cba0afc9b78c30044de3091b1d78c596c55e30b7b1978c7c1c45e328811e78cd20464212cf184848d3c61a12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1777103ac35dc7f6b0de117dac7e846f6b33b50bfb49ed61066172a9ddac782c576b0d3305b94ced6100223b58f528f6d614da2db586d18d6d63ffe25b5843a8e6d61a2229b584288c6d61b6621b585d98fad610662eb585198dad63fa626b585458ead61b562ab584758cad6116622b58fe58f2d63d562cb584b18d2d6124a24b585fe8e2d61a7228b5860c8c2d6143220b58b808fcd62fda2f3584748dcd612fa27358f4a8ecd61a822b358f9a8ccd611a223358f68820b27a6b0a1b0fc34b4d6147a3535849e85fb24a6b0d091c9ac5ca4526b1f29189acd0d4426b32351f1ac2c6c5c6b0b3b1b1ac5e1c4c6b0a471d1ac5ce4546b0e030b814c8d6174622358bdd8f0d6120e2c359f6c83052686b0ba3121ac324c706b0893141ac3054606b0c6d101ac7eec7fab1f1b06834bf56172237d586d989f5617663bd584198af56146633d584e588f563f963dd586ea82cd25bab0a091aeac38244bab0b2919804e756174629d58f818c7566b8a3c6490eac7a947dab0ba3176ac2f546dab1fdd136acfd1475ab23a5156acbd9465ab16b9116ac5ee479ab1fb9166ac239469ab1777126ac35dc71ab0de1146ac865461ab2b95106ac91547eab086d17aac301c6eab0a0713aac241c76ab301515aac286c66ab1e1b11aac2c6c7aab16a916aac2aec6aab168712aac291c72ab0afd14aac340c62ab16fd10aac794c7cab17f7172ac30146cab0875132ac344474ab08f7152ac5e4464ab0819112ac309478ab0db3162ac34e468ab08330545491561a12385585d18a15617aa30558b56881561aa63f9584648be561ab63795850d89e56150e3b958fc38a052572b0ba319cac2f54472b1fe31ecac5b1c5b2b1ec71acac286c4b2b1e1b1ccac2a1c532b1f8718cac361c5dd1219586848fa5617462e9585ea8da5619922695980a8ea5610da2a9586368ca56125a229585168f2561b922c95938a8d2563fc624958b638e2563d8e2895850d8c2563c362095862d8fc5610f62f1586bd8dc563cf62064938ac2424762b1ea5158ac2e8c662b0d53118ac5fdc7a2b0875168ac34446a2b3215128ac3024722b0e09148ac32c4622b0aa1108ac2e447c2b0db3170ac20cc6c2b1773130ac27cc742b0d89150ac2aa44ee1321585ea8885614b63c158b2d8b0563c363415868d890562d0e381586238a05615fa0d02980ac2424402b1ea51ff2c2e8c5fcb0bd51bf2c301c4fcb0a071df2c241c57cb0a1b19f2c786c47cb0b1b1ef2c2aec5bcb16c71af2c5a1c4bcb0a471cf2c7f8c53cb0afd18f2c340c43cb16fd1f72c794c5dcb17f71b72c30144dcb08751d72c344455cb08f71972c206445cb0c251e72c34e459cb0a8b1a72c5a2c49cb08331c72c28cc51cb0db31872c7dcc41cb17911fb2c2aa41b112f6586848dd961746276599628ed964f4a2b6598c08cd9611922365868d8f5962cb62d65853d8d59612f6256585bd8e59658ca296586038c596120e216586838f99614362e65858d8d9963e3626658b638e996148e2a658fdd8c9963fc622658f818f19616a60c149632c342468cb0bd51232c21b470cb0c6d1432c28b460cb0dc91032c7e547f4b0c0917d2c33546f4b0c8d05aa49e961a123ba585c48ae9654b233a59bac821b2474b0d091ed2c2e8c5b4b0bd51ad2c5b944b4b17651cd2ccb14534b35c518d2c2324434b37251f52c21b45d4b0c6d1b52c2ca44d4b16ad1d52c2ab4554b29911952c7f8c454b0d1b1e52c5b1c594b165b1a52c25ec494b0b7b1c52c286c514b0c091852c2d54414b09fb1f92c33545e4b09f50f164dc963d4a272585d18ec9611222b2586038cc961c0e232584838f49614362d25868d8d496163625258f4d8e4962db62925855d8c4962d8e212584638f896148e2e258ff18d8963e0626258b568e89614062a258f298c8962dfa22258bbb8f0962fee2c258f888d096180a24258f518e0961b72282586888c09611522025847b8ff16131e2fc586588df16120a27c5840c8ef16184a2bc5869c8cf161b8623c58f458f7163ff22dc58f198592a6b8b0d0912e2c2f54738b17c914e2c2f14638b0c6d10e2c281c7d8b09071762c786c6d8b0b1b1362c5a1c758b0a471562c2bf4110532c585d188b161ab63cc5846d8b316143634c58f8d89316180e38c58fc38a316178e30c584368831659021f029fa2c2e8c5e8b0d631ba2c204c4e8b23051da2ccd14568b16e512ec4cd163d4a234585ea8f51611222d4591428d5162c5a254586368e516180e294585038c5161c0e214584838f91614362e458f0d8d9161a362645858d8e916130e2a458b4d8c91619b62245851d8f116118e2c4585238d116650a244586bb8e1162fc2284584dc8c1161bc220458fe48fe163ea22f858f188de16126227858fbb8ee163fee2b8585a28ce16160a23858fb48f616730a2d8586818d616110625858bdc8380a730b0ba314c2c59f4630b171310c2c2b647d0b09a31742c222c6d0b098f1342c78cc750b08431542c212c2ef132858fdc8a162450b0d091e42c2f54590b08c91a42c356c490b0b5b1c42c286c510b1e1b1842c21ec410b0d7b1f82c301c5e0b3ad91b82c7fec4e0b086d1d82c31b4560b0c2d1982c7e545c51230586848f4163d4a2d0585ea8d4161052250585c48e416547229058b5c8c4162f7221058fdc8f81611ca2e058b728d8162eee260586bb8e8161bc22a05943c8c81618da220586038f016140e2c0587038d016120e2405850d8e0163c362805868d8c016163620058f4d8ffe62db62ff98b3d8dfe6130e27f986a38efe618f62bf98b2d8cfe616f623f984638f7e6148e2df99bbc8d7e6181225f985048e7e6154229f997bc8c7e6115221f985568fbe62fee2ef985aa8dbe61c0626f9843a8ebe61a222af9866a8cbe61a0622f985c88f3e63f2a2cf98b3e8d3e6176624f98b988e3e6146628f98fbb8c3e63e1620f985a28fde63ed20ad897bcc22443e213779848489de63d4a3b7986d18ade6196233798f3888de612e23d79847b8b5e6164635798482895e61032397986128a5e63d46) (ReplayFast.packedGroup 6 0x28bd858e8c2f617c620bd8bb18fcf671d22490979ec346c7339373d8f1989cf62f5617ec9d9ec2c44567b0d89199ec26cc467b0a330fb94f4f676a20a6c969ec78ec6a7b093b129ec286c727b1e1b149ec7e1c627b1707109ecd2043e053e3d844987f8a5c7b09091b1ec7a944c7b0d891d1ec5aa465b92a3d988e836ca647b0909111ec7a94787b0a6d161ecff74687b0aa9121ec5aa4707b0d89141ec23cc607b1e33101ec5eac46a13fdd85368bf76187a37dd8fc889f761b663bdd84198af761b563d5099eec346c630123dd868d8311a7bbb0d0916eec2e8c6bbb1ecd12eec2d9c73bb179f14eecf74418d931dd8f708877610a23edd84748bb76176636dd956e8a3724dbb09351d6ec2ecc55bb0a330fe54cb76121222dd86058f3762c162cdd84198d3763c6624dd8bb98e3762f663a1c946ec200461bb0da3106ec5ffc7ebb1ee117aec25046ebb085113aec36cc76bb0bb315aec20cc66bb0a3311aec272c7abb166b16aec37546abb0d3512aec24d472bb1e1305be4a57618ba0d3498aec242442bb1ea51f2ec368c5cbb17851b2ec7e1416c9265d84848e97614da2a5d86d18c9761bc2225d86748f1762fda2c5d86de8d1762f7a245d8fde8e1763cc6285d859a8c17619b2205d8f64836227f3b0c5d0f1a4be761002379d853689e761b463b9d8f708ae763dd2339d84a088e762fda3d9d86de8b6762f7a0d349acec30544b3b385905834e6766de2362094cec5ee4633b1fb906c74867618023e9d85ea8ba767402369d8f6a89a7619aa3a9d86168aa7611821f94994ec59b4453b1e3b1e4ec2c1c593b0ab91a4ec7c641939249d8b808e2763dc20850944ec3424613b1f87104ec291c7e3b0a1b178ec2c6c6e3b0d5b138ec5eec763b090714e64ac761a12331d8bad88c76643a08c89e8ec5ffc5a3b0c2b1a8ec79ac4a3b1ffd0bda4e4761466291d8f7982722623b0d89108ec20cc2ee53e1d8faf8d2025c3b09e104284d8763c1a261d84e185fb2743b0851150ec27841b11321d86848887617763c1d87038b076182a341d8be4831b2483b29911c0ec354c3e05281d8b6c85962603b0d09100ec2e8c7fdb08e317f6c5ab46fdb0d5313f6ccb1477db08c915f6c7c0c67db17c91ae648fb618023ded8f528b7b62cda35ed8bff897b63ffe39ed84208a7b610d231ed8f34887b612d23eed86b48bbb616d236ed869389bb62e4e3aed848b8abb6162e32ed8b7b88bb63dee3ced86fb8b3b6141e34ed8b07893b6121e38ed85878a3b62e1e30ed8447883b6151e3f6d8b478bdb61502376d84c089db6143a3b6d848e8adb643aa336d849b88db63d523d6d99468b5b63f42356d8f52895b61746396d85ea8a5b65c9a316d9096885b62d723e6d8bdc8b9b63f72366d8bbb899b61aee3a6d86f08a9b62e0a326d9656889b610da3c6d86038b1b6140e346d8703891b6120e386d850d8a1b63c36306d868d881b616363fad855d8beb62d8e37ad8b4389eb6118e3bad85238aeb63fc633ad857e88eb63fba3dad86818b6b6602a35ad8f29896b6118a39ad8bfb8a6b6180a31ad8f51886b610ea3ead99da8bab611ee36ad84c789ab610a23aad85698aab6184a32ad8fd988ab616ca3cad869987d2a595b1fdd12564d2b63c2209909256c2424715b2b951456c9154615b17f71056c33247e5b08751796cc0546e5b08511396c31b4765b0db31596c5ecc665b0a2d1196c20cc7a5b1e331696c7fdc6a5b17731296c35cc725b0d8d1496c3624625b1eb10f78484b61a123e2d85d18b8b67a9a362d9f66898b63fba3a2d99628a8b64f9a322d8ff1888b62d8e3c2d8f638b0b61436342d8f0d890b61b76382d8fc38a0b61b0e302d860a880b63e063fcd9ae28bf36119237cd96a68380a4f9b0d091de6c2e8c579b16ad19e6c354c479b08c91ee6c7c0c5b9b35c51ae6c291c4b9b0c151ce6c2c6c2f7529cd860a8c73618da21cd8be4823227d9b0ba31766c21b46d9b0c071366c241c759b0a1b1566c2c6c659b0abb1166c5b1c799b0a471666c7f8c699b1fdd1266c7a94719b0ba31466c7c0c619b16fd1066c280c7e9b1e5317a6c5ddc6e9b17f713a6c3014769b0d1115a6c21d4669b08f711a6cc9543f213d4d86dc87a925a9b0d091aa6c2e8c4a9b16ad1ca6c5ca4529b1fe318a6c5ce4429b1ec71f26c786c12752e4d8bb28d93611ca264d93d28e9361a122a4d85d18c93617aa224d9ec68f1362ea62c4d8ff18d1362d8e244d85e38e1361436284d8f8d8c1361876204d86038fe36150e2f8d8fc38de3611b6278d86368ee3611922b8d85e48ce363db2238d857e88ec27b1b0ba316c6c21b46b1b0c0712c6c241c731b0d0714c6cdd64631b0a1b10c6c2c6c7d1b1f1b1746c5b1c6d1b0a471346c7eec751b1fe31546c7f7473a9328d85d188a361ac63c8d84098b23648ea348d913a89236104a388d8bb28a2363f42308d8fee8fc32411b305906b94fc361a122f0d99fa8dc363d4a270d86d18ec3617462b0d865d8cc36118e230d86dc8f4362e0a2d0d96fa8d4362c5a250d86368e436140e290d84838c4363c36210d858d8f83614762e0d85238d836650a260d84418e8361aee2a0d8b3e8c8362e26220d86f08f03613462c0d8fbc8d036131e240d8fbb8e036168a280d8fb48c03615b2200d8b858ffd63e162ff584198dfd6146627f584758efd62e962bf59c3c8258a67eb0d1b11fac381c7beb3fd918c04b7d61a1235f585d1897d675ea39f584368a7d618da31f5929a887d611263ef584648bbd61ab636f5850d89bd63f0e23b09d7ac342455eb1ea5197ac2e8c45eb0c071e7ac281c59eb09071a7ac286c49eb1e1b1c7ac2c6c51eb0d5b187ac28ec41eb08bb1fbac291c5eeb08c91bbacca144eeb1f251dbac329456eb0d7719bac23dc46eb17771ebac37845aeb0d051abac7f744aeb08831cbac59f452eb171318bac206442eb1f791f3ac7ddc5ceb0b451b3ac7da44ceb08591d3ac2b6454eb0a0b193ac28cc3e1522759a1a8f1d6646a2c75858d8d1d6148e23b0923ac5ae470eb17b9143ac7ee460eb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dd384838b74e3c3635d3858d8974e2d3639d3851d8a74e2d0e31d385238874e11063ed3857e8bb4e12b236d38f6c89b4e2dc23ad385f08ab4e199232d39fa988b4e2f223cd386d98b34e106634d38bb98934e121638d385458a34e1b1230d3862c8834e3c4a09389fa9c24245ea71ea51ba9c2aa44ea71ea91da9c2e9456a70d8919a9c24dc46a71f731ea9c2a145aa70a331aa9c23dc4aa7168b1ca9c20641a71295385d18c54e180e21538fc38f94e5b462e5384368d94e3e06265386a98e94e1c062a538ff18c94e1b0e22538f0d87b1a78a70d091629c2f5468a71fd91229cb04c70a70a031429ce64c60a70a1b1029c30ec7f270c0717c9c2a1c6f271f8713c9cb68c77270c6d15c9c21b46727088311c9ccb147b272d4d16c9c2bf46b2708c912c9c2f243db1399384848a64e1a1231938f528864e17463e9384488ba4e3d3636938f1d89a4e2d8e3a938b9c8aa4e3fc63293840888a4e2e223c9384148b24e2e52349384368924e140e389384838a24e3c363093858d8824e14763f1385238bc4e50b23713844189c4e1aee3b138b3e8ac4e1bc23313948988c4e17223d138bc88b44e174235138f508944e2d52391394618be02522709091889c7a9442270db31f09c2ecc5c2708331b09c28cc4c2717731d09c242c54271f0b1909c362444270a591e09c231419b12c138f818d04e3e7224138fc38e04e14361e3a9409c334c6505301384488804e19ca3fe386d48bf8e2e2217389bf1c7e844fc717051df1ca50c57c7085119f1c36cc47c70bb31ef1c20cc5bc70a331af1c2a2c4bc709cb1cf1c36ac53c708eb18f1c7f2c43c70dd51f71c9b8c5dc7099d1b71c25f41a6926e38f528eb8e14da2ae386d18cb8e2fda22e38bae8f38e14322ce390718d38e10b224e386be8e38e16b228e391918258a61c70d410b804838e12123f638f528bd8e14da376394a189d8e43463b6386d98ad8e17663363841988d8e14663d638bb98b58e1396356386d58958e3e16396386658a58e3f96316386ea8858e2fda3e63859a8b98e1a6a3663850c8998e66863a6386c48a98e2d52326384628898e2f9a3c63856c8b18e63ba09949a31c257419a924638ff18e18e193a286384e38c18e1a361f069031c7e347f4709d104f84be8e100237a3842889e8e1b663ba38bd98ae8e7e8633a3841988e8e3c663da38b4a8988a5b470ba31ad1c301c4b471f871cd1c31b45347089304414c68e2e5a092890d1c24247d471ea51751c21446d4735831351c2e44754716a91551c2194654716651151c362479472dc31651c5dcc694708e91251c20cc714708591451c5c2c414530a3904682142414708390fac4fc8e10662f238559858826e47169d05be49c8e10023b238f708ac8e13c227c29991c5df4193923238492858e27a471ea51691c29b46a470d351291c236472470cd91491c3174624709a51091c5fb47c470a19051c4b88e2f661f909b11c5c94140926238fe98e88e1ae62a23936185c0264471fd31111c5dcc784717011611c30441b11342393da879ca48470c011c11cff0c504709d51811c7b0440470ac10f6c4ff0e18022fc38fa08df0e16821ed893e1c5c0477871fd315e1c20cc67870db311e1cb70c3f213dc39e9e821425b8708011ae1c24244b8735831ce1c2844720129c38b368c70e117a21c38b5e832727d871e731761c5fb46d87083306d549b0e1b621ef09d61c5b0c3e192ac38f688350265870db31161c23cc7987358306c44b30e3d4a34c38b828216249871f07064e4e30e1b6216209461cc4041b1130c38f19823ca41870a6717214fd0e1b662f4385d98dd0e1066274385198ed0e13962b438fe5891f266871ea511a1c78447a871e2516a1cf1546b0535438f528950e160a39438fb4821625287160b18a1ca20c42871e331f21c5ecc6b052e438b4f8e90a6c870b5b1321c7b1c7e013a438f778a90e187e32438bef89b2244870d091e21c2f54588708c91a21c356c48870a1b1c21c27ec50870c071821c78b418d9204386848fe0e18362f83848d8de0e14362783868d8ee0e18b62b8386038ce0e2eb6238387048f60e66020c6c96c1c5fdc75053583964187a924b070d091cc1c2e8c53070a2d18c1c30b4430708c91f41c7f8c5d0708db1b41c7c6c178d26838b3e8220a75070a671541c30fc4905328385698258a45070b3106204f20e2eb608c89641c2aa469071e110fc84920e597a38838b4f8fc0a51070c0b1841c84745c7920838b1687f8a7e0717df1781c7bbc6605370385ea89c0e11223b0385f08ac0e2fd21ed89981c2e8c460716571e81cf7445a070c6d1a81c21b44a072d7d1c81ca3f452070d1b1881c5d6c42071fdb1f01c58ec5c071e871b01c2e1c4c0709c71d01c7964540722fd1901c2af444071f3d1e01cd20458070b071a01c5c1c48070a1b1c01c786c500709db1801c7e6c400737fd1ffec5c0c5ffb0d5307014dff6180227fd86848eff617462bfd85ea8cff6112623fd8ff18f7f615fa2dfd8ba98d7f62d5a25fd86568e7f6563a29fd84648c7f6150a21fd85728fbf63d0a2efd86e48dbf6179226fd8f6c8ebf648622afd8bf48cbf63e021770917ec2e8c79fb1f03167ec220c69fb3181127ec354c71fb089319a04a3f62cda30fd848d883f616f63f7d8f838bdf65102377d9a4089df63daa3b7d84ea8adf63e06337d844188df613ba3d7d8b2e832725afb0d091abec7e1c4afb0c471cbec286c52fb0d1b18bec306c42fb0d5b1f3ece6745cfb28811b3ec2a144cfb1e851d3ecf1f454fb0b89193ec372444fb233112184f1f61a122c7d9ed88d1f6165208c8923ec37541269387d9b9e823ca50fb0ba3183ec301c40fb09071fdec286c5f7b0b1b1bdec5b1c4f7b0a471ddec7f8c577b177d04414cef62f7223bd8fdc8f6f613ca2dbd864b8d6f6194e25bd86e78e6f6165e29bd8f178c6f62eee21bd8be789b227d7b1e85175ec23e46d7b1f3b135ec22ec757b0a1b155ec786c657b0c1b115ec296c71113cbd91988f6c2597b1f571a5ec583c7bb924bd8b368e2f61746) (ReplayFast.packedGroup 6 0x261b146dc20a461b70d89106dc23147eb73d9b17adcd56c6eb7295b13adc5c1476b70da515adc2e6466b71eb711adcc06c7ab70ad916adc35f412c5355b85368956e1432395b8b4c8b86a52b71ea518adc29b442b70da31f2dc21645cb708e91b2dc33a44cb7265d1d2dc5d7454b70d39192dc78e444b717a51e2dc249458b70b591a2dc258c48b71fcd1c2dc7cd450b70b13182dc272440b71f7504ca4fe6e10022f9b85368de6e5636279b96618ee6e11d22b9b932e8ce6e2e02239b846e8e30a7b37090916cdc7a946b370a6d12cdc368c733717ff14cdc2a0c6337168310cdc35b47d371f6d174dc29dc6d370b3d134dc5c1475372b1b154dcd504653708e9114dcfc6c7937209b164dc2d9469371f23124dc27c4713716c9144dc2b44613709950f9a4826e4e361ea49f8dc7a945e370b591b8dc28e44e3717a51d8dc5e3411452b1b84008cc6e1832231b8b4c8f46e2e022d1b856c8d46e11a2251b86a08e46e2c6a09c8948dc23a42e01311b85368846e14323e1b864c8b86e2fda361b84be82b624c371ea51d0dc29b454370da3190dc2e8c44372c6b1e0dc358c583708131a0dc87ac483709631c0dc2494503733cb180dc242440371ea51ff5c29b45fd70bfd1bf5c34e44fd70a191df5c5a6457d717ed19f5c25f447d70ad91ef5c23145bd70c651af5c36244bd71f2d1cf5c5ed453d7165318f5c5834125121eb86848fbae3d4a2eeb85368dbae2cda26eb86d18ebae17462aeb8bff8cbae150622eb8f418f3ae1ada2ceb8fb68d3ae14ee24eb859e8e3ae2e0a28eb90558c3ae119220eb86ad8fdae16b62f6b8bad8ddae1436276b8f0d8edae1a362b6b86038cdae3f0e236b8f7d8f5ae3ff62d6b86c38d5ae11f6256b86368e5ae10da296b92c18c5ae1126216b84d68f9ae2e7e2e6b8f3a8d9ae1a06266b8fc68e9ae1c062a6b8f6e8c9ae3de2226b84ee8f1ae19621e8c9635c300468d70d091235c7a9470d70a6d1435c59b460d70da31035c2e8c7f5717ff17d5c9f2c6f570a8313d5c7a0c77570d6d15d5c7db467570a7711d5c2cf47b57170516d5c82ac6b5708c912d5c890c73573b4b14d5c356c63570b5b10d5c236c7d571fed1755c36546d570a1b1355c786c75571f1b1555c35ec65570c071155c79ec79570bc71655c275469570cd51255c21b471571fe31455c2c8461570cad05aa482ae10023f2b84848bcae3d4a372b866489cae1b123b2b8f128acae6256332b851c88cae59863d2b84748b4ae1ab2352b8b80894ae16ca392b85588a4ae3e461ef09895c200442570bd51f15c22445c570c191b15c5c044c570a411d15cc0ac54570c6d1915c281c44571e1b1e15c5a6c58570cdb1a15c5f8448571fc91c15c7d445057178d04f84c0ae1b9a202b85168ff2e2e7e2fcb8f688df2e2d2a0af493e5c7a9477970a6d15e5cb72c67971eb711e5c37547b9717051f714b72e121235cb94e58972e199239cb9a658362253970d0918e5c29b4439708c91f65ced2c5d970d5b1b65c2a744d970a1b1d65c5fb455970c071965c23744597175d1e65c21b45997092d0bda4d32e3d4a24cb85368e32e429628cb8fd28c32e3d3220cb85cc8fd2e66862f4b856c8dd2e1bfa274b84be85fb276970d0915a5c2e8c669708c911a5c356c7a9708db16a5c286c6a971f1b12a5c301c72970bc714a5c21b4629724550ff14852e3d4a3e4b86d18b92e1746364b8f128992e40963a4b84b18a92e3d26324b8ff18892e2d8e3c4b8f638b12e1436344b8f0d8912e101a384b86038a12e3ff6304b84d6821b240971ea51fc5c29b45f1717ff1bc5c33144f170d7d1dc5c2d9457170ad919c5c2b4c471716991ec5c36745b170b3d1ac5c5d746685258b86848e62e6c42298b94408d75263170d5b10c5c5d6c7d170a1b1745c346c6d170c5b1345c246c71113a8b8f528aa2e14da328b86d188a2e14723c8b849c8b22e15ba348b85fe8922e2fda388b84b18a22e133a308b8b4e8822e3e6a3f0b8b098bc2e1a260b649b85c24244e171ea51d85c2784561727231985c362446170c191e85c789414712d0b84008d42e1212250b8f528e42e2ffe290b85548c42e2d52210b8f548f82e174a2e0b86c48d82e2ee6260b8fb98e82e11e62a0b86798c82e1066220b85198f02e3c662c0b86998d02e1b66240b86058e02e2d16280b8b198c02e1616200b9af98ffce12be2ff38fef8dfce55e627f39f798efce1a222bf3862c8cfce172223f3851c8f7ce3dc22df3860c85c026be71fb912f9cbbcc73e73ef314f9c215c63e70cef10f9c9b24156d3ef395798ebca5de7084f1b79c7c5c4de726c9069b4ebce1bc221a29579c200465e70ba11179c7a842e013cf386008b3ce2cda34f38bff893ce10d238f38f348a3ce12d230f386b4883ce16d23f7386938bdce122e3773858b89dce2dee3b738f7b8adce141e33738b0788dce161e3d7384478b5ce1502357384c0895ce143a3973848e8a5ce2fee31739739885ce2fca3e7384f288fb25ce71ea51b39c36e44ce71fdd14394e9ce17462a7385ea8c9ce11260afc9139c342478e70bd51639c224468e70bc905f0491ce3ed23873852c87d6250e70d091839ceacc40e70ca91fd9c33945f670de51bd9c36a44f671fa91dd9c5ea45767093719d9c232447671fa11ed9c356c5b670b5b1ad9c286c4b671e1b1cd9c7e1c5367099b18d9c24ec436716bb1f59c361c5d671f031b59cc04c4d6724cd07014eace1a122ab385d18cace47da22b38fb28f2ce15ca2cb39e298d2ce2eee24b386888e2ce52a628b3850d8c2ce1ab620b38b3d8fcce130e2f338b638dcce506627338f818ecce74022b3384238ccce188e233385238f4ce3c362d33868d8d4ce16362533863d8e4ce16f6293384838c4ce10da213395198f8ce3fc62e338b168d8ce433a263384648e8ce155a0b549519c342464670bd51119c32b4786716ad1619c2d54686708c91219c335470670a2d0fca4a0ce121230338f52880ce17463fd385ea8bf4e112237d38b7e89f4e1c063bd386b18af4e1aa633d3843688f4e140e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa111b2bc5b2461c526578fba8250a74af166d152bc5d0c64af0dc5112bc268c78af1747162bc7d1c68af0a1b122bc786c70af0b07142bc22ec60af17c7102bc32747f2f0cf917cbc5df46f2f1f5113cbceb1c13913b978b368ae5e2d8e339784e388e5e14363d97868d8b65e2e8e35978f838965e13463997846183272532f235105364c65e1072085890cbc5d0c3fc53e978f528ba5e14da369786d189a5e682e3a979b0b8aa5e2e0a329786d288a5e3f4a3c978f828b25e3f3234978f4c8925e1732389784288a25e1b66309785d98825e10663f1785198bc5e1516371786d589c5e3e163b17856c8ac5e1b7a331784be88c5e2fda3d17851e8b45e2eba35179ee38945e1a72391786888a45e3dbe311797638845e5c4e3e179a638b85e14ae29269b0bc8b9c7b4d26178f528e85e14da2a1786d28c85e3f4a22178f4c8f05e17322c1797a5834e2682f0801120bc2424702f1ea5140bc29b4602f0da3100bc2d847fcf176117f3c7d846fcf168913f3c7a2477cf08e715f3c5e4467cf0db311f3c2ecc7bcf083316f3c28cc6bcf0a8b12f3c36ac73cf08eb14f3c7c2c63cf1fcb10f3cf48c7dcf0d7d1773c25f46dcf09631373c5fb475cf09251573c5d7465cf0a19069c48b9e10023ce784848b39e2ffe34e78fff8939e18a238e785288a39e2ca230e78f288839e144e3f67848b8bd9e132e37678fcb89d9e11ae3b67856b8ad9e2dae336786eb88d9e3fae3d678be98b59e3d4a3567853a8959e40ce3967852b8a59e1a2231678bc88859e1b663e678bd98b99e106636678f198999e18963a6786b98a99e60ce3267850b8899e3f523c6793648b19e5b32346785428919e133238678b4b8a19e184a0df89833c7e8419e1206785368fe9e131a2fa784a68de9e1a9a27a7851b8ee9e142e2ba78f1e8ce9e187a23a79f6185bc27b4f0a6d16d3c368c6b4f354712d3c3184734f1fa114d3cabcc634f179910d3c7f4c7d4f16331753c2ccc6d4f08331353c78cc754f17331553c36cc654f170b1153c5f2c794f0dcb1653c7eac694f17911253c3444714f20a71453c36f4614f1fbd046c4829e14da3f2795938bc9e12fa372784ce89c9e1a6a3b278f6f83752564f0a6d1993c5fb4464f0c3d1e93c7b7c5a4f3dc71a93cdf1c4a4f34c71c93cb89c524f21271893c22dc577521278fd48e89a7c4f17ff0fef4b89e2ffe36278be98989e17a609fe9d13c5ffc544f1fdf1913cb60c444f16e51e13c2794584f23ed1a13cff1c484f16571c13c30fc504f17df1813c5bbc404f169f1ffd4ff1e18022fc786c08830a6f8f17ff13e3c7ffc778f167f15e3c7fbc678f0d7f11e3c374c638d3dc78fff8b71e738e35c78bdb8971e2e9a0d7e9ce3c3534538f094d0f3b4c71e6d8e21c797638fb1e3f522bba9763c7ffc1bbd36c78fff89b1e598e0dde9d63c7ffc558f0dcd1963c5f34458f16931e63c2d0c127d2cc79c638d31e2ffe24c7853a87f7a718f17ff1463caeec618f1fdf1063c299c7e8f165717a3c28fc6e8f1eef13a3c30fc768f17df15a3c5fdc668f169f16a348d1e1a363d4784638268a5a8f0d8513644d51e1002254785368e51e1b46294784288c51e1b66214785d98f91e2f662e4784198d91e146626478f198e91e3fa62a478bb98c91e13e6224785458f11e13962c4786158d11e1b56244784758e11e17d628478f798c11e3e16204786658fe1e3f962f8786f58de1e2c1627879cc38ee1e14222b878b808ce1e11d22387842c8f61e14322d87841c8d61e11b2258786de89d2a730f090914c3c29b4630f0da310c3cd21c7d0f37071743c23346d0f16cd1343c2cd4750f097d1543c5fb4650f175d1143c2864790f08591643c2d643c7134878f528921e14da388786d18a21e1b7a308785de8821e3f7a3f07849c8bc1e134a0cd89b83c24244e0f1ea51d83c29b4560f0da31983cd81c460f0a191e83cd56c5a0f17ed1a83c5e144a0f09a51c83c3314520f097d1883c2674420f09631f03c34d45c0f301b06ea4d81e121226078f528e81e14da2a0786d18c81e10b2220786ce8f01e2fda2c07851e8d01e2eba2407869c8e01e668628078fc28c01e134a200794ad836227ff7090917fdc7a946ff70a6d13fdcbdec77f71f1f15fdc7bbc67f7084f11fdc34447bf70de116fdc5e446bf70db312fdc2ecc73f717b314fdc20cc63f70a3310fdc78cc7df71fd3177dc2acc6df71773137dc36ac75f708b3157dc7bcc65f71f0b117dc7e2c79f71fcb167dc35ac69f7160b127dcabcc71f737e9147dc32dc61f733b5107dc33147ef70d7d183d4bdee1212377b8f5289dee14da3b7b93648adee5776337b868888dee4b763d7b8bdf8b5ee129e357b85db895ee1bc2397b8fd08a5ee2f22317b94a1885ee676a3e7b86d98b9ee1766367b8662899ee1afa3a7b84198a9ee1466327b8fe9889ee15663c7b8bb98b1ee1b56347b8459891ee3de6387b8f858a1ee3f96307b9aad881ee15b23fbb86ce8beee2fda37bb8bae89eee66863bbb9fcd8362257771ea519ddc29b44777083f1eddc593c5b771eb71addc37846fc525bb84008e6ee121229bb8f528c6ee14da21bb86d18faee78762ebb8b278daee119e26bb97798eaee3f422abb8b828caee528622bb8fc88f2ee1b662cbb85d98d2ee3f6624bb84198e2ee146628bb86998c2ee3fa620bb8bb98fcee12162f3b85458dcee1b56273b84758ecee3de62b3b8bf98ccee3f96233b8fa58f4ee18b22d3b9b858d4ee7516253b84d28e4ee3c4a293b84928c4ee1b12213b84b18f8ee3f9a2e3b84e48d8ee19a2263b84688e8ee2e022a3b860c8c8ee5986223b86ce837a278770909161dc7a9468770da3121dc378470771791141dc36cc60770bb3101dc5ecc7fb71fb317edc20cc6fb70a3313edc78cc77b70d3315edc7f4c67b7177311edc27cc7bb70a8b16edc272c6bb70c2b12edc36ac73b708eb14edc2fac63b708b310edc7bcc7db71f0b176dc332c6db71fcb136dc2cac75b70deb156dc35cc65b7160b116dc31ac79b71f6b166dc7d2c69b72af3126dc7f7471b7) (ReplayFast.packedGroup 6 0x8331ccfc78cc533f0db318cfc58cc433f1f911f4fc58442e012e9f84008da7e1212269f8f528ea7e1b562a9f8bd58ca7e3f56229f84198f27e3c662c9f8b998d27e1b66249f84798e27e1666289f86c48c27e2e02209f85548fc7e18221f90978fc59d43e19371f8bd4823224e3f1f7d1d8fc32f411052b1f86848cc7e1746231f8f668f47e139a0bac968fcb4d414d9351f84848947e3d4a391f86d58a47e2f56311f84198847e3c663e1f86d98b87e11e6361f84288987e15523a1f8b5483622543f0a6d190fc20f4443f163d0bf64f07e3f222c1f9c4e8b70a683f08fd0ff14907e1212381f86058a07e2c16301f84198807e3c663fef8bb98bfbe121637ef854589fbe2f663bef86c48afbe3c2233ef84c888fbe14723def86f0831625bdf17ab1af7cc30c69dd25ef95798e7be166629ef8b998c7be3f56299690f7c24247ddf1ea51777c368c6ddf1fcd1377c7b2475df09631577c249416c932ef848488bbe3d4a3cef9fb78b3be15522a6e9a77c242449df1ea51c77c362451df0aa917b74c3be3d4a20ef94098368a7edf299717b7c20046edf090913b7c7a9476df0dab15b7c2eac66df17ab11b7c7eac7adf083316b7c28cc6adf1e3312b7c5ccc72df0db314b7c5a2c62df08f310b7c342c7cdf0b331e374b9be1212366f8f52899be15523a6f8b548a9be1b12326f8479889be3c6620ae9e37c362458df1e111a37c789448df09911c37c7b8450df0de11837c5c0440df0c591fd7c306414712faf8f528debe13c227af8ba28eebe2f9a2baf8be882722675f1ea511d7c7aa440c53daf8f398b6be106635af86d58a65a4b5f0d091cd7cd90c174529af8f528c6be118a21af85688f8da7d5f08011757c24246d5f0a6d1357c368c755f0ad91557c5c2c655f0c8b1157c20cc795f17331657c272c695f082b1257c5cd4715f09151457c5b34615f17bd06ea482be2f5629969f97c24245e5f1ea51b97cf4f44e5f332f1d97c3624565f0aa91a564ccbe2ee6232f84798f4be10662d2f8f198d4be1816252f8b858e4be2f56292f9aad8d50a625f294310d1484be10a23e2f9ac18b8be1bc2299c9b17c20cc1b65262f86848e8be17462a2f8bf28c8be1b52222f8bd48f0be11062c2f84648d0be2e263e829217c2004705f0a6d1417c36cc605f1e731017c5bcc7f9f0c0b17e7c232c6f9f17cb13e7c2644779f085915e7cd50c679f0a1111e7c5da47b9f08e916e7c5c046b9f0c3312e7c58cc739f093314e7c2ccc639f0a3310e7c78cc7d9f0d331767c5ccc6d9f168b1367c7cac759f09ab1567c372c659f092b1167c7eac799f0dd51667ca65c699f17ed1267cb89c719f0b5d1467c2374619f175d1067c7d747e9f22f717a7c27246e9f0cf113a7c3734769f17cd15a7c32c4669f080d11a7c2ec47a9f3a8f16a7cc53c6a9f0adf12a7c2bfc729f098f14a7c2ffc5e1d314f8b368853e17463e4f8bff8b93e721e364f9cfb8993e571e3a4f98278a93e771e324f843e8893e18fa3c4f8bbf8b13e2f5e344f869f8913e1a06384f86618a13e468e0c469827c3424409f166d1fc7c2e8c5f1f09831bc7c7b8c4f1f1fe713fb4ee3e2d3e2f0e95c7c3004671f166d11c7c25a47b1f0b6916c7c8fb46b1f08f712c7c7ddc731f1ff714c7c3394631f1ee510c7c330c7d1f08051747c7de46d1f0abb1347c286c3e753a8f86848aa3e1746328f852288a3e3c8a3c8f86578b23e193e348f86f78923e130a388f86618a23e3ef2308f84d18823e11763f0f8f0d87d1a5e1f0a3f1b87c34244e1f0ba31d87ce43c561f310f1987c2734461f0daf1e87c78fc5a1f0bad1a87c330c4a1f234707034e43e2d0a290f84c287cba621f166d1087ce7dc7c1f200f1707c599c6c1f0aa71307c330c741f09a31507c5d1c641f1f471107c286c781f1e1b1607c7dec681f0b071207c2bec701f09751407c3274601f0d9505fa4803e1a123ff78b578bfde2dbe37f7866189fde13463bf78ba38afde118e33f7850d88fde1a363df786ad8b7de1c0e35f78464897de1b520c6c9cfbc300453ef0d0918fbc354443ef17511f7bc255c5def0a971b7bc330c4def09a31d7bc5fd455ef1f47197bc786c15f522f784848f3de3d4a2cf78fff8d3de2d9224f785688e3de11e228f784ca8c3de2cea20f78b9a8fdde3e1a2f7785ac8ddde464608ac93bbc200476ef090915bbc7a9466ef0a6d11bbc368c7aef23b716bbc20cc6aef0db312bbc79cc72ef0c0b14bbc5c2c62ef08cb10bbc5f2c7cef0991173bc27c46cef0a11133bc5b2474ef08d1153bc2b4464ef1701113bc265478ef0c33163bc58cc68ef0b33123bc28cc70ef1e33143bc5ccc60ef168b103bc372c7f6f0aeb17dbc7eac6f6f0dd513dbc5fb4776f355b15dbc5cd4676f175d1a7148ede10023db78f528b6de14da35b786d1896de3fa639b785458a6de139631b786d5886de11d63eb786ea8bade532e36b78bf689ade2eba3ab7850c8aade726e32b78b8088ade14223cb784c88b2de1a7234b785d9892de2f6638b78bd28a2de124a30b78519882de3c663f3784b18bcde3f96373786b589cde1bd63b3786b98acde2c16333786be88cde3f9a3d3785898b4de13e235379aa1894de4cae17349c9bc23a4526f08d1189bcb30c426f3bb504f84f8de13e22e3784e48d8de12e62637851987bca746f0a6d151bc33a4646f097d111bc2674786f38d7161bcbf5c686f0833121bc36cc706f0c0b141bc5c2c606f0991101bc21647faf0839046c4bf5e100237d7848489f5e3d4a3bd78fff8af5e3fa633d78bb988f5e13963dd786c48b75e1baa35d78f088975e132239d785d98a75e2f6631d785198875e3c663ed784598bb5e3e1636d78fe589b5e3d563ad78b058ab5e15b232d78b9a88b5e10b23cd786628b35e105a34d7860c8935e558617009c6bc200451af0909186bc7a9441af08c51fabc2b645eaf170b1babc7c2c4eaf088b1dabc322c56af083319abc28cc46af1e331eabc5ccc5aaf1fd31aabc272c4aaf0bb31cabc32cc52af082b18abc375442af09911f2bc5cd45caf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e218bd9938861b12762184c895886102266218f089188619721e2ebd10c3424b4431ea53510ded04944362c13910c21dca4431ea93110c3414844353c13e10c2324b843289d3610c332498430bc93a10c5f24a8430a2d3210c209488430bd93c10c34fcb043174f3410c26e490430de13810d3904a04309093010c214480430db33fe0c5eccbf83083337e0c78cc9f8317733be0c27ccaf830d7333e0c36248f8316b13de0c24a4b7831ef135e0c33c49783091139e0c5dd47e8553c1848498f061a1243c18f529f70617aa5dc184149b70617124dc18f949d7062e5255c18556997063c5a45c1865c9e7062fbe59c185919a7063c5e49c1843a9c7061a2251c185d8987063d7241c18fc89fb061b665ec18bd99bb0610664ec18f199db062ee656c186b999b061b1246c18f789eb0619e25ac18bc69ab0619a24ac1857f9cb062f5e52c1866185a8ac5830d092160c2f54f98370c12e60c2e24d9831f292660c2ca4e9831e2d2a60c3054c9830c092260c5cc4f1830b312c60c7f14d18322732460c5fa41bb170c18600943061a1260c184489030611927f41944e97d061b926f418b5293d061c127741860495d0612426741844c91d062e2208b8bda0c3424b6830aa135a0c7e8496832dd5043b5cd063d4a5341a54098d063c5e43418f5c9f506a3025d41857f9b5062d0a4d41a2a09d50615425541bf40995063f420876a2a0c3424f28372412ca0c2324d283289d24a0c3324e283082528a0d0504c28324bd043b505063d4a7e418f5497906ec826e419e0f9390610ea17debb20c2424ac830db33320c20cc8c8317733d20c27ccb4830d893520c784494831eb104945c906100252418484989061a1242418f529f10617aa5c4184149b10617124c418f949d106165254418f1699106182a44418bef9e1061aea584186a29a10610ea484186889c106ab025041843b981063d5240418fc89fe061b665f8185d99be0610664f8185199de063fa657818bb999e062c5647818b959ee063de65b8186c49ae062cea4b8184f09ce0613925381866898e0611a243818bd79f6062e025d8186619b6061b624d818f2a9d606758616a2aac0c3004cb037e8122c0c3024f30317412cc0c5cc4d3030c4124c0c29e4e3030d21040254606ed026181843b90606150a24bcbf40c3424bd030a093740c38249d031e7119805da063d4a56818f5499a063f4246819e9e9ea062fbe5a81843a9aa061a221f90a540c3424e50317252940c32e4c50350812140c5ca4f9030e052e40c3214d90316852640c2a14e90308c92a40c5ebcc9030aff2240c21dcf1030a2d2c40c7e84d1030d3f2440cf6bc675d708193af83422a1030d093040ca2748103172904365fc06126e5f018fd488fb2de031fff2780cc7fcee0347012b80c5f4cce030dd317ff51c0610027b018fff96c06673e6b01922f92c062e0273018b0894c065bfe6301be8090c0614ea097ebe80c2424ba031ea53680db8049a030aa93a80c7aa4aa0316653280c36248a031f733c80c28ccb20316b33480dc404920329973e005c40614da51018b0c9840610b2410186ce9f8062fda5e01846e8f7fadc0309092700c7a94ec033d9f2b00c7e44cc030d892300c5eccf4031e332d00c35ccd40372012500c2414c80172018f5294806b80262018f82908062e0a7c019ee38fbfab80329973600cfbfc9803098d3a00cf71ca8030ab10f785900614da44018b0c9e0066ffe5801842c9a0061b3a480184aa85fb2e0031ea52800c7ffcc0031ea92000c5edc7fff0d8517ffca65c1afd37ff848489ffe7b3e3bff8fc88affe1b1233ff86d988ffe2f623f229effc31c42c412dff8f528d7fe2c1625ff94418e7fe3c6629ff85548b88a63ff1fff10ffc29d414fd3eff84008bbfe3d4a36ff8fff89bfe673e3aff922f8abfe2e0232ff86e088bfe2c223cff9daf8b3fe14ea34ff8fb3893fe19ae38ff84878a3fe103e30ff865f883fe145e3f7f86a78bdfe1afe377f86b789dfe3d7a3b7f8b428adfe2e4a337f9ebf88dfe160a2fbe9ebfc30045aff09091abfc7ffc4aff08911cbfc2ebc52ff335f18bfc7b1442ff2a5f1f3fc32a45cff17471b3fc7d1c4cff3d9f1d3fc286c54ff1e1b193fc362444ff0c1b1e3fc7a6c58ff0a3b1a3fc20a448ff0c411c3fc5c4450ff0be9183fc5f6440ff09031fdfc7df465392fbf84848defe3d4a27bf85368eefe2cf22bbf9b9f8cefe2e8e23bf84638f6fe14362dbf868d8d6fe1ab625bf8b9d8e6fe157629bf8b638c6fe3f8e21bf85dd8fafe14f22ebf9e5f8dafe182a26bf86548eafe3f222abf86d98cafe106622bf8f2a8cf7a797f0d09165fc2e8c697f0bc5125fc5f14717f08c9145fc7f8c617f1623105fc280c7e7f1f53179fc2ca46c45373f84d189cfe17063b3f8f2a8acfe67be333f841988cfe1b663d3f84398b4fe2f16353f8695894fe3f22393f85548a4fe3d52313f8432884fe1b123e3f8fb98b8fe11e6363f8519898fe3c663a3f8b598a8fe1456323f86c5888fe18f23c3f85bc8b0fe1af2343f8418890fe2d32383f86ce8a0fe2c42303f8bf6880fe2eba3fdf8bda8bf7e1b6a37df860689f7e141a3bdf8bea8af7e106a08f499efc242447bf1ea51eefc29b45bbf17ff1aefc2acc4bbf17731cefc27cc53bf0c2b18efc79ac43bf0d891f6fc2aa45dbf0b2d1b6fc7ec44dbf09291d6fc5ed455bf1621196fc349445bf0add0ffe4f37e3e860c9c966fc342469bf1ec5126fca97c71bf1747146fc231c61bf0a1b106fc346c7ebf0d5b17afc2eec6ebf0c1513afc36a46e3d3b5f8fff8ad7e14ea085e99afc7ffc46bf0cbf1eafc28bc5abf0d4f1aafc35fc4abf0d6f1cafc2ebc52bf1ebd18afce43c42bf17251f2fc7b145cbf2a5f1b2fc30544cbf08c71d2fc346c17752a5f85d18c97e3d46225f84d18f17e2c462c5f84918d17e772e2196922fc242470bf1ea5142fc7f4c60bf1633102fc20cc7f3f1e3317cfc36cc6f3f08f313cfc3624773f0aa915cfc24443f21339f8fff88e7e698e0dde9ecfc20045b3f17731acfc23cc4b3f) (ReplayFast.packedGroup 6 0xdb12fe8d9744dfa308c53a6853f462cda77d185d195f46140667d1860191f4666461fe2bde8c7a94b7a30db935685af461b124bd18be69cf4617a209c8a9e8c253417fd63d1848890f46165a0928bee8c21d4bba3091106c85b746129a4dd1862687cfaeba3089f2ae8c293413dd65d1840091746121279d1a768967462e0269d186d0927463da271d184f8947463ce661d184b99074610667ed1851997b462ee66ed18f7999a429da309093b68c7f4cada316333368c20cc8da31e333d68c5bccb5a308f333485ab463d4a4ad19ee39cb463d5252d1a02898b46129a42d1851b9f3463f425cd1bfc89b34610ea0a3ea668c5c143d4974d186c4953462ee664d1847991346106678d18f19963463ce668d18b1992346d5c209f0b868c2004a1a309093068c7a9481a30a6d3fa8c5ffcbea31ef137a8c79cc9ea309733ba8c35ccaea3083333a8c28cc8ea31e333da8c7f4cb6a3177335a8c27cc96a3090b39a8c2a2ca6a309cb31a8c79ac86a308b33ea8c7bccbaa31fcb36a8c2cac9aa3166b3aa8c5eccaaa35b1132a8d99448aa309913ca8c2844b2a31e1134a8c5c0492a30d8938a8c5a54a2a31ed130a8c5f3482a329af3f28dbf84bca30d413728c5cd49ca316f53b28c2b14aca3085d05be599461212465184f09e9461bc25a518b489a9461b124a51862c99142e4a30bb32928d2784c4a30a332128c7bccdfc17c5184009714612126c518f709314613c23900ba28c7f8ca8a308fd05ec591463d4a445185369e1462ffe58518f129a1461272485184949c146147250518b969814615ba17fca028c2534113d7f918f5297e46129a6f918f4793e46189a77918f9f95e46eb226791a6c891e46bb227b918fc896e46783e6b91af8892e4699227391a1c894e46106663918f399fc42872308013ec8cc88c12115d918f529b6462e0a49e0a6c8d1a44100175918484956463d4a65918f70916463da279918428966461b66699185d9926462f667191841994646146661918f19906462ee67e918f7997a461ae66e91857893a4613e276918f5895a463f4a6691b7f0836228d2309e13d48c2b44b52308513548c36cc952317b33948c20cca5231e333148c7f4c85230d733e48c5c04b9230db105785b24613e60928a648c2004e92309092a48c7ac4c9230bc11d9e512462ffe789184a6827fab12308333448c36ac5a3d48918bff9c2463ffe509185a5982463fd640918b698c572fe2317050f7857c4610026f11922f8fa7a9e231ee13b88c2784ae232e9f168f59c462d3a0d34a388c2424f623261f0f5256c4614da6b1198578368a9623166d3988c2e8ca6230b1d3188c5c74862309bd3e88c21f4ba230c7d3688c29f49a230de33a88c2f8caa230ce73288c5b9c8a2316d73c88c275cb2230d0f3488c287c92230a5f3888c5afca22308ff3088c20748223161d3f08c5d8cbc230ce33708c92449c2326913b08c7e1cac2308473308c311c8c230a473d08c286cb4231e1b3508c346c94230b1b3908c306ca4231e9b3108c356c84230bdb3e08c78ecb823173b3608c2aec982309bb3a08c351ca823169b3208c376c88230a3b3c08c7aecb0230dfb3408c596c902308c73808c5eeca02370813008d9e848023098d3ff0de584bfc357a12bf05bf8613c24fe18be69df8615a209c8abf0c7a94cfc33d4d23f0d2b84f7c317652df0db184d7c37ae125f0c3534e7c3087729f0c7aa4c7c30c4d21f0c34fcfbc365e12ef0c3424dbc30bd526f0c2e24ebc31f292af0c78b43f5965e1868491786119279e186649678693c269e1a7208214293c3080138f0c2424a3c30db330f0c5ecc83c308333f70c78ccbdc31fd33770c5dcc9dc30d733b70c3624adc31ef13370c27c48dc30ab135705eb86fcc25ae1be7087a92d5c31ed10b8052b863d4a72e1860a94b86d9c262e186a690b8610ee7ce1844297386129a0afeb670df98499c30d093a70c7a94a9c31ea93270c313489c30d3f3c70dbd84b1c308c93470c332491c309c53870c2f14a1c317af3070c5d3c81c309d13fb0c3784bec3712104f85bd8612124f6186849dd8617aa5761841499d86171247618f169ed863f5a5b618b949ad8619724b618bef9cd863c5e5361843a98d861a2243618fc89f5861b665d618bd99b58610664d618f199d5862ee6556186b9995861b1245618568827c2f2c31ea52cb0c3814d2c31f6524b0c2b94e2c357a128b0db184c2c30db920b0d7984fcc30d4d043b579863d4a6e618f5493986e4c2766185b795986190a66618b42919862f5e7a61857f969867b5e6a6199d792986189a0d3eb930c3424a4c354613130c232484c30cc93e30dc484b8c30bb10f785b1862dc24c6186f09d18617b2174eaa30c3424c8c30bd52230c2e24f0c348612c30c7eb4d0c30c4d0f16521861a1270618b9494186197260618bef901863c5e7fa1843a97e861a226fa185d893e863f2277a1904687bc2af430d4d32a059e8618da47a184369ee861b9a5ba184969ae86e6824ba185b79ce86f44253a1870298e863eca43a185729f686eb425da1b2a09b6861b0a4da192f782bfaeb430d092ad0c7a94cb4362a122d0c21dcf3430d852cd0c7a14d3430aff24d0c5ebce3430db928d0d1a84c34308c920d0c3324fd430bc92f50c2f64dd4379212750c5d3ced431e2f2b50c3784cd430b451f9751a861a127aa18b9496a8619726aa18bef92a863c5e72a1843a94a861a22323cb150c242485430d093e50c7a94b9431ea93650dac84994308293a50c5ca4a9430cb93250c5f7c89431e2f3c50c21d4b1430d113450c2ec491431eb93850c7e44a1430db33050c5ecc814308333f90c78ccbe4317733790c35cc9e430d893b90c7bc4ae430cf13390c33448e43178d3d90c5ebcb6430985057f5ac861a124b218f529cc8611925321866498c861792432185169f48617b25d21869f9b4862e9e4d2184dc9d4861bc25521b890994861762452186c687bc2f2430c012c90c7ce4d2430cb92490c7c84113171218484944863ce6612186b99048610667e218f19978862ee6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65c985ec917263d4679c9847e9672618461fe2b4e4c59b493930ba338e4c7c0ca393088330e4c200c83931edd3f64c23f4bd931ea33764dd6c43fc54ec9b8409db261ab656c9850d99b263f0e46c98ba39c2c2f593166d2d64c381cd59309072564c346ce5930b1b2964c231cc5930a472e6450b266a3e2d1ebe64d62441b655cc984d19b32614ba0882a664c59b4e9930ba32a64c356cc9930b5b2264c5d6cf19347312c64c286cd1931e1b2464c346ce1931f872864c5d1cc1930d872064c7c1cfe931f032fa4c220cde930e0327a4c3274ee930a5d2ba4c794c15456749b9a491d2612c27b49861396d263d4e6b4984b392d26129a64b0b9a4c3004a6930d0931a4c253486936eb13ea4c7af4ba934f8936a4c2d249a9308813aa4c5a04aa93166d32a4c22448a935e493ca4c7fb4b293710934a4c7c0c92931edd38a4d4dc4a2931ea330a4c331c82930b1b3f24c326c3cc15e498b369b926d8924e498ba39d926118e564986639992614364649868d9e92616365a498b3d9a926160e4a4986239c9262ef65249864e98926110642498b2e9f12619aa5c49840682d52d893166d2624c2e8ce89309a32a24c7a8cc89358492224c7c0cf0935a890441561262cda68498fc392126188e7049b2d89412614366049868d901262cf67f89858397e2616f66f89a8c4832729f130c013bc4c3424af13166d33c4d0ec48f1308753dc4df024b7130d5135c4c2d449713175139c4c2524a7130c8131c4c7a0487134f093ec4dba24bb131f8736c4c311c9b1365b13ac4c286cab130d1b32c4c59ec8b130b073cc4c2decb31308c734c4c3274931309a338c4c7a8ca313095d30c4c350c83130cd53f44d11c4bd130a2305aa5ba262cda4e8985d19da263e065689844199a26e512468984d19ea263d465a89852e9aa262e264a898f298918ae513166d2944c2e8cc5130bd52144c5d1cf9131f472e44c231cd9130a1b2644c786ce9130d1b2a44c2c1cc91309872244c5b1cf1130afb2c44c37ecd1130e072444c3274e1134fd12844c5df4c1130a5d2044c5974fe130e032f84c7fd4de130d533a5853c262cda77098ff695c26e21267098f8191c2611067b09840196c2613ba6b098f6e92c263d4673098ba394c263e8e6309846390c2614367d098f0d974261a366d098b7d934262ff675098583954262d8e65098b43914261c0e79098f4696426e462690984d69242674e60bacb884c59b4a2130ba33084c2f5482131f873f04c211cbc130c473704c286c9c131e1b3b04c346cac1316c73304c31ec8c130b7b3d04c231cb41309a33504c7a8c94130c233904c2f74a4131fe33104c335484130b430fca5f0261a125c098b369b02617464c09b2589d026170a54098f2299026128a440984cb9e02615ee580986779a0262c3e48098f8f9c0263ec6500985719802695e24009b4f89ffc6dbe25ff18fc39bfc6188e4ff185239dfc6143657f1868d99fc6163647f18bfd9efc616f65bf184639afc6120e4bf184d19cfc63d4653f185ee98fc63c4643f1866a9f7c6135a5df18f7a82eb2dbe3166d26f8c7c0cebe308832af8c5bf4cbe31edd22f8c59f4f3e36b712cf8d56c43d4569f18b36927c617aa71f1b2d8947c63e0661f18441907c62dfa7ef18b3e97bc6d6e26ef1850d93bc6153676f184ed95bc6187666f186bd91bc6150e7af18ba396bc613466af1852e976c295e30c013978c59b4a5e30bd53178d11c485e31f033e78c220cb9e316fd3678c59f499e36b713a78c286ca9e30c3b3278c21ec89e30d7b3c78c2a1cb1e317473478d06c491e309a33878c7a8ca1e30a5d3078c7b7481e30afd3fb8c3274bee3242337b8c5c1c9ee31f953bb8c786caee309d533b8c33548ee31e7b3db8c2c84b6e3088d05aa5adc615764b7185839cdc6130e7570a9b8c59b4c6e309dd21b8c7b74fae31ed52eb8c7a8cdae3177b26b8c2c6c198d75718f52955c62cda657186dc915c682e2797186ee965c63dba69718601925c6180a717186e7945c614de6171868888d3282e30a6d3f38c59b4bce30c9d3738c380c9ce30a9d3b38c2974ace3271f3338c79748ce31fd93d38c268cb4e3084f3538c7d1c94e30de13938c786ca4e308513138cd47c84e329133e38c22ecb8e317ed3638c244498e31f793a38c3374a8e32dff3238cd50c195d44718b369e1c617aa58718fc39a1c6108e487186239c1c6148e5071850d981c63c364071868d9fec616365fb18bfd9bec6160e4fb186fd9dec616f657b1846399ec6120e47b18f169eec613465bb18f519aec6175a4bb184d69cec63c4653b1844698ec668c60c9ca1d8c299cfb631eef2a58576c619866db1857e936c648463702bad8c5b1cab630a1b0ba3596c62cda45b18fc39e6c6188e59b1850d9a6c61a3649b185839c6c6118e51b1864e986c63e8609a2a0d8c2f54fd6309fb2f58c301ce9616eb18b3693ac6563e76b18f5e95ac6180e66b1870391ac6120e7ab1850d96ac61a366ab1858d92ac6160e72b1846394ac6148e62b184d190ac63d467cb18f81972c611066cb1852e932c63dba0c9cba58c78b4175954b18b2b992c6e10244b186ad9e2c6143658b18fc39a2c62e8e48b18f5e9c2c6174650b18f81982c6134640b18f519fcc63ca6262eaf98c59b4de63175b2798d1cc4ee630d1b2b98c32f4ce63173d126151cc61ab67b318bad96cc611b66b31850d92cc61a3673318f8d94cc63f0e63318f8390cc6178e7d318f81974c69fa20882b698c356c9a63175b3a98c236caa630a1b3298c346c8a631f1b3c98c7e1cb2631f073498c2f1ce461493184849c4c63d4a513186dc984c62e0a41318f789f8c63ce65e3186b99b8c610664e318f199d8c62ee656318bd9998c610a246318fc89e8c613c25a31848883622d4632d3d065c528c62cae7080b918c59b4a4630ba33118c9c7c84630c9d3e18c7af4b8631f033618c220c986308031a0f5d0c61bc25431b818990c63de2443186b99e0c63c6658318bd99a0c610a24831843a9c342e06308012818c2424c0631ea52018c7ac4ffa3) (ReplayFast.packedGroup 6 0x1fff366cdf96499b37fe93a6cc5844a9b36f19326ccb00489b317013c6cc20ccb1b30c33346cc24cc91b30b33386cc5e2ca1b308cb306cc5f2c81b316ab3facc29acbeb30a3337acc34cc9eb317333bacc20b4aeb31f2b33acc24ac8eb31fab3dacc59d4b6b3495935acd156496b31e3539acc22d4a6b30ab531acdc8646c39435985d19f566180e5d598fc39b56610da4d5986369d5663e06555986a999566155a2582a2acc29b4f2b309952cacc3174d2b31f9d06bc5256614da71598bff9456616fa615985ce905662f3a0d78bf2cc22bcbcb359e9204c5b9663d4a4e59b18c9d9662cf2565986269996698b2465985189e96681325a5986399a9662c224a5985199c96617665259853a989663f224259adcc9f1663d725c59b8409b166c9d209cea62cc7a94e8b31ee12a2cc29d4c8b35b99222cdc204f0b30d5b2c2cc5d6cd0b364e9242cc286ce0b30d1b282cc273cc0b31f87202cc7c1cff331eb92fccc3444df33348127ccc2144ef331f032bccc36cccf3316fd23ccc20ccf7330a8b049c56e66ed326b998f5292e66eb327399851894e6618e66399851990e6617667d998fc8976663d726d9984dc93666f53209cebaccc2004ab330a6d32ccc5ffc8b331fff3cccc2804b3331ee134ccc790493336f1938ccc3644a3330bb330ccc28cc83331fcb3f4cc7aacbd33166b374cc20b49d3337230f9a5da661a2256998b0899a66139e4699b78c9ea663f1e5a998f6298a62d5331fff254cc7f2ce5331eab294cc20b41269629985d190a66d1d27c99860a97266194a6c998552932664b067499863695266180e649984839126614367899858d96266160e68998b6392266148e70999a40942663fc66099847e8220a81330a313f8ccb004be33083304395bc6610024f198f529dc661372571986f099c6610a2471986d99ec6617665b1984199ac6614664b1996009cc663e1653198b2087d62c6330801218cc29b4fa331fff2e8cc22bcda3316d1268cd17a4ea3308332a8cc5e2cca3308cb228cc5f2cf23316ab2c8cc29acd233082d248cda064e2337fe9288cc5844c2331701208cc30ccfc3309332f0cc2cccdc330a33270cc34ccec3317332b0cc7caccc33092b230cc7eacf43316752d0cdc864d43317ed250cc5954c43172198fc1948662dd20d78b10cc29b4843317ff3e0cc79b4b8330995360cc270c98331e0d3a0cc2ad4a8330935320cc78d488330de105be5e06650fa2690ac0cc2f1411916819840092066543e70198fd5940662e6660198599900661b621700bff4c7a94bfd30db91fee5bfa63d4a4fe98f399dfa61ae657e9841999fa63c6647e98bd99efa61b725768adf4c7a94d7d30db925f4c29d4e7d349e929f4c36ccc7d317b321f4c20ccfbd31e332ef4c35ccdbd31ea526f4c5c14ebd31ef12af4c27c4cbd31ed122f4c36c4580179e986f087d62b3d30c8534f4c26c418dd49e984289c7a63f2251e98f70987a61bc241e986889fba62c225ee996009bba63f1e4ee994ce9dba6139e56e9841999ba63ce646e9b4749eba6c9d25ae9b8409aba699a24ae9a4489cba63d4a52e9844298ba6675e42e98f789f3a6115e5ce985d89b3a63d8a4ce986379d3a62e4a54e9864283052c9d3175b2274d1cc4f1d30d1b2c74c7c1c690168e986dd923a62f7670e9850d943a6163660e98583903a62d8e7f69852397da669027d30b7b4c20cc9ed31e333bb4c5eccaed3085133b4c7e448ed31ee13db4c584458015b69b31882422d6d3085125b4c7e44e6d309e129b4c244458016369860090da62cda7d69850a975a6162a6d698b8a935a62f4e7569862b955a6173e65698bcf915a6d2d2796984c69ef42b2d34f1121645a5a6174649699daf9c5a63d7a5169866a985a61af6416985bd9f9a614365e69868d9b9a62d8e4e6987039d9a6188e566998c0999a610da466986369e9a611065a698b568f8f2d4d308750b4f529a613c272698668949a6139262698f79909a614667c6985d9971a612e66c6986c8931a619e274698408951a6196208a8b234c362488d316b106785e1a6174658698ba39a1a6118e4869850d9c1a61a3650698b63981a617763f90a034c3394ff531ee52fd4c3794df530da927d4c5ea4ef534ba92bd4c219ccf530c5723d4c2bbcf753179f2dd4c2534d7533b5f325852ea6121273a986d194ea6915263a98fa690ea6119a7da98b66976a61ace6da98bab936a6101e75a98bf7956a6133e65a9855f916a61b7e79a9b840966a62eb669a9868d926a63e0e71a984a6946a6bd5261a98f27906a6f5527ea98fda992c2bd5356a93754c5cf49d534ec93b54c36b4925156a98b3699aa6193a46a9865e9c2a2f5531ea52d54c29b4d553166d2554c26e4e5530de12954c2144c5530db32154c2eccf95308332e54c28ccd9530dab2654c7f2ce9530b352a54c59f4c953097d2254c5fb4f1530b5d2c54c3274d1530cbd2794522a614ea6748b854c59b4a15370813054c5d6c81530d1b3f94c7c1cbe530c9d3794c7df4ee514f29b8409dca61746572986ad99ca611b64729850d9eca63e365b298fc39aca62e8e4b2985e39cca61606532984d198ca63d4643298f299f4a61a861fe2ae94c277c94616d29850187f8a9a5316113a94c26c42c4155298600994a617aa452984489e4a617b2592984ec9a4a619820be0a494c59b4e2530d5b2894c2d6cc25308db2094c286cfc531e1b2f14c7c6cdc531f872714c5d1cec5308272b14c2f1ccc531ea32314d68a4f4531edd0581568a617466a298481928a611fa72298ff1948a618461f52b114c300c845317dd055c5f0a62cda5c2985d19b0a697924c29afe49d0a64e3e54298f81990a611064429864e9e0a611fa582985839a0a63e0e4829850d9c0a61a3650298ba3980a6138e40298f519ff263ca61fe2afe4c59b4df931f8727e4c211cef930a1b2be4c786ccf930b0723e4c28ecf7930c9d2de4c7b64d7931e5d05ec52f26174673c9b4e494f263f0e63c9842390f26188e7dc9850d977263c366dc9868d937262d8e75c9851d95726118e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e4586009791618126e4587049391612421770bb22c280cac8b0aa53322dd1148c8b0b033d22ca07418295a4584d692c12d48b62290b365291614ea72459cce949161a3670f8b122c59b4848b1f0738d85f1163d4a5c4585c89b11612ca0d90a622c2eec80f17445850195116154a0cb8b222c5844888b09113e285e1163fa658458b199a116106648458f199c1161b6650458479981168e221790a022c2e8cff0b0ca52fc2c25c4df0b362127c2c346cef0b1edb2bc2c2eeccf0b09c723c2c22a4f70b0c152dc2c7ab4e6f16b85846292e162ca673858f9683622a70b08c50fac58e162e664385859995612fb0b351f2ec2c7b84db0b09e1174f53616141275858ba083022ab0b080132c2c26848b0b17a10b805e6161746598586ad9a61611b64985850d9c6163e3651858fc398616178e5284a0c2c3424fd0b0ba32f42c29d4dd0b34812742cf744ed0b64e92b42c21b4cd0b0c6d2342c7c1cf50b0cad2d42c2ab4d50b0d1b2542c2324e50b09c7104154a16683e0b02b142c22543e69428586849f21614125c8587049b21619624c8586e49d21612525485849685eb2c90b175b2242c7b6cee097885b3fc8e672b10b0a6d3442c5dcc910b08f33842c33cca10b08333042c78cc810b0d333f82c5c2cbe0b17ab3782c2c2c9e0b68050bf65dc1612125705868499c161022470584889ec161b125b05a7029ac16199208c8a582c3424e60b0ba32982c5d6cc60b0e072182c271cfa0b17ad2e82c7f8cda0b162d2682ca644ea0b0ca50464554163d4a65058662914161afa0cd8bc82c7a94b20b08c525e85a41612124905b3029c416126a51058be683622c20b0a6d2082c23a4fc0b0cdd042c5781612fa6e0594ae823629c0b0ca53b02c25c4ac0b0aad04545981612222380a302c2004f40b1ea52d02c29b4d40b17ff2502c5bfce40b1f4f2902c26e4c40b0de12102db4e4f80b08512e02c5fb4d80b0db32602c2ecce80b08332a02c28ccc80b1fd32202c242cf00b1f0b2c02c5c04d00b0a592402c25f4e00b09e9046c5401614ea76b8b002c59b4800b0ba33ffcc7a8cbff309a337fcc788c9ff30a233bfcdf4a4193957f986a68585acff30d1b23fcc2e8cf7f30c472dfcc271cd7f31f0325fcc220ce7f30a031a0f54fe614da63f98fff90fe618fe7df98f3f85fb2bbf37c5104285b7e62c764df9869d9d7e6177655f984e3997e6b3f245f98bb29e7e6154a7450acfcc2e8cd3f30cb924fcdc1e4182971f98f8987f8aa3f31ea530fcc26e483f30de13f7cc25f4bdf30851377cc36cc9df30bb33b7cc20ccadf30a33337cc242c8df31f0b3d7cc2964af715af984009abe614da4af98fe99cbe61b5652f98b8098be63d2a17eca17cc219cd2d17cf98fff973e6121e6cf9853a88fb299f34f093a7cdb124a9f36e89327cc8f74118d44f98fff9e3e62f3e58f9865f9a3e610fe48f9853a9bac2e1f30e07287cc21b4c1f30c6d207ccc604fef30ca5365c57de62dc26f79be2893de610524378bbbcc7f34139157798f3e99de63f9a1f34a3bcd6da4f6f308512dbcc7b847b3d6b7984149606296f30c1539bcc5f143fc553798be283052c6f3082d0f1a50de62c767d7985dd975e6188e6d799d20935e611fa75798be2955e617b265798581915e616720c14bcbcc2f34b2f30c4305895a5e61b464979869a9c5e63c260934a8bcc2424c2f30da320bcc5ffcfcf31fff2f3cc2e14dcf31785273cc7e14ecf308452b3cc3114ccf309a7233cc365cf4f30cf72d3cc5bdcd4f31f6f253cc23bce4f30bef293cc7fbcc4f30c1f213cc287cf8f3091f2e3cc2c7cd8f3171f263cc5c24e8f308892a3cc218cc8f30a63223cc5f4cf0f36b392c3cc22dcd0f31fa9243cc29d4cf7170798be29b4a2a0f31ec5303cc5d0c80f30c153fdcc329474815fb985369bee62f6a4fb98bae8f472ef730b19051c55ee61bc20cd8b3dcd46e48f7316b93ddcc5ee4b7731fb935dcc273c97731f8f39dcc3784a77371b931dcdd0e4877308513edcc36ccbb730bb336dcc20cc9b730a333adcc2a2cab730dab32dcc7c2c8b731f593cdccc46cb37308e934dcc28e493730a1116005c6e610ea16eea8dcc3534c3735eb920dcc2a14fd731e85113857ae61a126eb9bb5c93ae69172399cbb5cc3424ad730ba3335cce6748d733dd13d5ccd204b5733249355cc346c95730c6d395cc21b4a5730b29315cc5d6c857309c73e5ccac74b97317531f805b2e653224cb98b568ac72e9736f392a5cca97cc9731f25225cccf74118d78b98684962e6733a68b98f5e922e67ba270b9868d942e618da60b98436902e663027f398f9497ce62d5a2990b79cc2e8c9e732a5f3b9cc231cae730d1b339cc381c8e730c473d9cc31b4b673241d04365ace63ee24b39ac9c85bbae6731e73299cc35ccc6730833219cc78ccfa732c012e9cc5ecc71396d398400934e61b5675398fd5954e6106665398b99914e61b667939859989272b2730875349cdf0e492731ea5389cc36e49c7151398603984e6e1d20906a09cc21b4fc730c6d2f1cc2ab4dc730cad12c1538e699a276398bc6958e63d4a66398bff918e63ffe7a39a448968e610666a39abb4928e63f6672398699948e63e966239840d908e62da60b64be1cd6fa4b87309ef361cd3344987368393a1cc5ae4a87317b9321cc7ee4887309cf3c1cc7e3cb0730de11aa35a0e6100248398f529c0e6cdb25039844f980e6eba24039a0349ff66d3b25fd985009bf663dc24fd9a5ec9df66130a57d9845799f661b7247d985749ef662da25bd984289af666db20978a5ecc29d4e7b31ebd29ecdbfa4c7b309f121ecc5b44fbb36f192eecc22bcdbb31f8f26ecc330cebb31ec52aecd0764cbb309a322ecc21b4f3b30c6d2cecc30b4f0d169d9bb6c927663d4a71d9a2f494766106661d986dc9224283b309073f6cdeb24bdb32691376cc2c6c9db30a4734e45db663d4a56d9a7f487bc2cdb36fe9236cc7bc4f5b309f12d6cdb964d5b372d9256cda06485b172d98f5294b663dc262d986dc8f70a85b308013e6cc29b4b9b3) (ReplayFast.packedGroup 6 0xbb3322ac7ecc88ab08333c2ac28ccb0ab0d33342ac5dcc90ab09f3382ac242ca0ab0a8b302ac272c80ab0c2b3fcac23acbf2b0beb37cac22cc9f2b1ef33bcac7c2caf2b0ccb33cac7f2c8f2b0deb3dcac7d2cb72b471135cad2794972b699539cacdc1ca72b1f4f31cac3164872b3a8b3ecac2094bb2b09a536cac5e949b2b1e253acac3054ab2b3e0132cac7b148b2b21ef3ccac7ebcb32b0dd104e45a6563d4a499586d29c6563d325195930b8bd62c32b080120cac32a4fd2b70812f4ac9c8cdd2b0d5b274ac5d6ced2b08db2b4ac2144cd2b0a1b234ac346cf52b1f1b2d4ac36ccd52b0bb3254ac5d1ce52b1f07294ac2f1ca74962958f5290a562ffe7c958fec972561b726c95bec29325689227495bf8a9525619526495b840912561ab678958bad9625611b66895850d922561a3670958f8d942562e8e60958f8390256178e5ba4bf8ac2004be2b1ea5378ac5ffc9e2b6ee53b8ac2aa4ae2b16a9338ac7aa48e2b08653d8ac5994b62b4711358ad5f14962b7c51398aca20ca62b0c77318ac5dcc862b1f733e8ac23ccba2b0cf3368ac917c9a2b08333a8ac28ccaa2b1e33328ac34cc8a2b17013c8ac7cccb22b0db3348ac5c2c922b178b388ac5f2ca22b080b308ac7cac822b1e2b3f0ac2c2cbc2b0a41370adf1149c2b0a593b0ad1854ac2b1f4f330ac23a43eb1461585369e8562ffe5a158fee9a85693ca4a15a00a9c856182a52158f62988563f5e421585749f05610b25c15866e9b0562fda4c158b8c9d056133a54158b4e990563d3a4415869a9e0561a82581586bc9a056116a4815855a9c0563fa250158b7c9805615f22f1ea00ac3004ffcb17252ff2c3294dfcb0aa527f2db794efcb0d1b2bf2df714cfcb3a4123f2dea94f7cb09a32df2c5d1cd7cb0ac725f2c286ce7cb1f1b29f2c306cc7cb095b21f2c3104fbcb28812ef2c2dc414116de5860093796123675e58b2d957963e0e65e58463917966c4279e5a8d296796188269e585b890d1293cb0dbb38f2c2eeca3cb0a1b30f2c346c83cb0b073f72c5b1cbdcb08c728d25bb96844a4ee5be529db961a3656e58f8399b96118e46e5bdd29eb962d8e5ae58f639ab96178e4ae5850d9cb963c3652e58f8d98b96153642e5861d9f3961b765ce584fd9b396180e4ce58ffd9d39611b654e58fee99396134644e58f519e396170658e584009a3961a1248e58f529c3962ffe50e58fef98396c28a40e5a3bc9fd961b665f6585d99bd9610664f6585199dd963fa657658bb999d9613e6476584599ed963f165b658fe59ad962e024b6585209cd963dc25365bd5298d9680ca4365ae329f596182a5d6584129b5962e4a4d6586529d5962ede5565846499596120a456586649e5967c02596584889a596e2ca4965a73285eb2e2cb17ff28b2c24b4c2cb09ad20b2c24a4fccb0a8d2f32c5ac4dccb3621063b5399614da76658bff959961b9a6665913991996145a7a65859f969962d2a6a658f9a929962cfa72658b4e949962fb262658bf6909962ed27c658f0c82162b8cb09093632c342498cb1ea53a32c5ffca8cb0d453232c2f1488cb1ec53c32c2324b0cb1faf3432c20a490cb0b053832c2ba4a0cb0d893032c37442ef1406585d19fe9617aa5fa585529be9612a64fa586119de96182a57a58bd699e96c48a47a585e2878b2f74b17ff2dd2db6943fbd6ba585d192e96168673a5ace498912a74b083331d2c28cc874b1fd33ed2c22ccbb4b71a50b805b69610024da5a3bc9d6961b6655a585d999696106645a585199e6963fa659a584599a6962e0249a58f709c6963fba51a58b3698696174641a58bff9fa9613465ea58f519ba96f54a4ea58ff19da96184656a5864e99a96c48a46a5846192a92f54b17ff2d52c2d0cd54b17432552c2cfce54b1faf2952c5a54c54b1fd12152c2ba41a817ca58400972961a126ca58bff932962eb674a585dd952961c0e64a584e3912969b8a78a59a63962968ef268a586d992296176670a5841994296146660a58fe9902962ee67f2584f997c9611d66f258f7993c962e0277258f7095c96fc4a6725860a91c96104a7b258b9296c96194a6b25855292c96fb8a73258bb794c9611926325a58290c9619927d258496974967c026d25848893496125275258658954962d626525863b914966492792594e196496c00a69258ba392496158e7125850d944963e366125860d9049612b62ec0bf12c2424bc4b0da33712c2e8c9c4b17ff3b12c3514ac4b17c53312c7b148c4b1fe33d12ce904b44b1faf3512c7a4c944b08293912c258ca44b0d893112c3744eef1422584009f0963d4a5c258bff9b0963e9e4c25a3029d0961bc254258428990961b66442585d99e0962f66582584199a096146648258f199c0963fa650258485980963e1640258b059ff162e025fc5852c9bf1611d24fc5b0829df163f4a1f58abe2c7a94cf8b0aa923e2d1c44f78b7c512de2c5dccd78b1f7325e2c20cce78b0a3329e2c36ccc78b09b321e2c2c44f8897dc5865297716154a5d44b6e2c5f0c2ca54dc586849d716b38a0ba2aae2c5ffccb8b1fff22e2cb89cf38b41c50b3f5671618da69c5843692716d97271c5865294716154a3f00b0e2c28a42f6941c58fff9fb162fa65ec586e9835fadd8b087905fc53b16198609a2bb62c36acad8b17ab3362c7eac8d8b08333d62c78ccb58b17333562c79cc958b08f33962c2ccca58b1ef13162c27c4858b08013e62c2424b98b1eb13662c36c4998b0d893a62c23442e0154c58484993163d4a44c584c49e316116e58c58f54945e2d18b1fa1055b52316180270c5868494316112260c5b7a2903162e227f45862097d161a525744b7a2c30049e8b1e213ba2c5c8414115745a6c283002ce8b0bd523a2c316cf68b09fb2da2c301cd68b174725a2c3024e68b17ad29a2c268cc68b0df50f1650d162d8e7d459f889b512ba8b08072d225b5161a124d458f639d516178e55458f0d995163e3645458fcd9e5163ff65945846d9a516fc8a494584d69c5161192514586e485eb2c28b288320a2c24445bfd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f9cb6c6c20049b1b0b353ac6c7cd4ab1b0cb532c6d6be48b1b082104945e6361212598d8f529a6361b46498d8fff9c6361a8a518d8f7298636178a418d8f629fa36175e5e8dbc469ba3616064e8d8b3e9da36c51a568d86c499a363c4a468d85b29ea3612725a8d8b099aa361bfa4a8da9fc9ca36a26a528d9b8587cd2c51b09092146c2c24f91b09e12e46c7f34d91b2faf2646d8034e91b09c92a46c7cd4c91b0c792246c37448ab1788d8484962361a12688d8fff922363f0e708d8623942361436608d868d9023618367f0d86ad97c362cb66f0d846493c361052770db00695c361b12670d86b791c3613c27b0d8fe696c3613926b0d8fa892c3619a2730d8bdb94c365102630d8f3887fc2861b75f50b635f4367f5e7c50ae86c29b4da1b0c952686c2254ea1b790d2a86c5fb4ca1b0a113bdc514365c3a3c1ebc86d59546e01590d84849a4363d4a490d85369c4361b46510d8688984368ef2410d86d99f83617665e0d84199b83614664e0d8bb99d8361216560d85459983611d6460d8fe59e83618b25a0d9b859a83612724a0d8f1c9c8363c4a520d8492988361432420d860c9f0361b125c0d84b19b0362fda4c0dad7c9d0363f9a540d8b4e87cd2c81b0d092206c26a4f01b0ba90464560363cb2680d8664954a2901b0d113806d37d48ef1500d841999dd2c01b09092006c3444ffeb47792ffac36ccdfeb0bb327fac7eccefeb08332bfac28cccfeb0d3323fac5dccf7eb090b2dfac2a2cd7eb08eb25fac7f2ce7eb1f4b29fac206cc7eb0d8921fac3164fbeb56f52efac2784dbeb30ef32fa537d661b20db2bafacf4d4110555f5987782d92cbeb1ea522fac368cf3eb17ff2cfac7ffcd3eb0c2524fad5bd4e3eb093928fac28e4c3eb0d9320fac5b4cfdeb0a132f7ac584cddeb0dfd277ac3464edeb5af90f9a55bd63d4a66f586d191bd6184a7af5849c96bd616ca6af5851c92bd617fa72f586fe94bd61a3262f584b190bd64e467cf5ad7c973d61a266cf5848987cd299eb47f93a7acc18ca9eb166d327ac7c0c89eb58f504415e3d6ec8a1fe2ac7ac7df4d1eb0c03064e523d63d3670f584cd943d6143660f58f0d903d63f0e7f758f639f4c2beeb1fa920345bdd6129a5548a7bac5b84eeeb1ee12bbac2784d4e96775853691dd615667b7586d596dd690021620b5bac2e8c96eb0c0339bac308ca5095375840098dd61b6643758bd99f5d610665d758f199b5d63fa64d7586b99d5d6a8021700aabac7bc4caeb34230486515d63d6279758488965d6c7a269758fc8925d61b6671758419827caa2eb164104e4585d62eba0db4a0bac2784fceb09f12f3ac5b2412696e7586d9939d62f6676758419959d63c6666758fe9919d62ee67a7586b9969d6171a52c4b53ac200494eb1ea5393ac5c04a4eb7c51313ac7f4c84eb0c333e3ac58ccb8eb0b33363ac20a498eb0aa93a3ac20cca8eb0a33323ac78cc88eb17333c3ac36ccb0eb1e73343ac2fcc90eb0c0b383ac232ca0eb17cb303ac292c80eb0dcb3fdac7eacbf6b0db93bda5bed6dbf20ba2a7dac2b1cc00977b5848495ed6425e67b5ab2a91ed648be7bb58fc896ed6b6226bb58b1492ed6185273b5beda94ed6131a63b58f5290ed6fe223dc6bedac30fcbb6b17df36dac299c9b6b16573adac5fdcab6b169f32dadd2d48b6b1fff3cdadbc04b36b44f934dac377c936b1eef38dadfad4a36b708130dad92c4836b64e90b975fad61a125eb585d19bad6147e4eb58fe79dad62c9e56b5af9899ad63d7a46b5b4749ead611925ab5a0ec9aad6178a4ab586369cad610da52b5860a98ad6f85242b58ba99f2d616725cb592d79b2d63e064cb58f0d8211ae96b0e052a5ac3794c96b0a3f225ac3614f16b16852c5acbb1cd16b09df245ac7bbce16b1ebd285ac79bcc16b0a6d205ac59b4fe6b2d1f2f9adbc04de6b6d35279acc604ee6b0d1b2b9ac7c1cce6b4335239ac5fb4f66b0a9d2d9ac3274d66b6335259ace804e66b0dcd299ac5a743c696335860187f3a866b0a6d3e9ac7864ba6b1f5d0ffc5b4d614da4d35a89a9d4d62fda553584ca994d619ba45358fae9e4d610b259358ffc9a4d61bd249358f9b9c4d613a20cf0a89ac267414d961358400904d63d4a7e358bff978d63ffe6e358b7f938d63dfe76358f73958d613ce663586eb918d617ae7a358447968d6123e6a35868f928d612be723586af948d63d7e623584df908d616fe7c358bbf970d62cfe6c3584ff930d6a7aa74358702950d61b0a643584c2910d62d0a7835863b960d63f5e68358bb7920d63d52703586dc940d6dfaa60358f70900d613c27fd58b8097f5648be1fdeb7eac20049fab08513beac36ccafab17b333eac20cc8fab1e333deac7f4cb7ab0d7335eac5c0497ab16d139eac2ec460cd53d5bcaa98f562d7243d5bec29f756b3aa5dd584009b7562ffe4dd58f709d7561bc255d58b80997563e9e45d5ab2a9e7561772092eaceac5ffcd3ab1fdf24eac2004e3ab1ea528eac29b4c3ab17ff20ead8514fdab72d52f6ac24bcddab0bb9276ac7d3cedab42252b6ac5aa4cdab1665236ad1c44f5ab245f2d6ac5c04d5ab08e9256adf814b10972d5840094b563d4a62d5853690b56acaa7cd58688973562e026cd5be22933561b6674d585d9953563f6664d5841991356146678d58699963562ee668d584f992356121670d5854594356139660d586159035611d67f5585f597d563de66f558f8593d56199677558fe595d561bd667558fa591d568e227b55b4ca96d566e0e6b55862c92d567516735584d294d562f4a63558f1290d567c027d5590f79755613926d558b20935563c827555842c955563e6a6555850c915562d3a17ecbcaac2004b2ab1ea534aac5ffc92ab629538aac24bca2ab1eb930aaca50c82ab7d853f2ad5954bcab1701372ad1244eca94e55843898f42ecab6195292a559563fa666558b199195610667a558f19969561b666a558479929566b067255a388977e2a4ab1ea5312ac5ffc84ab1ee13e2ac7f74b8ab1fdf362ac344498ab7c453a2ac36cca8ab) (ReplayFast.packedGroup 6 0x569d841999a762eba469d86159ea76c38a6774ad4ec2004d53b0909254ec29b4e53b0da3294ec5ffcc53b1fff214ec2144f93b0db32e4ec2eccd93b17b3264ec7ecce93b08332a4ec28ccc93b1e33224ec34ccf13b1fd32c4ec5dccd13b09f3244ec7fcce13b094b284ec30acc13b08eb204ec22ccfe3b1ef32f8ec5fccde3b1f8b278ec332cee3b1fcb2b8ec59acce3b0d73238ec582cf63b1f4b2d8ecbb1cd63b421d258ec2444e63b1611298ec3624c63b1701218ede874fa3b17ed2e8ec2d74da3b4e1d268ec2164ea3b29972a8ec5da4ca3b0ae9228ec5904f23b09412c8ec35fcd23b0baf248ed95b4e23b0963288ec2df4c23b1e93208ec7cd4fc3b17cd2f0ec7b24dc3b761d049f5387619ba0a6cbb0ec2e8cac3b164d330ecee5c8c3b3a570ff15e87612125a1d85369a876a26a4a1d8f749c8761a82521d8b4e988762d921f34a10ec29b4f83b60ed2e0ec79b4d83b5135260ed5074e83b0d9d042c550761002641d8484910763d4a781d86d196076cfda681d8bd1920763cfa701d8f9a940763f9a601d8689900762c267fed86c497fb616ca6fed8f1493fb6144a77ed9e8e95fb614421718b3f6c20048fdb09093df6c7a94b7db0da335f6c258c97db6ded39f6c3624a7db1f2d31f6c349487db09293ef6c2084bbdb08710b8c5b7b610024ded84849d7b614da55ed8fff997b6e5da45ed94cb9e7b63d3a59ed8b4e9a7b61afe49ed8f9a9c7b62f9a51ed8b64987b63d9241ed849f9fbb61a825eed8bbc9bbb62c9a4eed9b809dbb6175e56ed841099bb62c3246ed86619ebb660ce5aed99af9abb613464aedbdd685edae5db08012976c2424c5db1ea52176c29b4f9db0da32e76c5e74d9db1ee92676c7cd4e9db37012a76c7b24c9db0a212276d23b4f1db0b652c76c314cd1db0a530bda523b61b4670ed86c9943b6172617b4b076c242481db1ea53fb6c29b4bedb0da337b6c5ffc9edb17ed3bb6dd5b4aedb096333b6c2df48edb1efd3db6d35b4b6db17b535b6c7cb496db0a5339b6c2e4ca6db0d8931b6c2d9486db1ec93eb6c7cd4badb0cdd36b6df1b410b14d6d846e829b2eadb0da32ab6c5e8cb2d9656d8f52915b63f9a796d856282722b2db080134b6c242492db1ea538b6c29b4a2db0da330b6c337482db175d3f36c2374bcdb08593736c5ed49cdb7c6d3b36c2cb4acdb0d893336c7f348cdb0ac53d36c2724b4db1f353536c590494db0a133936cdc04a4db0b653136d9dd484db0c7105925f1b610025c6d84849b1b612824c6d9b809d1b61bd2546d84ca991b6ceea446d97d79e1b614520d88ac36c29b4d0db51353388521b63d4a706d8fff941b6160a606d8b82901b6120a7fad8f8297eb6175e6fad8bdb93eb61ade77ad86bf95eb67b8e67ad952f91eb666be7bad8ba396eb64122640cb5d6c7a94975b1fff39d6c7f64a75b0ddf31d6c21d4875b0d113ed6df614bb5b412d36d6d50b49b5b1ea53ad6c368cab5b450d32d6c36cc8b5b0bb33cd6c7eccb35b083334d6c28cc935b0d3338d6c5dcca35b09f330d6c242c835b0a8b3f56c23acbd5b1ef33756c7c2c9d5b1fcb3b56c7d2cad5b0c593356d94b48d5b5f2d3d56dfb34b55b09093556c7a94955b3a8b3956c2694a55b1e253156c3624855b1fcd3e56c2724b95b64ad3656c78e4995b0dfd3a56d4fe4a95b1e7d3142592b614da44ada4569e2b63e6a58ad8f3e9a2b619ba17eca456c2004e15b0a6d2856c2254c15b1e412056c5fb4fe5b0b193c8657cb610026f2d848493cb63d4a772d853695cb61b46672d84f091cb64e467b2d86c496cb63c4a6b2da40692cb61272732dae8694cb61632632d841090cb617fa7d2da9fc974b612526d2d84b1934b62d3a752d865a954b67e161e34b296c20048a5b09093c96c7a94b25b0da53496d2034925b69953896c2784a25b27233096d03341b11412dba169f8b68a1a5e2d86d99b8b617664e2d84199d8b61466562d8bb9998b61216462d85459e8b63e165a2d862c9a8b6d85a4a2d9b859a652e45b09e12916c7f34c45b1f352116c2724f85b0b132e16c7a54bc996c2da7e6930b62dfa590cba16c7a94a85b0aa93216c2e94885b47113c16c5dccb05b1f733416c33cc905b08333816c28cca05b0d333016c36cc805b168b3fe6c2c2cbf9b0b9137e6c3164fa194fcd84849df363d4a57cd86d199f368a1a47cd86d99ef3617665bcd8fd99af3610664bcd85199cf361a6653cd8bb998f3613e643cd84859f73615165dcd84c59b73611d64dcd8f799d7363f1655cd8665997363f9645cd86f59e7363e9659cd862c9a736d99a49cdbcc29c7368d9a51cd86c49873613c241cda7669fb3612c65ecd84929bb3617fa0938a766c7ffced9b4c4d2b66c2ebccd9b1ec53fa651b361a127acd8f5296b361b466acd841492b363c4a72cd846494b36127262cd85e290b3617fa7ccd84b1973366e167f4cb666c2004999b09093a66c7a94a99b0da33266c7a4c899b09633c66de634b19b7f4d3466c2784919b27233866c3624a19b1e253066c28e4819b082131e85fd3612125f4d8f529bd361b464f4da5a69dd36134a574d868999d361226474d85629ed3614725b4d849c9ad36ea9a0d88a5a6c7a94e69b0da329a6d3934c69b554d21a6c7894fa9b0b652ea6c28e4da9b093926a6c584cea9b0dfd36c6555361002654d8484915363d4a794d86c4965363f9a694d84e4925363e6a714d8f2094536f21a614daf269053616267e4d8bd28febabc9b0a6d3726c7e7440b54e4d84849d9363d4a564d86d1999362cfa464d85099e93616065a4d85b29a9363f0e4a4d84239c9363c4a524d850d989363c36424d86c49f1362fb65c4d8b4d9b1361476580ca626c2424e89b1ea52a26c29b4c89b1f452226d4134f09b0d892c26d8a34d09b1e7d2426c5fb4e09b0dfd2c86541361002604d8f529013614da7f8d86d197e363c4a6f8d85b293e361472778d849c95e361426678d8b0991e3618267b8d86fe96e36a7f26b8db6c692e364e46738d868c94e361042638d863c90e3612527d8d86bc97636196a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70813f81d180cbe071f713781c2e8c9e070a3f3b81c7f3cae0717b93381c220c8e0740693d81c7e1cb60708473581c311c96070a473981c286ca6071e1b3181c346c86070b1b3e81c351cba0716c73681c231c9a0709073a81c7f8caa070c6d3281c21b48a071f133c81c96bcb20752033481c328c92070aad3881c5a141645510384c69840e1a9a410384a69f80eec065e038f3b9b80edba24e03a6689c942ec071ea52b01cc3bccc071f0505b25180e5b321eb6bd01ca65cab895a0385369a80eb8064a038bf69c80e55ce0a6ca901c2e8cc4071ea32101c268cf807095338fc5700e12fa6c03867482b6298071ea53a01c2214abe954038bff9900e3ffe4403853f9e00e2cfe580384bf9a00e3ece4803866b9c00e121e5003840f9800e10be4003865f9fff6fdfa5ffd87029bff63fba57fca7fec2c64effb0dfd069c55ff63d4a67fd8fff91ff6160a7bfd8b8296ff6120a6bfd8f8292ff6175e73fd8bdb94ff61ade63fdaae290ff61afe7dfd8684977f67b8e6dfd952f937f62e8e75fd8563957f6143665fd8f8d917f6183679fd86ad967f612b669fd9440927f6c81a71fd8504947f61c1261fd8f38907f63c6208c8bf7ed3bf4bdfb5afd3ec25bbf6d5fa0800a77ed53f4edfb7cfd2b7ec3784f5f966fd8f5291bf6a5fa0da2bd7ecd51cb5fb087517635abf619b24afd8fac9cbf6146a5174a97ec2494c5fb0c39217ed541412c57cfd8fff973f61a9e6cfd8fdc933f63fba74fdac7e98ef2a9fb1fff327ec28bc89fb17b93c7ed4774a1f958fd94cb90712d1fb0a9d064e523f62f660990b87ec28c419e150fd94cb983f6ab8a5f7ca07ec594cfefb160d0bda57df612126f7d8f5293df614da777d86d195df63ffe677d8fee91df6e77a7b7d86f096df610a26b7d86d992df61766737d8bd994df63f66637d841990df614667d7d8f19975f61a666d7d8fe9935f62ee6757d8485955f61856657d8475915f617d6797d8f79965f63e16697d8b05925f63e96717d852c945f6aa0a617d84b1905f6b77a7e7da9fc979f619ba6e7d846e939f62eba767d8fae959f610b2667dbd3e919f688fa0ddebd3ec7a94b4fb0da3353ec7ffc94fb0c65393ec2e4ca4fb0cd9313ec377c84fb08013e3ec2424b8fb48ed363ec7ad498fb09113a3ec5844a8fb1fd5323ed1ef41b11447dac3e9e1f6d70a0b64ac3ec2004d0fb0909243ec7a94e0fb0da3283ec2694c0fb0d25203ec294cff7b0cd92fdec7d64df7b0d8927dec7ad4ef7b17b52bdec7f54cf7b161123dec2724f77b16411b8056ef614da6bbd8b4e92ef61b3a08d8b9dec7ffca77b0d4f31ded6774877b0e053edec7d94db795dbd843a91de2db7b1fff26ded0cf4eb7b713d2adec28bccb7b563d22dec7a94f37b1fff2cded06f4d37b299724dedbaf4e37b0d7f28dec7aa4c37b0d850bdb506f63ffe7ebd840c97af6f3ba0d6eb75ec7a949d7b0a6d3b5ec7ffcad7b2997335ec35fc8d7b0d853d5ec2614b57b1685355ec5edc957b0baf395ec35bca57b0c25315ed42f4857b08593e5ec282cb97b241f365ec28cc997b09e13a5ec3344a97b1745325ec7bcc897b1f8b3c5ec35acb17b656d345ec5de4917b6fe1385ec7a743c8550bd8400982f614da40bd86ce9fcf615d25f3d8bf69bcf62eba4f3d8fae9dcf6a67a573d8b8099cf61866473d8b199ecf614665b3d8f199acf62d164b3d86859ccf618b21638a99ec26c4c67b0a1115cc50cf63ffe7d3d8fda974f6fb0a6d3d86ef934f6c28a753db800954f68ef2653d86d9914f61066793d8fe9964f61566693dbdee924f67a7a743cb89ec7ffca27b47f9309ec346c827b1f073f1ed53d4bc7b1f87371ec286c9c7b1e3b3b1ed18f4ac7b51dd3ec2598f62f1a76c4a31ecbb1cf47b08752d1ed8514d47b7001251ed1de4e47b0db3291ec20ccc47b1fd3211ec2accf87b603d2e1edef74d87b0811261edffa4e87b1fff2a1ec35fcc87b0d85221ec2614f07b16852c1ec5edcd07b0baf241ec35bce07b1619281ed3dd4dfa9603d8536900f62cda7fdd8fe997f7615666fddbdee93f763fd277dd855c95f76180667dd864e91f76153a68acbdeec29b4b7bb1fff35eec216497bb299739eec3674a7bb0d7f31eec5fb487bb0d853eeec2614bbbb168536eed35b49bbb17b73aeec2ebcabbb0d6f32eec2ba48bbb4d291b805e7762d0a2ffeaceec7ffcd3bb6bad24eec28bce3bb61dd28eec21d41bbd61dd8f529077614da7edd86d197b763ffe6eddbec293b765a3e76dda43695b76a4ba66dd865491b7615527add8b5496b763d526add86b292b76174a72dd843294b768e2262dd944190b762f6e7cdd8bb9973763ee66cdd84799337615e674dd841995376146664dd8f19913762e6678dd8f99963761b6668dd8439923762f1670dd8be594376115660dd84059037614967f5d8f9597d762fd66f5d86c593d763c56775d8f7595d76e4ba675dbc4291d761bbe7b5db52e96d7617226b5daf8892d762c22735da72e94d769c3a635da9fc90d765f3a7d5d8b8c97576a26a6d5d86a093576532e755dac36955763d3a655d8b4e91576116a795d8b5a96576156a695d8f9a92576db8a715d84b194576179a615d8b3a9057618627e5d8426979761af26e5d8b7c878329cbb0a6d3b2ec2164acbb2997332ecbe748cbb0ae93d2eccd7cb4bb1f5d37625a9762dc24a5d8f709bc02e4bb29971ee3549761212625d8536909762cda7c5dad4e971762dc26c5d8f709317613c2745db780951768ff2645d868d911763e0e785daa7a9617691ea685d8fc3921761436705d8f1d94176cb3a605d854e90176193a7f9d860197e76eb3a6f9d96ff93e763f22779d86d995e761066679d8fe991e762ee67b9d9b8096e761b126b9d86e092e761052739dba0e94e763ffe639d844890e763fd27d9d8b0c976761ade6d9d8b92936762e220ab8bacec7ffcab3b644506ef5967614da459d8fff9e6762fda599d86ef9a6761212499d85369c67648be519da3bc98676c88a419d9ecf9fa769ada5e9d9b809ba761b664e9d86c49da761232) (ReplayFast.packedGroup 6 0x16af2689c79bcea2717ed2a89c7da4ca2735432289c7a74f22716192c89c5de4d22716d10b805244e14da7113ae019444e2fda6113ad519044e10ea7e13a3bc9784ec20a6e1386d99384e176676138bd99584e3f6666139ecf9184e10667a1385199684e3c666a1386999284e3fa6721385399484e1216621385459084e13967c1386159704e2c566c138b959304e11d674138f799504e199664138fe59104e1bd6781385559604e3e966813840d9404a902709093809c2624a2f1501385369804e97864013a1f19ff8ecdc65fe38b939bf8e162e4fe38f7b9df8e2c1e57e38b8799f8e131e47e38f5e9ef8ea7c65be384c29af8e3eee4be3ae019cf8ed15a3542a9f1c8fb4c7c717e5276450f8e2cda7de385d19778e17aa6de384c19378e1b0675e38b719578e183a65e38f0e9178e16c679e384719678e17fe69e38f5e9278e194671e38ba39478e3e8e61e384639078e14367ee38f0d97b8e1a366ee384c393b8e2d0e76e3862395b8e15fa2d84b371c20048dc70a6d3d71c59b4b5c760e33571c2c7495c716e73971c275ca5c716bf3171df20c85c74b113e71c7f64b9c717e53671c279499c726e93a71c21dca9c75c033271c5fb489c70a193c71cb30cb1c708e93471cfa5c91c717013871c21d4a1c70a1137615838edec640e385cf9fd8ed4d25f63a03185a7adec71ea527b1c368ceec717ff2bb1c7ffccec7446323b1c7d34f6c70d672db1c5d5cd6c717ef25b1c7e8ce6c70c6329b1c7efcc6c716d321b1c7af4fac779632eb1c3814dac7168526b1c2614eac70b652ab1c25bccac709af22b1c309448e5796385369658eb80669638bf69258e16ba7163af319458e2f72616384179058e7d2e7e63843a87b7abcc71ea53731c59b49cc70ba33b31d92c4acc758633331de2e48cc70d1b3d31c36dcb4c71f073531c231c94c717053931c3274a4c709a33131c2d9484c77ac93e31c350cb8c70a5d3631c209498c70c6d3a31c21b4a8c7301d3231d0c343fc54463bed19e18e10ea4062ac31c3424d0c70e07285c5218e6d827063b4f89418e2f766063976c9b7c280c71ea53fd1c29b4bf475c0337d1c5fb49f476dc33bd1c3694af477dc333d1c29648f470b990fac5ee8e2c6e5ba3864f9ae8e182e4ba38f3b9ce8e3f5253a3936498e8e2f7243a3bb5c92912fb470a6d2ed1c3754db475c0326d1c5fb4eb470b5d2ad1d888ccb470a3f22d1c7af4f34762a32cd1c595cd3471eef24d1c368ce3475aa328d1c299cc3474cc920d1dc204fd4778b92f51d2c8cdd471fd92751c2964ed4755052b51c3364cd4709632351c59f4f5471e93378156a8e2d0a6aa384c292a8e2d5e72a38f3794a8e3c323542b151c5f94854716e53e51c2794b94717b93651c595c994708013a51c2424a9470d093251c2e8c89474b233c51c7914b1470da73451c373c91475bc33851c2864a1475a033051cd50c81470a113f91c7844be470caf3791c5c049e470d893b91c23a4ae4779053391cb30c8e470def3d91c32dcb64717313591c330c7d794b2384009cc8e121253238f5298c8e14da43238fff9f48e9c465d2386539b48eb7864d23850c9d48eb406552385089948e3c2245238b809e48e1b12592384749a48ef20a4923842c9c48e598651238b3a9848e109a412384829f88e11ba5e238fae9b88e14e20b0ca711c2004ec471ea52b11c9b24cc471fcf2311c7adcf4475bc32d11c2864d4475a032511c5c14e44708592911c2844523562238b369088e10fe7c23958f9708e3d7a6c2386039308e1c0e742384839508e14366423868d9108e1636782385839608e118e682385239208e193a7023bbe19408e13ca60238bdc9008e13467fc3861797f0e11866fc3850c93f0e6a860daebbe1d13e4af87088333e1c26148f87167d3de1cfde41b5d5bc38f529af0e2f4a4b82a5e1c2634e787094d29e1cf71cc7876dd121e1c7efc9c057dc386889770e143277fcb6e1c20049b871ea53ae1c29b4ab870da332e1cd51c8b8761053ce1d35b4b387175d34e1c29649387170138e1d5414a387161130e1c258c838717b53f61d23b4bd870a5305b25bb0e13224ec386d99db0e176656c38fd999b0e106646c385199eb0e1a665ac38fe99ab0e2ee64ac384859cb0e151652c384e598b0e1b5642c384759f30e3de65cc38f859b30e19964cc38fe59d30e1bd654c38fa59930e1baa44c38fee9e30e100258c384849a30e3d4a48c385369c30e1b4650c38bff9830ed30640c386d29fd0e2f4a5f43a5c19bd0e14b24f43aa829dd0e19b257438fac99d0e12c647438b3e9ed0e12fa5b43851a9ad0e2ed24b438f499cd0e1a4a53438bf698d0e1b12434385ae9f50e19925d43b77e9b50e13924d438b809d50e3ea2554386e09950e187e4543b4a19e50e2efe59438be99f20ad2877a0324a1c5a7ce28717ff28a1dde0cc2871fdf20a1ca65cfc8716572f21c5fdcdc870a672721d590cec8717b90fe75590e180266438b369190e17aa7a4384489690e11066a438fc39290e108e724385239490e143662438f0d9090e16367c43860d9710e160e6c43844d9310e2d36744386439510e120e644386209110e193a78438ff09610e563e68438bca9210e1382704386ae9410e510260438fb49010edf067f838f3b97e0e11861736b7c1dbc0c9f076fe11d475de0e131a578386a699e0e129a478386269ee0e532e5b838f3b9ae0ee4a21f3ea5c1c2004e707090929c1c7a94c7070da321c1c7894fb0709252ec1c3624db07096326c1c7f34eb070d7d2ac1c2c4ccb07656d22c1c2b64f30717352cc1c5904bc9969838b4f9260e3d4a718385369460e1b466183ad019060e14b27e83aa8297a0e19b26e8384b193a0e2cfa768384be95a0e3d2666838bf691a0e16ba7a83a54196a0e11a66a83b30195712950717ff3941d8a0c3fbd528394cb827fac5077c832141c5fdce9057c838b369720e1a3a6c838f179320e2f724b10ba41c30fca90751033241c299c89071ea53c41d580cb10709df3441c595c91071eef3841c7f3ca10717b93041d1cc48107)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a0b84e79c82e1b0a520b99de9882e3d7a4a44a105d1c44f81717ef2e05d56cc3f7d6c0b850f9302e2d7e4710ba05d4ccc10fd540b8f6f9902e2dde4710a205d204cf01708512c05c2644d0171fb52405c21d4e017600b2805c7b7c8015600ba9e890f8a801708013ff9c2424bfe7166d37f9c2e8c9fe75ef33bf9c2c74afe7171d33f9c21f48fe70c7d3df9c378cb7e70be335f9c5b9c97e709d739f9c5d8ca7e77c8331f9d2c4487e70aff3ef9c2534bbe71ebd36f9c78449be70a113af9c5f94abe709e532f9c340c8be70d893cf9c5c04b3e70c4734f9dbbf493e708e938f9c346ca3e7083930f9cb30c83e708773f79c83a46c415ef3bc199bbced4d24ef38bfb9dbcef1e656f384ef99bce3dde46f3851f9ebce18025af386849abce3d7a4af3a6799cbce3d6e52f386c298bcea5a642f385339f3ce96665cf386a89b3ce16a20c08a679c3794e9e717e52a79c7ea4c9e70a672279c585c9d9178f38fb8963cee1e668f38bf2923ce80d20a3eb879c277ca1e71eef3079c28fc81e71ebd3fb9c299cbee7165737b9c20049ee71ea53bb9c5c14aee75c0333b9d25cc8ee753733db9c2844b6e72f6f35b9c5c0496e76efd39b9c23a4632d53738fe798dce14b243738bdc9f5cee1f25d738fac9b5ce1a364d738fb49d5ce16f655738f83995ce118e45738b579e5ce3d46597384d19a5ce11864d52a4b9c5ffce2e75aa3059e545ce14ea7672b0b9c29b482e70da33f39c37f4bce70bfd3739c5fb49ce7722d04b15d9ce3d4a5673a619999ce195246738b549e9ce3d525a7385d29a9ce7b8e4a73a1f19c9cef8e6527384c7989cefe02427386c2824daf8e772332e39da1ccd8e70adf2639c58dce8e7087f2a39c327cc8e70c172239dee8cf0e71e772c39c2794837168738f5e921cedf66707385c2941ce134e607386cb901ce11de7fb385f797eceb36654c4b7d9d92cc9f6708753bd9deaccaf67533333d9d56cc8f670da73dd9c2e5cb76717ef35d9c32dc9767471139d9c3614a767177331d9ce674876708333ed9c346cbb670db336d9c2eec9b67312f3ad9ccef46d8155b3b8d9996ce1ace45b38bab9e6ce1b6e59b386c29a6cef17249b38bdc89b22e367471128d9c5dccc3670cf320d9c20ccfd670d332f59c36ccdd67170b2759c2c2ced670b912b59d7c44cd670d112359c2964cc297ab3860096ace2cda6ab3858a92ace2e2a72b3862b94ace15de62b385cf90ace2f3e7cb38b5b972ce85f26cb3a388932ce677a74b38bb9952ce6c5e21a2b259c5a7c896753333c59dbcccb16717ef3459d1c44916717733859c7dcca16708333059c28cc81670db33f99c5c2cbe67168b2a995bcce3dbe4f33a3889dcce2ee657338fb999cce1066473385199ecce1b665b338b859acce2d166532a599de2e4e66717b9251954cce1a12633385d190cce2fc67d3385b3974ce3eae6d338f24934ce176e753386c28be22aa671eef3299c30048a670d093c99d84ccb2670d513499c2d44926716173899c3614a26752d30604584cefc66413386c287adafc674e332f19c299cdc6778b90f5b538ce14da76338bdc958ce946666338653918ceb8067a3390d1968ce2fda6a338f488ab9a946726c90f5b5c8ce2cda5233858e988ce2dce423384eb9f0ce96225c33843b9b0ce13ca26e8a619d204ce86771532a19c2144c86708752219d20ccf067098d2c19c2534d0671fbf3568520ce87c670338bfb940ce3dbe60338f52900ce2cda7fd385d197f4ed3a66fd3858e93f4e10fa77d3863e95f4e2dce67d384eb91f4ef9067bd3a58896f4e15fe6bd38f5e92f4e2fca73d384f294f4e1a0663d3937490f4e188e7dd3843b9774e2e0a6dd3868d9374ed72675d384639574e2f5e65d384d19174e198679d3869f9674e1b1a7430b4e9da9a493a70d0938e9d074ca3a71f4930e9d764cbda541d3aec99fb4ec7266ed2af69c7bbcdda76ad32769c3394eda71ee52b69c5f94cda71fa92369c36a4f5a717a92d69d2ea4147d6ad3851f92b4e3d7a72d38b2b9e34aa5a70c5b3169c596c85a7095b3e69c286cb9a70d1b3669c7c6c99a716c73a69c381ca9a70ac73269c31b489a7520304365e34e14ce58d385369a34e2cda48d3be299c34e3fb250d38bdc9834e948a40d3ac319fd4e1a365f5385bd9bd4e3e0e4f5384639dd4e3d46575384d199d4e9aa647538ff69ed4e153a5b53bd649ad4e11864b53852e9cd4e1a865353b78198d4e2fda435386369f54e10da5d53a5519b54e114a301ca6a9c3004eaa7166d2aa9c3274caa71edd22a9c2f74f2a71f032ca9c3354d2a71ed524a9c2304e211715386d99454e176661538bd99054e3f667e5384199794e14666e538f199394e1a6676538fe99594e14e666538bb99194e12167a5385459694e13966a5386159294e2c5672538b959494e11d662538f799094e3e165412be29c2004b8a709093629c7a9498a70a6d3a29d6a4ca8a726c93229c7adc88a71fcf3c29c2644b0a717053429c284490a71e113829ce8dca0a717ed3029c286480a708593fc9c23a4bf27170137c9c7f4c9f2716333bc9c20ccaf271e3333c9c23cc8f270d893dc9c3324b727242f13bb5ae4e14da4b939aa19ce4e19ba53939d1b85fb2c7271f4d21c9d6a4cfb275dbd04ef5764e1c0a6d93b2c99364e3f7e7593ad499564ebb7a0a3eb2c9c36148b2716853cc9c2614b3274f1334c9c242493270a6d38c9c368ca32708cd30c9c26bc8327096f3f49c7da4bd2735433749c33749d2708193b49c5fb4ad27097d3349d44d48d2751f93d49c21d47d5d5a9386d99aa4e17664a938bd99ca4e3f665293841998a4e146642938f199f24e1a665c938fe99b24e14e64c938bb99d24e1216549385459924e1396449386159e24e2c5658938b959a24e11d648938f799c24e3e16509386659824e3f96409386f59fc4e15565f138fa59bc4e103666e2a789c2004ee270a6d2b89d244cce27170b2389c7c2cf627088b2d89c20ccd6270a332589c78cce6271fd32989c2eccc627084b2189d76f4fa275aa32e89c7adcda27) (ReplayFast.packedGroup 6 0xa6d3ff5c368cbfd717ff37f5df5ac9fd754eb3bf5c7d34afd708cd33f5c33348fd716cd3df5c799cb7d70d6735f5c5d5c97d70a0f39f5c5fbca7d70b9f31f5c5afc87d71ebf3ef5c2efcbbd71fbf36f5c26bc9bd769ab3af5c24d4abd70a7532f5c7af48bd709853cf5c59f4b3d7097d34f5d472c93d717ed38f5d2b2ca3d70b5d30f5c36dc83d762eb3f75ddbacbdd70cf13775c5dd49dd71e4104ca5dbae2caa56eb840099bae3d6a46eb84da9ebae2dfa5aeb85e09abae1a064aeb8b809cbaecb6252eb8b4a858fac5d708012175c27c4f9d71ef12e75c7904d9d717012675c2f04e9d70c2120d5553ae100264eb8484913ae14da78eb86d1963ae12c668eba7b5923ae16c270eb8bb0943ae3ec260ebb7b5903ae2fda7f6b8f7e97dae9ada0db4b7b5d781414d94f6b84009ddae1212576b853699dae1b12476b8f969edae12225b6b84949adae81fa4b6b8f7e9cdae17fa536b8bf698dae14b2436ba402986aafad708012eb5c2424dad717ff26b5c3144ead70a512ab5c5944cad70a2722b5c245cf2d709972cb5c7e5cd2d70b5724b5c5b5ce2d70dd728b5c7f5cc2d70a3720b5c33c4fcd70a752f35c7af4dcd70a172735d472c9595766b86d1959ae3dbe666b84b1919ae14ae4a6abd35db744b4d770313535c2534102d4a6b84849c9ae14da526b8633989ae1baa426b86c49f1aee8d65c6b869a9b1ae12fa4c6ba03585fb2e8d709092a35c3624c8d7406b2235c29b4f0d71fff2c35c5fb4d0d75af92435c25f4e0d70a952835c3044c0d7082d17ea501ae10027fab848497eae14da6fab846e93eae2eba77ab866e95eae3eba67abb08291eae2ca67bab8b8096eae87226bab8514858829757175539555ceae146e53ab840098eae121243ab8f529f6ae3ffe5dab85289b6ae2ca24dab846b9d6ae169a55ab850b996ae3d5245ab985182bc2f3571f712cd5d01a4c6d169ab8484926ae1b4671ab8466946ae2d9a0b34b0d5c7ec42e0141ab84849faae1b465eab86669baae2d9a09b4a755c2424ed571ea52b55c368ccd5709632355c3624f55709c92d55c7f54d5571eb52555c2e4cbd8572ab8bff94aaefa5662ab8f7390aae1bae7cab848f972ae3d7e6cab9f13932ae10ea74abb0a2952aefb0a64abb09a912ae2c2278abbc22962aef88a68ab86d9922ae176670ab8fd9942ae106660ab8519902ae1a667f2b8bb997cae12166f2b854593cae1856772b847595cae3e16672b8fa591cae8e224062bd95c2004b6570a6d3595c284496573a373995c5c04a65717ed3195c23a486570a1916615f4ae10025d2b84849b4ae3d4a4d2b85369d4ae1b46552b8fff994aef796452bb1659e4ae12c2592b85b09a4ae2ec2492b8fb09c4ae2d12512b8f44984ae184e412b86939f8ae3d4e5e2b8bd39b8ae12ce4e2b8bb39d8ae19ce562b85f3998ae102e462b853a9e8ae129a5a2b8f5e9a8aea3964a2ba5659c8ae2c4e522b8f54988ae1322422b86d99f0ae17665c2b8fd99b0ae10664c2b85199d0ae1a66542b8615990ae1b56442b84759e0ae3e16582b8fa59a0aeaa0a482b866c9c0ae12c6502b84be980ae2fda402b86339ff2e3d4a5fcb86d19bf2e10ea4fcb8f7e9df2e176a57cb852999f2e172647cb8b8282d92f79708012de5c2424d7971fff25e5c3144e7970a5129e5c5944c7970a2721e5c245cfb9709972ee5c7e5cdb970b5726e5c235ceb9716d72ae5c7f5ccb970a3722e5c29d4f397094d2ce5c7af4d39746cb24e5c295ce39761cb28e5c3794c7c561cba5659072e142e7ecb8f5297b2e10ea6ecb842893b2e2f6676cb8f1995b2e1ae666cb8b82833c28d971ea53d65c32a4b5971ea93565c285c95970d853965c9b24a59717b9252258b2e3d4a42cb8fff9f32eb2965ccb853f9b32e12fe4ccb8fb39d32e19ae54cb84879932e3fde44cb842f9e32e117e58cb86bf9a32ea80648cb8f5e9c32e195250cb8b549832e3d5240cba3889fd2e2f6e5f4b9ee39bd2e2ee64f4b86799dd2e1b0a574b841999d2e1a66474b86d99ed2e2e165b4b85859ad2ea6964b4b8fda9cd2eed66339ea9a5c7ffcc697399d21a5c346cfa970c472ea5c377cda97087526a5c2e44ea970d112aa5c2964ca970a2f22a5c3364f29717b913415652ebe16694b86059252e1416714b8b059452e1066614b85199052e3c667e4b8fe99792e2ee66e4b84859392e1166764b8f859592e2f66664ba5259192e2dee7a4b85079692ed2166a4baede85fda949778333925c59b4a4970ba33125dfc2c84977b8b3e25c2c74b897087d3625c31f498970de33a25c2f8ca89716e73225c275c88970a1f3c25c5afcb09717633425c2bfc90976c0b3825c29d4a0971ebd3025c2144809709913fc5df20cbf174b1137c5c340c9f1717e53bc5c2794af170c4733c5c346c8f17528b20f95ee2e3d4a5b8baac59ae2e19524b8b8b549ce2e3d52538ba1c598e2e14ea5d8aa1c5c23bcfb170b9f23885762ea8166d8b843a9362eec16758b868882e42ab17481332c5c21448b1709913cc5c7ed4b317087534c5da9a49317418b38c5c3394a3171ee530c5c3794ada5418b84ef9fa2e3dbe5e8b851f9ba2e3d7a4e8ba2459da2e3dde568b853399a2e2cae468ba9459ea2e14b25a8ba9b99aa2e3eb24a8b84c29ca2e3ed216aea945c2004c51709092145c7844f9170a112e45c3624d91717012645c23a4e91708d12a45c2b64c9170c3506a05122e3d7a788b8f779622e3d6e688b86c29222ea5a6708bb0459422e14ce4b32b045c300481175cf306845fc2e14ea43e2af85c7a94de1751732785c36acee1717ab2b85c7eacce1708332385c78ccf61717332d85c36ccd61716f32585c5c2ce617086b2985c23ccc6170d0b2185c2cccfa17440b2e85c32a4da1716a92685c7aa4ea173dc72a85db02cca17690b2285dc42cf217171f2c85c2efc8e21690b8b7b9242e141e4710b885d502ca21708753085c2e4482170d113f05c29d4bc17760b3705c23bc9c177ab3056f5d82ee816560ba1059982e170a460b84d39e82e1b2e5a0baa629a82e113e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5dfb8bc29b7ee3f4a4dfb84329d7ee18ca55fb84d2997ee118a45fb85a29e7ee198a59fbac0d9a7eeea3649fb8fda9c7ee10ea51fb863a987ee18ce41fb852b9fbee3dbe6efaaf7dc2534146d6efbbc1993bee2ffe76fbba3d95bee3fbe66fb8b3691bee17467afba3bd96bee163a6afb8b8e92bee10fa72fb863e94bee1bc662fb85f190bee2dce7cfb84eb973ee15fe6cfbbe41933ee962274fb8f5e953ee2fca64fb84f2913ee1a0678fb8fc3963ee188e68fb8523923ee143670fb868d943ee163660fb860d903ee1ab67f7b8b2d97dee120e6f7b863693dee10da777b92c595dee125a677ba0a0821da8ef76a693dbdc7bbcb6f75d7b35bdc5c9c96f70b1739bdc583ca6f7098f31bdc7ddc86f71ebd3ebdc2614a7c55d7b84ef9b5ee12124d7b86d19d5ee147e557bbfdd995ee3fa6457b86199e5ee2c66597b84999a5ee3d7a497b84199c5ee1466517b8f19985ee1a66417b86d99f9ee14965e7b84799b9ee15d64e7b85c59d9ee1322567b86c4999ee12c6467b843c9e9ee10525a7b86149a9ee3d264a7b8b2b9c9ee14ce527bb23d989ee2d5e427b84c29f1ee3d465c7b952f9b1ee2d864c7b8bfc879bae8f717ff2a3dd0f8c3dfd647b8ba3911ee3e8e787b8463961ee1436687b8f0d921ee1a36707b86ad941ee4b5e607b8703901eee1020c6cbfddc7af4bf775bdb37ddc277c9f7709093bddc368caf77753b33ddd0eec8f7709913dddc36ccb777083335ddc5dcc977709f339ddc23aca7770d8931ddcc68c12c543bb84849f6ee9a765dbb85339b6ee81764dbb84199d6ee10e655bb8f39996ee181645bb8be59e6ee19e259bb8f789a6eefd7649bb8f089c6ee1b1251bb8479986ee3c6641bb8bd59ecaafd7708012f5dc2424dd776cbb275dc3624ed771f732b5dc33cccd770a33235dc34ccf57709b32d5dc2f2cd5770b11255dc3754e5770a01295dc5f04c5770a31215dc2dd4f97717352e5dc5d6459856cbb8400932ee182274bb8b2b952ee2e0264bba8e5912ee3da278bb8b57962ee3f9e68bb8b6f922ee130a70bb8bdc942eee1f260bb866188d1a817709093f9dc5dccbe77098b379dc312c9e770d893b9dc21e4ae771e11339dc595c8e7751cb3d9dc5abcb6771fcf359dc2614967717b9399ddc3e4a67774b9319dc346c86771e6f3e9dc231cba7717f9369dc5b0c3d454d3b85339de6aea770a672a9dc2004ca770909229ddde6cf277663b2c9dc2f04d2770c29249dc3624e2771773289dc7dccc27708f3209dc20ccfc770a332f1dc78ccdc770c0b271dc26ccec7717ab2b1ddecac1621663b8400918ee12127a3b8536968ee13226a3b86d9928ee1766723b8419948ee1466623b8bb9908ee15167c3b84e5970ee1b566c3b8459930ee3f96743b8f55950ee1b12643b86ea910ee2d62783b8558960ee721e683b8b80920eeefb6703b8bf6940ee2d5e603b8b2b900ee3cde7fdba8e597f6ee9726fdb8bdc93f6ee4061fcebbedc7ffcafb7097d33edc27a48fb717353dedc8cd41a815bdb84849af6e186a4bdbb26d9cf6e13be53db853398f6eef3643dba0ed9f76e8bb65ddb84c89b76e1b664ddb84199d76e2ee655dbad7c9976e15620d88a2edc2004f3b709092cedc29b4d3b70bc124edc30a4e3b7170128edc3624c3b71e951c3e5076eef367edbbe6d97b6efcb66edb854a93b6e3d2a76dbb56d95b6e132266dba1c891b6e10667adb843996b6e3ce670fcb56dc2ecc95b717b3396dc28cca5b71e33316dc31cc85b70d73387e5f36e3de25cdb8f399b36e1ae64cdb84199d36e3c6654dba5ad923f2c9b70a6d226dc59b4f1b70b5d2c6dc79b4d1b7775b246dcac7ce1b70daf286dc301cc1b70e07206dc2614feb70a1b2fadc346cdeb70b0727adc231c4b2d775ba3cd95d6e14ce675bbf2d91d6eb2b67b5ba5ad96d6e10666b5b8f399e56a96b7080139adc2424a6b7177331adc242c86b743913eadc3624bab7094136adc78449ab70a593aadc2364aab71f0b32adc28cc8ab709733cadc7bc4ef35595b84c89a56e2f66495b8f199c56e1ae6515b8f789856e99e6415b8b2b9180afcb709092f2dc368cdcb7785b272dc20ccecb717732b2dc27ccccb7090b232dc23acf4b70d892d2dc258cd4b731a3252dc2004e4b71fff292dd0e44c4b71e11212dc2504f8b71e412e2dc5a54d8b70a59262dc2364e8b71f0b2a2dc28ccc8b70973222dc32acff35785b84009616e3ffe685b8f399216e1196705b84559416ebf36605b8f209016e2d2a7f9b867882132bf37099537cdc5dd49f370cf13bcdd33ccaf371eb733cdc595c9595479b85339ee6e10025b9b84849ae6e1b464b9bbb4d9ce6e8336539b86c498e6e2ee6439b8fb99f66e15e65d9b84199b66e14664d9b8b999d66e1b66559b84d99966e2fd6459b8f759e66e1322599b84b19a66e1782499b85889c66e13fa519b85e19866e181a1652a0cdc2424fd370c292f4dc595cdd3751cb274dc7ac48c05769bb34d95a6e3d7a471ab34dc20048d3709093d4dc368cb5370d89354dc5dcc95371f73394dc23cca5370af3314dc20cc85370a333e4dc78ccb9371733364dc36cc99371e733a4dc5c2ca93709b3324dc59cc89370a4b3c4dc362cb1371eeb344dc264491370879384dc258ca1370bc1304dc2c44813717013f8dc2504be371e41378dc23649e3709f13b8dc20e4ae370a71338dc2f0c17f1471b84009ec6e12125b1b86149ac6e13224b1b8bd99cc6e3c66531b86b998c6e2cae431ba8e59f46e95965d1b8f5b9b46e13e24d1b8f2094dd2ea3708012a8dc2144ca370db3228dc2eccf23717b32c8dc20ccd2370a33248dc78cce2371fd3288dc2accc2371773208dc27ccfc37090b2f0dc272cdc370c2b270dc36acec3708eb2b0dc2faccc371f0b230dc332cf4371fcb2d0dc7aacd4370d73250dc582ce4377cc9290ddd9acc437501b210dc2634f8373dc72e0ddb744d83773ab260dc27c4e8371ef12a0dc36c4c8371ed1220dde9acf0371e670b805606e3ffe681b8bb39206e11ae701b845f9500aa0370801300dc24248037) (ReplayFast.packedGroup 6 0x2d0b1ffd5639e1b0a68e794cb8327a91cf49673873d159ca1cf6d672c135839ebf8e40e7a9b39fd9e13ca5f6794409bd9e7ba24f67848d9dd9e2e365767843699d9e18da4767868d9ed9e3e365b6796be9ad9e138e4b67af239cd9e110e3480a9b3d7f1cc6cf09e521b3c7d94facf1e852eb3c2a14eacd6d6784779359e2cbe5e66bab3cf744aacf086d32b3da59c18d945678bff9e59e123e596785bf9799ad2cf53c705d15259e174671678bff9459e3f2e616785ab9059e2dae7e67a3938375abccf17ff3733d7c9c9ccf16ff3b33c257caccf0d5f3333c7afc8ccf09bf3d33c5dfcb4cf48a73533d629c94cf09ff3933d219ca4cf28813133c306c84cf091b3e33c5c6cb8cf0a1b3633c346c98cf1f1b3a33c301ca8cf17473233c271c88cf08873c33c21b4b0cf0c6d3433ca70ca4054867a0339c19e10da506786369819ef94e4fa6a033c301cff4f41a72fd3c286cdf4f0b0714e153e9e1a1277a785d195e9ebb4e67a786b191e9e2d5a7ba7902196e9ee54e6ba7850d92e9e1ab673a7858394e9e119263a794e190e9e1b927da7a96983822bb4f0d0936d3c2e8c9b4f1fe33ad3c58b4ab4f49a732d3ca70c8b4f1f073cd3cc924b34f0d1b34d3c2ca4790549a786849c69ea40651a7a9699869ed14e647aa0d3c3004fd4f0e072f53cf084dd4f0d1b2753c2deced4f36212b53c32843da966a7847591a9e3dd67aa7841996a9e2e666aa786d992a9e15e66044b953c316ca54f0d7b3153c2824854f2f1107045f29e2d8e5ca784e39b29e178e4ca7850d9d29e1a3654a78f8d9929e18b644a7848d9e29e11b6258aac53d029c3d4968a7859482822914f1ea53853c5ffca14f0d853053c27fc814f0db93f93d6f1c532d5f2785d19bc9ee64e4f27a3139dc9e142a572786cf99c9e14be4727afe39ec9e13ca5b278fb29ac9e3d0a4b27854299b1ae64f0ba32993c7d7cc64f17bf2193c23fcfa4f5fc72e93c2794da4f1f652693c7a14ea4f0a852a93cf744ca4f086d2293c31b4f24f2d7d2c93ca3f4d24f0d1b2493c5d6ce24f1fdb2893c58ecc24f0d3b2093c201cfc4f1e872f13c2e1cdc4f09c72713d791cec4f3e1d2b13c7cf4cc4f0abd3c635189e18027a278f529689e2cda6a27ac139289e162a72278b8a9489e173e62278bcf9089e3cbe7c278b4f9709e1b726c27ade39309e884e74278fdc9509e677a6427b8138293a884f69693c13ca65c15bd5827b3e39a09e4dd24827bb4397f1ae04f0de12813c3444c04f78452013cabccff8f29973f8357f1e733a6fc7868d93f1eaf8e77c78fdc926caaf8f50052c3159f1e13ca47c7a5889ef1e7bba61b8ade3c7eacd78f7d8525e3c5ccce78f0b33157954f1e5afa63c7947e90f1e1a367dc78bad9771e3fb66dc78b1d9371e1a7675c784039571e3d0e65c785c39171e138e79c7af239671e3e7a69c7855e9271e690271c785839471e2e0e61c7850d9071e3c367ec786cd97b1e18b66ec784ed93b1e1af676c78fcd95b1e3cf66746b363cf7448d8f086d3d63c31b4b58f2d7d3563ca3f4958f0d1b3963c5d6ca58f1fdb3163c58ec858f0d3b3e63c201cb98f1e873663c2e1c998f09c73a63d791ca98f1f3d3263c2af4898f34813c63c2c1cb18f17073463c221c918f0a1b3863c786ca18f1f1b3063c366c818f0c5b3fa3c276cbe8f0d7b37a3c7e6c9e8f1e7b3ba3c5c6cae8f288133a3ded1c8e8f1e5910015ed1e18025b4786849ad1e17464b47a0c29cd1eea8e5347846498d1e135a434786e49f51e1aa65d4784049b51e2ee24d4784508d0c2ea8f0c012aa3c3424ca8f0ba322a3c2e24f28f16ad2ca3c2ca4d28f1fe324a3c2024e28f0c2d28a3c22c4c28f1f0120a3c5b04fc8f0b55056a5791e17466e47bd348c6029c8f7f070b8b5d91efe0e0aceab23c7f8ccc8f0803064e5191eb0c67a47868d9691e3e0e6a4784639f11a948f0dbf20435c91e1a7a524786ff9891e3f7e4247844f93a1af88f166d2e23c268cd88f1ea32623dde1ce88f48472a23c21b4c88f0c6d2223d480cf08f16c72c23c286cd08f1f873e585211e1746704786039411e120e6047850d9011e16367f878b6397e1e148e6f878ff193e1e2e260882bbc3c2e8caf0f095333c3c794c8f0f086d3dc3c88043e055b87863a9ae1efb0e2a1ea5c3c3424e70f0ba329c3c356cc70f16c71f8050e1e7a9a4e86bec3c7eacbb0f63853ec25b61e18024d87848d9d61e2cb6558786209961e1a620e08a2c3c3004f30f1f432cc3c268cd30f174724c3c2b1ce30f0a1b28c3c7c6cc30f0c1b20c3c256cbe0d7e878bff97a1efe0e1f4eb743c5aa465dd4e878630965a2ed0f2b1f2b43cf774cd0f0e072343c27945e797a87987796a1ecdfa0b64b543c2424950f0acb3943c5b2ca50f08333143c78cc850f17733e43c5eccb90f47113643cd60c74394c8786f09d21e19222f58aa43c5f2cc90f1fcb2243c20ccf10f0a332c43c5dccd10f0bb32443d1c448a1970878f529421e174a60878548824e2810f1e4f3f83c3784e7f55f07914183822de0f08012783c2424ee0f1ea52b83c368cce0f0b092383c2314f60f17cd2d83dbb0cd60f35af2583c20cce60f16f32983c5c2cc60f0b4b2183c27acfa0f79052e83c2d94da0f47fb2683d581cea0f0bc12a83c2844ca0f1fc12283d841cf20f09632c83c33acd20f0a332483c352ce20f1f2b2883c26accc0d610786d19041e3d867e0785299781e2e1a6e078f959381e1466760785d58a65aac0f620704005981e1b464607a5039e81e2e1a5a0786e19a81e3f260b24a503c368ce40f1fff2903c294c115962078b809081e18667c078b199701e14666c078f199301e1366740785759501ecdfa0b10b203df614532d440786269e01e1a9a09b6ac03c2004d00f0db12403c7f04aae9700784009401e1b6660078bd99001e10667ffb8f1997fee3fa66ffb86b993fee13e277fb8f7895fee3da24018b3fdc35341b6d47fb86be9efee2f060b12adfdc35342c4d6bfb86a69531297f70d4d050b5cfee121253fb8f5298fee1b4643fbaae29f7ee9756)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d77864e9b5de3f924d778b189d5deba8a557786aa995de126245778fca9e5de3cea59778b6a9a5de2dba1e8ca4bbc2424e2ef1ea528bbc368cc2ef17ff20bbc5e44fcef08112f3bc2444dcef0d89273bc3324ecef58772b3bc2694ccef08c5233bc5d14f4ef0ac52d3bc7d3cd4ef1faf253bc21e4e4ef0963293bc7a4cc4ef6c77213bc346cf8ef09c72e3bd635cb36d6c778bff931de6c427477b6c3951de1962647786b8911de2ede78778be185fe2b0ef1ea5343bc368c90ef17ff383bd7b5ca0ef1f4f303bd7cdc80ef0b653fdbc234cbf6f30ef37dbc27fc9f6f41b73bdbc258caf6f1e9333dbc264c8f6f59b73ddbc346cb76f165b35dbc7c1c976f08c739dbcd884a76f7bd731dbc3824876f29c33edbc32c4bb6f176f36dbc7d449b6f09a33adbc7fe4ab6f17f932dbc2e0c8b6f0a993cdbc5de410f159b785d19a6de177649b784e39c6dec90a51b78ff1986defb8a5378a0dbc3004fd6f0d092f5bc368cdd6f0ba3275bc204ced6f656d2b5bc7f34cd6f0a13235bc7d44f56f1f352d5bc3824d56f318b255bc7c54e56f0c5b295bc796cc56f095b215bc2324f96f0a1b2e5bc2c6cd96f1f1b265bc3294e96f40452a5bc59ecc96f0b07225bc5b1cf16f177b2c5bc2b1cd16f29c3245bc7f8ce16f1ea3285bc5b54c16f7857205bc308cfe6f0ca105aa57cde18026f37868493cde3d4a7737853695cde1b46673785d191cde2ffe7b3785ea96cde104a6b378bd292cdea06e733784b194cde164a6337840990cdecada7d378fe6974de3ea26d378704934de63167537862d954de14b665378b2d914de11927937850d964de3c366937868d924de183671378fbd944de2d8e6137857d904de1bf67e3785dd978de1c0e6e37b242938de12ea7637ac6b958de3fc66637860a918de2d5a7a37bc2b968de3d8a6a378bd6928de196272378b38948de3f5e62378f16908de18827c3797d7970de172a6c378b3a930de3fea743785c1950de162664378f3e910de2fda783784ca960de2caa68378fe1920ded2f27037855a87c32a06f1ea5301bc2e8c806f17ff3febc7a4cbfaf162537ebc5dbc9faf7bd73bebc346cafaf0bbb33ebc271c8faf58d725bc5ef5e18025bd78bff9af5e12364bd78b2d9cf5e6c4253d7870498f5e1ae243d78fa89f75e18825dd784e49b75e16624dd78be682cfaebaf09092aebc7a94cbaf17ff22ebdbb5cf3af17912cebc2444d3af0d1124ebc3624e3af092f28ebc2964c3af0bb920ebc7d3cfdaf08c52f6bc5e643eb16ed78f5293b5e2ffe76d786f095b5ef8a266d78fa791b5e17727ad7849796b5e3c4a6ad784cc9321a95af0bd5396bc5d6ca5af1fdb316bc58ec85af1e873e6bd335cb9af1e59366bc33f417b14cd786849d35e2ffe54d784f09935e1bc244d79f009e35ed6f21f4eac6bc2e8cd1af1ed3246bc274c3fc570d786889d15aa1af0d11306bd5e5c81af53973fabc2cb4beaf0d2d214b5bd5e12b27f06a7abc2a2ceeaf168b2babc20ccceaf0a3323abc36ccf6af1f73262b56d5e12126b578f5292d5e174a73578f1294d5e547a1f90b1abc200486af72573eabdb95cbaaf083336abc7f4c9aaf17733aabd1c44aaaf5dbd32abc2ecc8aaf0a333cabc7f2cb2af615734abc36d492af0a5538abc5c04a2af1ee1352b5855e100241578b089f95ec88a5e57b52b85c02dcaf1ea5272bc36ccecaf17cb2b2bd1de4ccaf16a9232bd295cf4af64452d2bd7c44d4af0c95069a5295e18aa0db4b92bc30aca4af0a2b312bc20cc84af0a333e2bc36ccb8af1f73362bd1c448ef14c57a38896da2e8af1ea52a2bc26e4c8af0de10bc85115e3c620e08bc2bc3424b0af0a09342bc316c90af0a1b382bc356ca0af16db302bc232480af08293fcbc5ab4bf2f08a937cbdf1449f2f08110bc85de5e1a227844abcbc26d4cf2f0c2b23cbc28acf72f08332dcbc28ccd72f0db325cbc7dcce72f47110fc854e5e4dba0b90b1cbc356c872f0b5b3ecbc5d6cbb2f08db36cbc286c9b2f1e1b3acbc346cab2f1f1b32cbc5d1c8b2f1ffb3ccbc7c1cb32f0bc734cbc7a8c932f6005394b5c65e18b6519784ad9865e143641978f8d9fa5e160e4fb4af4bc36742fd96e978f5293a5e1b467697855495a5e12226697bee891a5ecd4e7a9786d996a5e12c66a97841992a5e3e5a6c90b94bc2e8ca52f095304d658a5e18463cdea14bc2424f92f0da32e4bd9a9cd92f7c45264bc258ce92f0db32a4bc7f346239649784009125e121278978fe99625e2ee668978b809225e8e22709786c49425e8ef2609786e89025e723a0bb2bf8bc5ffcbe2f0a7504475bc5e18024f178baa9dc5ed62e5717842099c5e2e1e47178b479ec5e2fee5b17843a8f3cad62f17ff258bdb45ce62f0af7298bc27dcc62f0c0f218bc343cfa2f1f0f2e8bc323cc1cd6d178f529345e2cda751785d19545edfce65178f8e9145e1906791784c19645e1b0669178f719245e13c671178feb9445e2e3e61178baf9045e177e7e178fbf9785e16c66e17861f9385e10ea761786dc9585eb78e6617bff39185ea42e7a1794409685e18366a17850d9285e2e8e72178b5197f9aa42f0d09310bd005c842f086d3e0bc31b4b82f2997360bc2ffc982f16a33a0bc5d1ca82f0cc7320bc2b1c882f0a1b3c0bc2c6cb02f1f1b340bc306c902f177b380bc256ca02f0a09300bcc5a41c1140178fee9069affcf0d852ff3ca65c17fd6fe78bff93f9ed7ce77e7843a95f9e2fbe67e78b4f91f9e13be7be78f7796f9ec1ce1fdeb5f3c342497cf1ea539f3c2e8ca7cf17ff31f3d239c87cf1f493ef3c2e14bbcf0a4536f3c59149bcf09973af3c33bcabcf0aef32f3c5fbc8bcf161f3cf3c787cb3cf0d1f34f3c7c7c93cf084938f3c5924a3cf0ae330f3c36e483cf5bc73f73d0b9cbdcf72e73773c27949dcf1e853b73c2a14adcf3dd13373c21b48dcf0c6d3d73cf2f4b5cf0d1b3573c201c95cf080d04d65cb9e733a52e7868d98b9e177674e6a173ca204f9cf0c1b2e73c286cd9cf0dbb2673d639ce9cf0c152a73c7ee4c9cf17b92273ccef4f1cf) (ReplayFast.packedGroup 6 0xbb33f37c5eccbcdf1fb33737c20cc9cdf0a333b37c78ccacdf0d333337c7f4c8cdf17733d37c27ccb4df098b3537c312c94df094b3937c23aca4df0beb3137c7bcc84df0ccb3e37c7f2cb8df0d733637c7d2c98df612f3a37c31dca8df46cf3237c5c1488df09093c37c7a94b0df17ff3437dbabc90df08253837c2694a0df45af3037c346c80df1f073fd7c231cbf5f6baf37d7cf8049f5f09113bd7c3494af5f1e2933d7cf4f48f5f09ff3dd7d8a54b75f1e552fdc5aebe2ffe4bafb7f09cebe167e53afaed798ebe3f5e43afa9419f6be53864ec4aed7c5ffcdb5f3d3d26d7c3344eb5f09ff2ad7d8a54cb5f0db11833516be2ffe79af8bad966be177669af84e3926be182a71afa66b946be3d8a61afbf12906be3f5e7eaf942097abe2c2254aeb757c5ffc9d5f592f3b57c27fcad5f62953357c58448d5f7b2f3d57c5dbcb55f17253557d343c955f1faf3957c7f74a55f54af3157c346c855f08c73e57c7a8cb95f09233657d8914995f0b3f3a57c3634a58954af8484992be1a1244af85d19e2be2eb658af8f6d9a2be177648af84e39c2be182a50af86a2982be99ae40af85e29fcbe2f8a5f2f84649bcbe3fc64f2f84149dcbe3d26572f8b5699cbe1b12472fa14b929a2f65f16192d97c26c4d65f0df92597c2164e65f0cf12997c79e410f1632f8b3690cbe12f67d2f85bd974be3e0e6d2f8463934be3d46752f84d1954be1246652f8691914be16aa792fb77b83272b25f09093497d300c925f45753897c3624a25f0ac91415584be889e412fa6e79f8be839e5e2f84129b8be8d9e4e2fa4179d8be1a36562f848d998be2cb6462f84bd9e8be16f65a2f8f839a8be118e4a2f9b109c8be1c12522f9e9e988be1802422f8b369f0be2ffe5c2f84ff9b0bec52a4c2f94e19d0be3d46542f86e0990be1882442f8b609e0be2daa582f8b469a0be17ba0b54a417c3424e05f0ba32817c5ffcc05f175b2017c2eecff9f09c72fe7c3054df9f4cd727e7c2f14ef9f17c52be7c7b14cf9f7e2523e7c2324f79f1fe32de7c7ebcd79f284125e7c20a4e79f1e9329e7c5844c79f0b2521e7c5864fb9f08592ee7c5ba4db9f0c7133ba5373e3d4a75cf8bff9573ea39e65cf8f829173e160a79cf84829673e13fe69cf8fd79273e2ede71cf8b929343aa39f1ea530e7c7c14ab8941cfaf679fb3e8d9e7aceaf67c5b84dd9f09e12767d9114ed9f3e012b67c20a4cd9f4ef731fb51b3e7a7a55c4bd67c2004b59f09093567c3424959f1ea53967c368ca59f0ba33167c5ffc859f794f3e67c2d94b99f30ef3667c27fc999f62953a67c3704a99f0a013267c5844899f4b4f3c67c346cb19f175b3467c271c919f664f3867c2f14a19f17c53067c7b14819f08c93fa7c7f8cbe9f1faf37a7c20a49e9f1e933ba7c3624ae9f096333a7d0a5c8e9f2faf3da7c284cb69f1f3535a7d44d413294b4f86009cd3e1212534f8bff98d3e1236434f8b2d9f53ea5ee5d4fb6c39b53e18824d4f87049d53e1b12554f8fd79953e1662454f97d782cfaf29f0d452ca7d993cd29f0d1b24a7cf4f4e29f090928a7c7a94c29f17ff20a7c27fcfc9f62952f27d4bdcdc9f0dc12727c3624ec9f6d872b27c5d143f5d664f86849193e2ffe7a4f8bad9693e17766a4fa6229293e182a724f84099493e194a624f8b929093e11927c4f8bb79713e19926c4f9f009313e7a7a744fb74b9513e2f62644fb14a827fa889f28813c27c306cb09f091b3427c5c6c909f0a1b3827c346ca09f1f1b3027c36ec809f17473fc7c271cbf1f088737c7d635c9f1f6be73bc7c2354af1f299733c7c59b48f1f0ba33dc7c5ffcb71f09ff35c7d8a54971f600539c7c268ca71f1ea331c7c5844871f7dc53ec7d41e4bb1f1e5536c7c30549b1f1faf3ac7ccf7cab1f17c532c7cbebc8b1f1fe33cc7d8a5c167d598f8f529a63e2ffe498f85509c63e3f42518f85d09863e3d42418fade39fa3e55e65e8f863b9ba3e3fa64e8f86199da3e2c66568f849999a3e3f52468fa4539ea3e1a9a5a8f84199aa3e14664a8f8f199ca3e1a66528f86d998a3e2de6428f8b859f23e2f165c8f85a59b23e11964c8f8be59d23e13d6548f86f99923e2d16448f85259e23e1a96588f85159a23e3e56488f8bf59c23e11e6508f86859823e15d6408f85c59fc3e12565f0fa3889bc3eebae4f0fb2879dc3e3fb2570fa50799c3e14b2470f8fd29ec3e3e0a5b0f85829ac3e120a4b0f86cc9cc3eab8a530f84ff98c3e3f5e430f8bb79f43e2e4a5d0fa6879b43ef3d21f4ea687cb37cea1f1ec52a87cd6745385650f8f529143e14da790f86d19643e2ffe690f84979243e1a22710fbc229443ee8ae610f8b709043ef8a27e0f8fa79783e18b26e0f8f129383efb86760f849c9583e2fda660f85fe9183e153a7a0f84b19683e10266a0fb97b92b5a941f0c013907c7a94a41f0da33107c5ffc841f1fd93e07c2964b81f49773607c5b84981f0de13a07d9114a81f7c513207c7d3c881f08293c07d3bdcb01f63f73407c3494901f0a253807c258ca01f176f3007c31e4801f08133ffbd0bdcbfef0d1b37fbc246c9fef165b3bfbcd884afef0e0933fbc35c48fef1f513dfbdb61cb7ef0c4135fbc7ebc97ef0b3139fbc2de4a7ef1643059f58fde1a1243f78f529f7de17465df78bff9b7de16ca4df784699d7de61de55f784ff997dea5ee45f7868d9e7de2eb659f787039a7de138e49f79d209c7de119251f786b1987de850a41f7aea29fbde18b65ef7afd39c65addef095d0b6a53bde3d4a76f786d195bde1a8a66f7863291bde134a7af7ae7b96bde12c66af7840992bde85ee72f7868d94bde6c4262f7865898f4285ef09c73e7bd635c74815cf786849b3de14da4cf78b369d3de17aa54f78f49993de3e5a44f784949e3de196258f7a07e9a3de141248f799249c3de6c4250f78f7e983de18b640f7852d9fdde3cb65f77868d9bdde2fda4f77850d9ddde3c365777858d99dde2eb64777856d9edde138e5b77854e9adde3ef64b778b7d9cdde970e5377863d98dde2ef6437784649f5deb1ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x547f8b7494032c8ff0801223fc7a94f0ff17ff2c3fc7ea4d0ff0d85243fc7f7ce0ff7d5f283fc21d4c0ff4387203fc2994ff7f1e652fdfc3694df7f1fa527dfdf614ef7f61352bdfd1de4cf7f4f5723dfc2804f77f16112ddfc36ccd77f0bb325dfcf67ce77f083329dfc28ccc77f09f321dfc242cfb7f08eb2edfc7bccdb7f0ccb26dfc7f2ceb7f0deb2adfc3164cb7f59bf22dfc2ee4f37f3faf0497566fe100269bf8484926fe14da71bf86d1946fe2ffe61bfa6e7906fe125e7ebfa7fe97afe12726ebf851c93afe2fda76bf85fe95afe104266bf84b191afec7a27abf8f3e96afec2e60d88b55fc7a94957f17ff395fc32a4a57f0aa9315fc5aa4857f1ea93e5fc2e94b97f1665365fc2594997f47113a5fc5dcca97f1f73325fc23cc897f0cf33c5fc20ccb17f0a33345fc78cc917f0d33385fc36cca17f0c0b305fc5acc817f168b3f9fc5eacbe7f0b0b379fd9cfc9e7f7d5f3b9fc27fcae7f0d85063b59cfea67e473f8f5b9ecfe2fee5b3f8baa9acfe698e4b3f85339ccfe2cae6d16a99fc29b4c67f0da3219fc21d4fa7f593f2e9fc36f4da7f0bbd269fc5ef4ea7f0ae72a9fc7b5cca7f0b0f229fc7edcf27f635727af564fe2eaa693fb1ef924fe14ee713f8f3b944fe2cee613f865b904fe10ee7e3f8b5b978fe3c4e6e3f85db938fe126e763f8b0b958fedeae663f8f5e918fe14ea7a3f862c968fe1a6e6a3f8fdc928fe8c8e723f8fb2948fe2d0a623f84c2908fe3e6e7c3f8b9b970fe81be6c3f859b930fe8ff2743f868d950fe3e0e643faa7a910fe3f0e783f850d960fe3c76683fb5ef940fa907f0cad381fc2ab4970d503f8536980fe2cda403fa7ba9ff7e46025fdfbe229bf7e15d24fdf84089df7e10b257df8ff499f7e3c3247df855c9ef7e2fda5bdf86019a3f2d7bf161125efc31c4e7bf161929efc79542c4163dfbbaf90f7ef9f27ddfa6ef9777e3fce6ddf861b93d7a9bbf59df3aefd7b7cabbf1fb932efd3d7c8bbf17e73cefdbd5c114d59df86849a77e129249df86a49c77e13ae51df8b1b9877ec11641df853a9fb7e3d7a52d2af6fd3b7cddbf16e727af53b7e180276df868495b7e89f266dfa7af91b7e2f027adf847096b7e19c26adf857092b7e169272df8bf394b7e2d0262df8fc490b7e14927cdf860b9737edeae6cdf853a9337e3d7a74df862c9537e114e64dfbe149137e2eca78dfb46f9637e81be0ca6b46fdbed491bf6a31386fc346ca1bf0c03306fc231cd89140df86889fd7ef88a5f5f851c9bd7e18324f74a7afc29d4d62d775f84f295d7e1b0a675f84c791d7e2c6e7b5f860b96d7e193e6b5f85ff92d7e10fe735f857f94d7e15be635f853a986e286bf79ab056f5f57e2ffe5d5f8fff9b57e2dfe4d5f8f7f9d57e13ce555f85eb9957e111e455f848f9e57e1a3e595f84af9a57e1abe495f8f5f9c57e137e515f85bf9857e2efe415f8b3f9f97e94be5e5f84c69b97e3d4a4e5f8bff9d97e8922565fbd2f9997e3d52465f86a6831daf4bf17ff2d2fc3534d4bf4f9f063b5297e3d4a725f8bff9497ee73e625fb42f9097e3fca7c5f840a9717ef0be6c5f8f5c9317e1372745f84b29517e125e645f8fa79117e9ade1fdebc2fc5ffcb0bf505f0fef5a17e5cde485f9ea69c17efade605ea82fc21d4c80d605f8bff9017e18ee7f9f8fd497e7ede2e6f9f8fda9901a9f3f76c514cb5de7ebb7a579f86d999e7e2f66479f84199ee7e3c665b9f8fe99ae7e2ee64b9f86b9975bae73f17ff29cfd5714c73f09ff21cfd1bbcfb3f09592ecfd57bcdb3f0c7726cfc7ea4eb3f1fdf2acfc21d4cb3f613522cfd0e1cf33f0dc12ccfc5844d33f1fdd24cfc2004e33f1ea528cfc29b4c33f0da320cfc5ffcfd3f1fff2f4fdefbcdd3f0aa9274fc3594ed3f0ba52b4fc2194cd3f0965234fd1c44f53f28832d4fd3d5cd53f7d85254fc5dcce53f1f73294fc23ccc53f0cf3214fc2bccf93f08332e4fc28ccd93f1e33264fc34cce93f17332a4fc36ccc93f08ab224fc27acf13f16b32c4fc7cacd13f0b6b244fc78ace13f0b0b284fc7bacc13f7c45204fc3164fe3f7d1f2f8fc24bcde3f7087278fc28e4ee3f4ffd2b8fc3464ce3f0bfd238fc2084f63f0a212d8fc5fb4d63f0823258fc258ce63f1e7d298fde5e4c63f1675218fc213416197d1f85dc9747ee23e6d1f868d9347e1236751f8b2d9547e12f6651f85bd9147e3e0e791f84639647e6c42691f94409247ec45e0e08b88fc5d6ca23f0bbb308fc2fec823f0e073f0fc271cbc3f080d370fc34249c3f0a6d3b0fc59b4ac3f0ba3330fc7ffc8c3f0bd53d0fdf714b43f1e55350fc3054943f0bc5390fc5f14a43f08c9310fc7f8c843f1e933e0fc5ab4b83f17ad360fc78b4983f0d753a0fc59d4a83f084d320fd3fbc883f08593c0fc5884b03f0d9d340fc32c4903f17ed380fcc924a03f6745300fc2d74803f0a1b3ff7c3274bfdf0c1b37f7ca2048b0d4fef84009dfbe104257ef848c99fbe2c3247ef841182c32f7df17ff2df7dcfbcd7df092f25f7c2ee49add73ef8f5294fbe3d7263efb0a290fbefb0a7def8536977beb21a6def860c937be2eba75efaf4b82162abdf1ea532f7c29b48bdf17ff3cf7c7aa4b3df56ef34f7c24bc93df1eb938f7c7f7ca3df087530f7d851483df61353f77df614bddf590d3777c30649ddf175d3b77d7a5c598556ef8fec99bbe17724aeea377c7a94f5df17ff2d77dfa1cd5df09b90fa752bbe100272ef8f5294bbe1b7262efbf4390bbe96de7cefb14a973be14026cef8bff933be3fbe74efbab7953bebb7a64ef9ecf913bee10278ef86d9963be2f6668ef86ad923be2eb670ef846d943be106660ef8f19903be14367f6f868d97dbe3e366f6f8fe993dbe1ae6776f8ba395dbe3e0e676f85e391dbe53867b6f84d196dbe3d466b6fb5d2932ba96df17ff39b7c21d43fbd536f8f5298dbe110a436f8fd09f5becc7a2996aeb7c5e34a5896d6f8fc6828c29adf08753ab7c7a94aadf175532b7c36e48adf1ea53cb7c5ffcb2df598f34b7d851492df725738b7df614a2df5dbd30b7c36cc82df) (ReplayFast.packedGroup 6 0x64e96ba0f76052e830dcd73a0ea5054e8347f963a0d33d50e830d1b7da0c7e1d768308476da0c291d36830b7b75a0c251d568308c765a0c286d16831e1b79a0c2c6d668317fb69a0c5b1d2683090771a0c21b54683092d61a0d93fd0683bd417ea0dd2bc3e7dbd41a323b7506130a9d41d6a0bb506e95e1eaed6a0c24259a83166d46a0c2e8dea837f7f5aa0dc3fdaa830d894aa0c20a5ca8325af52a0dca5d8a831e9342a0c358df2830ca35ca0d7ee5b2830ac34ca0c2575d2830855066a6a5061002c941bb23a25068c8ef14184c2ac5062d0ad14185c7a45062f1ee141a57fa8506d7be6912e0a0c291d02831f037f20e39041105be418536b79061ada9e418fb6bb906b4eaae418bffb3906bade0b3cc720c2e8dec8308fd5b20c7df5ac831fe34b20c200dcc83166d5320c32758c8326914320c7c1df483086d5d20c346db4830aad18c066906e1024138f520ca65d54830bff6520d802d14830ca37920c5d1d64831f476920c231d24830cc77120c286d44831e1b6120c346d04830b1b7e20c356d788309876e20c31ed38830dfb7620c2eed58830e076620c311d1883177b7a20dc20568830c6d6a20c21b528831f037220c37354883092d6220c5bf508830c3f7c20c242570830d096c20d76f5308372577420c380d50830db36420c2ecd108308337820c28cd608317736820c7bcd2083af817020c28b5408308c96020c20a500830ca57fc0c36257f0370ff6fc0c21bd3f031ec577c0c26141829af818600b3e0612128f8185eabde063c5ab7818664b5e061b1297818488b9e062f6aa781842ab1e0619aa8781954e87b53f703166d5dc0c2275b70308674dc0c2bbdd7031e5f55c0c237c86bdcb81853a92c431703090779c0d93fc10d9b381849ab4e061a6a938186e6b8e062cfa31d8d1c0c301d8703090741c0c286dfb030b1b5ec0c2c1c8efddd81a398a7606e102ed819d00ab60618dacd818501a360618067818fac0c30056b03166d6ac0c79a52b03096972c0c35a54b030b6962c0c5c9d0b030b177cc0c7bdd7303160f6cc0c5c3d3303168f74c0c2a055303098164c0c28751303091d78c0c29d45ce5b1818400b46063d4a91818536b8606142aa1818b0ab06063c2a8181848abfa061a2abe818fd3b7a0610ae9e8186fbbba0619deae8186cfb3a0618be8e81852fbda0616beb6818bafb5a061c0296818480b9a0616daa6818476b1a07c40286818442bea061b72ba81854fb6a06c28a9a81fc40baa061212aa818f52b2a061b468a8186f0bca0610a2b28186d9b4a06176692818fd9b8a061066a2818519b0a061a6682818bb9bf2061856bc818475b72063de69c818fe5bb2063e96ac81b482b3206126a8c81869abd206d2f2b481b302b520612c69481b54cb92062d92a4818462b12069d56848186299300bf10391015c40e6c05b1031f8d4c40d24c5d103c8815440c7ac57201c8818f52a2206b6d2f0818fc8ac20610a2d081b5b4a42063ee6e0818579a82061222c08184f0a02061066ff018519afc062e66df01b99ca7c0617e6ef018f25abc061696cf018bb5a3c061016f7018f75adc06675ed7019877a5c061bd2e701842ca9c062e32c70184fca1c063df2fb018451aec0616cadb018bc185b1336031ea57580c368d5603178d6580d24c516030bb17980c7ac56603b9016980d6da5260308517180dada546031f736180c2bcd060309e17e80c20cd7a030a336e80c5ccd3a0373397680c21cd5a030b4b6680c5f2d1a0316ab7a80c29ad6a030d4b6a80c7bad2a0309f17280db7fd4a030a316280c5e8d0a031f457c80c2c949805b9018484b64061b66990185d9ba4062f66a9018419b2406146689018f19bc4065802b1018fe5b44061ae64174c880c2425c2031ea55080c368d82030d114080d5e5dfc031f915f00c36cdbc030bb34f00c5ecddc031fb35700c20cd9c030a334700c78cdec030d335b00c30adac0308eb4b00c31cdcc031fcb5300c35cd8c031f4b4300c36d5f40330ef5d00c2ff5b40309634d00da5e5d40309e15500cb00594035b574500c28a5e4030b655900c7bc5a40330674900c7d14dadde2018f52a880619bec20186dca08062e0afc01afbaaf006bbfedc01853aa70063d7aec01854fab0068c8ecc01a7aba30062d0af40184c2ad0062cded4018557a500697fee4018627a9006da62c401d400a10063e06f8018b7eae00699ead80185e7a60061a22e80186128e54b500317ff6400c7e1d10030a477800c286d60030b1b6800c5b1d200309077000c31b54003086d6000c3735000364ff3fffc7a7cbfff09d137ffd2bfc9fff6b693bffc20ccafff17cb33ffc34ac8fff0a6b3dffc78d4b7ff0af535ffc590c16f94bff8bff9cffe1bc253ff842898ffe2f6643ff859e9f7fe3c660c6aaeffc2e34abfd6dff8bff937fe3ffe75ff85be98de2abff090932ffc7d548bff0acb3cffc5b2cb3ff1ecb34ffdaa1c93ff083338ffc78cca3ff0d3330ffc7acc83ff17733f7fc5eccbdff0b73377fd6da49dff1f913b7fc7bc4adff0c29058859bfe19fe46ff85a687edaf5ff1ea52d7fdd91cd5ff09b9056752bfe121272ff86d994bfe176662ff8bd990bfe10667cff8519973fe3c666cff8bb9933fe3de674ff86b9953fee1fe6468b27fc342489ff0ba33c7fc30b4b1ff0a2d347fc7f8c91ff16ad04645c3fe3d4a50ff84f0983fe19a240ff8ba282722feff09092fbfc7a94deff161127bfc2444eeff64452bbfd925cceff174506c451dfe148e54f4bdbfc29d499f15b7fa8e59191ad6ff1fff25bfc79fca805737f8f5294dfe1b46637fadab90dfe124a7d7f84f0975feaef20962b6bfc5ffc9aff16ff3abfc7bfcaaff09e732bfc2f5c8aff088f3cbfc347cb2ff0d5f34bfc26fc92ff0b7f38bfc5dfca2ff09ff30bfd1bbc82ff09593f3fd91fcbcff0c77373fc7f7c9cff08753b3fd84d4acff1611333fde9fc8cff4cd13eaf5e9fe3d4a5a7f8bff9a9fe2d0a4a7f84c29c9fe2ede527f8fd7989fe1362427f86dc9f1fe2c325c7fb0a29b1febb7a4c7f96619d1fe1b66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e766b0c789d1ac30ca77ab0c229d6ac30de16ab0c35352ac3e16172b0c7c154ac325ef62b0cf4f50ac329977cb0c7a9572c30dab6cb0c5ead32c32def74b0c20cd52c31e3364b0c5aa512c308c578b0c5c2d62c30b4b68b0c2bad22c37a8704c8785868bbea1619579b0587fcc28161843a8299bfcc377971fe36f9863ffede61fb30a7987ccc2ee6185f3ab986186ece6184bfa39879f421676fb30c7ffd6cc3090f6b30c24dd2cc30d4d3f80799863ffea661ffd0b1987a0c28661f930be986184eba618f53b69862f4e9a618bb3ba98619ceaa618b13b2986102e8a6185a689b23e4c31fff5930f9185a4c31e7f4930c235dc4c31fef5130c22fd84c30a2f4130c353df8c30de15e30dbd5db8c32af34e30c7f4dd8c316335630c20cd98c31e334630c377de8c30db35a30c23cda8c308754a30c3444c089e4618baaa91867b8ec461fc30a1186b3be1616fc30dbc5d70c3d8a16c30c21dd30c30db77430c22dd50c316b76430c32dd10c3c9a1059b7c186106eb061b78b829dba0c31fff4830c239dc0c31ed75030c31fd80c31fb74030d9bfcde2dffa18fffafe871f42dfa18473a7e863daeefa1863fabe863f6ecfa186a69bc5b1f430c017bd0c7ffd6f4317556bd0ec6852f43d3a173d0c7e054f430c5163d0c365d0f4317577dd0c335d774309d76dd0c20dd374357f975d0c325d57431f1765d0c37851743165779d0c21d567432d0b1f4b74e863ffe93a1e1d0b8e8614fea3a1ef50821db87431fff41d0f9685fb431e7f5ed0c235dbb431fef4ed0c22fddb430a2f56d0c97bd9b431ea546d0dba1cd6fdf5a18fffad686131ad5a18f26a56875142093ef2d0f62854b43dea162d0c29dd0b430db77cd0c22dd734316b76cd0c32dd33430b3774d0f26855343098d5f50726863d6e89a1843abc6865a162f7ad8d0c7ffda3430c2748d0c7a9dc34317a750d0c5d9d83430ce740d0c589dfd435bfb2fe36fa8791424406ef50c7ea53d430d4d368b7ba862cdaaea185d1b3a8755428ea1850dbda863f0eb6a1a1acb5a86110696a18f81b9a86ba52a6a1847eb1a863efa86a18badbea8611b6baa1868db6a863e369aa18f83baa86178e5646d550c356d954316c74550dc205e54341395950c241da5430b1b60a064a862cdae2a185eaa8a86189ac2a18436a0a8618dafca1b27faf286185adca18b63a7286138eeca1850dab2861a36cca1867da3286150ef4a18fc3ad28611f6d4a18f83a528612eae4a19a40a9286a9eac4a18441a128615faf8a186caae28614ba1ff4ec50c285d31434bfb7450c7ea4da2da8a1adc3b22864bdeb0a0c450c5ffde143c5210bbf6c2861002d0a18f52a42874642e0a18bd2a828618cac0a186b2a028661deff21e410afc8611d6df218675a7c8615d6ef218b75abc863dd6cf218419a3c861466f7218f19adc861a66d7218b99a5c861b66e7218b79a9c862d16c7218f95a1c8612d6fb218b19aec861616db218579a6c876642eb218b80aac870442cb218508a2c8618b2f32186f082643664309096990c7b85264309917190c7844d7a1a321f290b0c8612b2832186f0bf486a0bebd218f52b74863e0a9d219e9ebb486532ead2196f7b3486625e8d218b54bd4863f6ab521b7839adfbaa431fff4a90f2e0414fde521b203a948610ea8520e290c5f4c962185219e9ebe486532eb92186d5b6486106699218b79ba4862f96a9218535b2486100289218f52bc4862ffeb12194cbb44863c7a91218bd5b84863f56a12196f7b04863c6681218b99bf8862d52be2184f0b78862f9a9e2186e5bb8861666ae2184c8b38861baa8e218508bd8862e02b6218b4ab588617a296218b9ab9886cada0b7cd310c3534156dc6218484a18861b56fa218bd5ae8866a3eda218419a68863c66ea2184f08cb0b54433dc76510f08851443a2217910d2fed64435bfb6910f888524430d4d0fdb78886d7f69820d110c35343c6dc22186a6829db044308017e10c29b578430da36e10c5ffd38430a117610f9085584309396610c3375184308217a10c2885684317fd6a10c214d284317930b86790863d4aa4218536b10862ffe84218f1cbe0861472b8218baeb6086124a17fccc10c7a95d0430db95410c3535a041c8218f52a20861acaf0219877ac08720425dbce810c36dcfe4d90219b17823abc0431fdd5010c7a958043083f4010eff05ff830db935bf6ff0613bedfc19ea6a7f06fb0aefc18b4fabf0614cecfc18b2ba3f062feef7c1e3e0adf072f82d7c18fb8b6f032f831eb773e0c7ea54f831755368b71f063d4a87c18702bef06b6febbc18f82828fbb7831fdd4de0c7bbdd78317f755e0c7a959783299745e0dbd5de7830a3f59e0c593da783406949e0db4c5c783464751e0c26158783168541e0c5abdfb831e6f5ee0e3705bb831fcf4ee0ca50ddb83081956e0c30959b8350bd166163707bb02f5c1a67aad7061b9ad5c18fc3a5706148ee5c1850da97061636c5c185d8a17062d8ef9c18483ae70610dad9c1b27fa67062dbee9c186c6aa706e00ec9c18f78a27065f46f1c1bac8ac7063f22d1c18f39a470613c2e1c1841990e4343830d0960e0c2e8d03834f577f60d76f57d8372576f60c36cd3d830bb37760c5ecd5d831fb36760c20cd1d830a337b60c78cd6d830d336b60c7f4d2d830ab37360c5dcd4d83090b6360c23ad0d831ef37d60c7f2d75830d736d60c31ad35831f4b7560f930555830a456560c591515831e457960c251565831ef76960c7c7d258308497160c7d8d45830ae36160d75bd05830c9f7e60c7af579836f576e60c327d398340697660d4b1559830d8d6660c37bd198348637a60c2615698316856a60c32bd298380c10537793063fbaa4c1df20b1307eb0284c1aeb7be306deaeb8c1862cb6307fe8298c1c460ba30680d2a8c1b840b23068e62172ec460c2035e183f7415860c5cbda18346474860c2615c18316855060c5b3d81831ecf4060daf7ca079ff418536afd061a22df41ac86a7d066e16ef418baeabd067516cf418bf6a3d06133a737efba0c7f656e83) (ReplayFast.packedGroup 6 0xde5194cba79463ceeee518f5eab946b6fece518b42a394699eaf65184c2ad9463e6ed6518fc3a59462e6ee651b5efa99461436c6519dc0a19469eeafa518b63ae94615d2da51b27fa6946136eea518fe8bf78354a31fff6528c2c5d14a3090f7928c24dd64a37f175870749463d4a92518fffb89461952a2518b32b09468e2282518bb9bf14611e6bc518419b71463c669c5186d9bb1461816ac518b19b31462f568c51ec28bd14748a2b451858bb5146121e9451849bb9146fe2e6f16d228c7ffd88a388514228c275df0a30a7f5c28eae4410edd8518bffa61462dfee851863baa146914ec85195799f57b10a31fff7828e414560a31e7f6828c29d5e0c190518fffb81476f22a051f7c8b014610be8051e3c8bfe462f72bf918fdcb7e46145e9f919f798353bdf23cf9157c8e3e458f21cf91853aabd831f230c577bc8eae442d6db7918fffb5e46172e9791840fb9e46196ea791a1c393d7b8f231fff43c8f6645f7230cd75dc8c32fdb7232af34dc8f4385d7231fdd39de6ae4614ea6f16e5c8c300517230d0979c8c5ffd67231fff69c8c2e052723178171c8c238547230ce161c8c2b8507230b497ec8c5d257b231f676ec8c5b9d3b2309e776c8c5f9d5b231fe766c8c5a051b231f897ac8c29256b231e276ac8c5f4d2b231fa972c8d6f1d4b23e99162c8d1c450b2308f37cc8c78cd732316336cc8cabcd33232997355f7a64614cea99194cbb2646182e899186c2bc64614eab191d7b0b46463d4a9191853ab86463d7aa191a969b064795228191aedebfa469eaebe91b7abb7a468bbe9e9186d9bba461766ae918fd9b3a46f8528e918419bda461466b6918699b5a462eca96918f62b9a462ee6a6918485b1a4611d686918fe5bea463e96ba91b46fb6a46154e9a91862cbaa46194eaa918582bfd03952309094548c7a95e5230aa15948c7a85a5232af34948c3825c5230a095148c7f4d85230c334148c58cdf9231f515e48c32c5b92308334e48c28cdd9231e335648c36cd992316f34648c37cde92308f35a48fa245a9230ca74a48d44e5c9230c6d5248c21b589230dcd4248f0245f12308a75c48c3785b12374574c48c24445031e8918f52aa2461a22c891bc22a2246e8aef091be28ac246114ed0918f12a424683b2e0918494a8246125a086ce048c2e8d01234cf57f88d1fe57e231f876f88c346d3e230a1b7788c2ded5e231e3b6788c5fed1e2316c77b88c7b556e2374456b88c26b52e231fe37388c35554e2317c52fe471c463d4a87118fb8bec463d52bb11df08b6c462e469b118442bac479622ab118bf39fc9b9623e8114588e4c45e6230be55988c5f4da6231fa13eaf64c474622e311e088830fb462383116188f04442fbd83118bffbf447da22bd118b7fb744617ae9d118fd09a17bda23cd115688c7c7cfe4dcd11c288a3446106e7f26fa88c5dcd6a2308f36a88c20cd2a231e337288c36cd4a2316336288f6444bb798511d488be4463f42b911bbcfaeb83b22308014c88c3685d22316a10b806a4462fcac9118b72a244613caf1118bdcac4463f72d111b923a4446f9f2e111e088a84462d3e8110e088c7e84ef3d811199cfbf8465ef61fcedf08c7a95bc230a6d4f08c5ffddc231fff5708d57159c23ec114708c320dec2317e75b08c20ddac231f5f4b08c5efdcc2308ff5308c35b58c231f6d4308c5bfdf4231e7f5d08f0845b42317b94d08c7ee5d4230d2f5508c233d94231fa14508c5c15e4230de15908cc4bda42317b34908c78cdc4230c6b5108db9d41679c2118f52a08463f42fc11ade3af0462e0adc11dd70a704614eaa1c0f608c5ffd58231fff6608e604518231eff7a08c279d68230bd76a08c223d28230d1f7208c357d482309bf6208c5dfd0823167f7c08db5fd702308616c08d663c3fbd9811d408ba0463f426b7ed408c59b590230ba34408e5f85e0231f1d5808c260da0230d834808c5b8dc0231ee35008c278d80231fe74008c30ddffc30c1d5ff0c7875bfc30b634ff0c238ddfc30bff57f0e3f859fc31fb93f8563f8614eaf7e18f5eadf863f42d7e1ade3ba9032fc31fa163f079f861b12a7e1851298f438fc37d8543f0dbd5df7c3abe15df0fcb85b7c3ebe14df0f548575c1ebe18fdc8593b57c3299d65f0fee0517c3d52179f0eeb8567c3cae169f0d76f527c34cd171f0c36cd47c3083361f0c2acd07c30a755ef07f7862d2a0d40def0c3005bbc30d094ef0edb85dbc389e156f0c23859bc30ce146f0c2b85ebc30b495af0c2205abc316814af0c7e25cbc30a4952f0c305d8bc308a742f0c329df3c31ebd5cf0dbdd5b3c34cf54cf0c7d95d3c30ae554f0d7f2593c30c033518627861802f1e18684ac7878dc2d1e1d0e0a47861aa2e1e185a8a87862ea2c1e18640a07863d02fee18bc4afb861892dee18b1ba7b863d7aeee1bdbfabb862d0acee184c2a3b863d2ef6e1c06082a5b6dc3094f6b70c30bd2dc3087f7370cac7d4dc31ebd51c071b861a1286e18fa4beb86172ea1c0dd70cce7db5c31eef701066b862c2eeae18fd4aab861b0a59dee570c300515c308417ac07cb863d4ab2e1e310b4b869eae92e1ad40b8b86a90ea2e1b7abb0b861b6682e18fd9bf3861066bce18699b73862ee69ce18485bb38611d6ace18fa5b338618b28ce18b82bfd03e9c31ea55a70cabcda9c31ea14a70c7af5c9c30c335270c58cd89c378454270d6dfdf1c30a335c70c78cdb1c37c514c70c5a15d1c3168b5470c342d91c31e254470c7cdde1c3081926436c3863f526f16e870ca65cdead90e1adfdb83874c42a0e186a6b03867b8e80e1a5fdbfd878442bf618fdbb7d864bde9f61d510bbd8610ea1eb6d7b0c7ffd9ec316b947b0c5f95eec316e55bb0c2795aec317b94bb0c7ee5cec39b6153b0f4d858ec3096743b0c2d9df6c31f575db0c32fdb6c3cfa105db66d863ffeeb6185d3aad863f4ecb61842ba2d863f3ef361855bacd874c426f16e9b0c300526c31ea571b0c7ffd46c3be6161b0c2e0506c309617eb0c289d7ac309a76eb0c359d3ac31f6776b0c2b9d5ac3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b4538c301de4e31f875938e4a85a4e31f034938c277452a5e2718b36a89c62cf6c2718583a09c62d8efc7185aaaf1c6e462dc7184eea71c6148eec719d00ab1c616368b80e638c2a6d18e309db7a38c30ec6e05b471b274b51c6a2729a40ca38c2635c8e37bd15238c7a9588e308854238c7e849f3df871c870ae1c7c762d8718fdaa61c610eae8718533aa1c63d6ec8718b2bac38310e317ff7838c7ffd60e30c7f6838c29fd20e3167f7038c79fd40e3097f6038c5d9d00e31f677fd8c235d7f630cd76fd8c783d3f63090f77d8c7fbd5f63081f67d8c7e7d1f63085f7bd8c22fd6f630cbf6bd8eaec52f631fff73d8f4ec54f631f7143d871ec7eb423dc6c3d8cabcdf7630b335dd8c5ccdb7631fab4dd8cbb1dd763087549d86aec6a806cbb1a388a2ec7d722f3b18479acec644de6f56e9d8c7e842f6d93b1b92eb36c3c7631fff51d8f2e458763cdb141d8c377dfb6317ff5ed8c7f7dbb6317d34ed8c595ddb631eb756d8cce7d61c1cdb18bffa36c63ffef5b1e2d8ad6c6186ed5b18f7fa56c612fee5b18b3ba96c62fa6cad0e2d8c7ffd0b639eb17cd8c2f95736355c56cd8ea6c5336317d374d8c79fcfe4da9b18f52b26c62ffe89b18fffbc6c62dfeb1b185ebb46c6111e91b1868fb86c61abea1b184dfb06c62efe81b18b3fbfac63e0abeb1beafb7ac618c2598ecf58c7a95dd6317ff5758c7ffd9d63d2514758ea945ed63cab15b58c5bfdad630bd74b58c347dcd630d5f5358c26fd8d63177f4358c59fdf5630c775d58d229db56343874d58d663dd5636d7f5558c7c14fabdcab18b36a2ac63ffef2b1cd68acac614fed2b18f3fa4ac619aee2b1840fa8ac610bec2b1865fa0ac62f6efcb1b5bfaf2c6b78edcb18550a72c63d42ecb19579ab2c63fa6ccb18619a32c62c66f4b18499ad2c61066d4b18519a52c63c66e4b18699a92c61b66c4b18b79a12c62e16f8b18bc5ae2c61be6d8b18b45a62c611e6e8b18685aa2c615d6c8b185c5a22c78a62f0b1d298ac2c7ea62d0b1f898a42c619cae0b1b206a82c61352c0b186ada02c616b6ff318badafcc63eb6df31850da7cc63c36ef31868dabcc61636cf318fc3a3cc62e8ef731849dadcc63e0ed731841da5cc651fae7319a40a9cc78662c73194cba1cc61afefb318f51aecc6c72edb31f598a6cc692525f28f598c59b556631fff6598c353d166316597998dd15d666308116998c32e526636a457198c240d46637729064e70cc63d4a83318fffbf4c6145ebd318688b74c6f08a9d31ba2bbb4c6f8a2ad31862cb34c63c4a8d3184cc828e3ea631fff5a98c5ee5aa631fb94a98c28bdca6370d706a7694c63ffe3ffee298c7a950a631fff7c98c381572631f056c98c241532630b057498c35fd52630d6f6498c2ebd12631ebd3efe7c4c63d4ab1318536b44c61b4691318fffb84c6532ea13186bfb04c63d7a813186c2bf8c79462be318517b78c61a229e31bc22bb8c6e8aeae31be28b38c618b28e318f12bd8c61272b631851cb58c6fb86963185feb98c61532a631840cb18c62fda863184b1be8c618f2ba3186b7b68c6fbfa9a3185d7ba8c61486aa318fa2835e3946309094518c7a95e4630a6d5918c368da4630ba34918c7ffdc4631fd95118c2965846384314118c353df8630de15e18dd15db86355054e18c2445d86309635618c362598631e934618c2315e8635c035a18c7d65a86317ed4a18c5da5c8631f695218c2d758863661d05d7610c75062f8318b92ae0c7eda2d831868da60c66c42e83186b898cbb50631fff6418c35bd1063dbd17818c356d60630b5b6818c5d6d20631f5b7018c236d40630a1b6018c786d00630d1b7fe8c2c6d7fa31f1b6fe8c316d3fa30dbb77e8c7e1d5fa3174767e8c266d1fa3093b7be8c2d1d6fa3091b6be8c7c1d2fa3083b73e8c2f1d4fa348c563e8c7a8d0fa360057de8dd91577a36b75059176f4612129bd18684baf463ffeabd1f4e8b2f46175e8bd1fee8bcf461a36b3d1fb68b4f46bef293d18652b8f46f08aa3d18464b0f46122283d1866483623fba309095ee8c3425bba31ea54ee8c246ddba3165b56e8cd8859ba30e0946e8c32c5eba395d15ae8c2325aba30cc973f0657461802e5d18484a97463ffec5d18414a17462ce2f9d186c4ae7461882d9d197d7a67461662093ef4e8c242553a30d0964e8efb4513a3784578e8c244563a30d8968e8c332523a308c970e8c329543a3f6d160e8c346d03a336217f68c59c4db0dbed18684b7b46f8a29ed1afbcbbb461052aed1868db3b4611928ed18b2d9115beda30ba35b68c7f6dada30d3b4b68c2eedcda30c475368c271d8da35f794368c3055f5a378455d68c5f15b5a308113c7a66b4715a2ead184ebaab4610eecad18fd4aae4315a392d17968c7c7d65a30cb76968c7ea56f2192d1e668b8b461bcaa2d18bf2b0b463f5282d18b0bbf346176ebcd1853bb7346b78e9cd1853abb346c962acd194cb879db99a30a754668fc185e9a3af615a68e9345a9a35bc74a68ca65dc9a39ae10b1b693463d4ac4d1d870a13462d6ef8d185dbae346b78ed8d1c468a63461c0ae8d18f82aa3463ceec8d18f5e96dfb11a309097868c7a9561a3b5516868c7f4d21a30c337068c58cd41a308336068c28cd01a31e337fa8c36cd7ea316f36fa8c5c2d3ea30df377a8c23cd5ea30d0b67a8d76f51ea3c7517ba8c37856ea374576ba8c34452ea3091173a8c29654ea37ed706c471d46121287518f52bed461a6ebb5194cbb6d463cee9b518f5ebad46b6feab518b42b2d46da628b5184c2bcd463e6eb3518b9bb4d47eaa29351859bb8d46a272a351eec0b0d4699ea83518436bf5463f0ebd51850db75462d8e9d51b27fbb546136ead5197d7b35461b128d51851293953eaa30d117a706d54655e6d551aedea55469eaee55186d9a95461766c5518fd9a15461066f9518519ae5461a66d9518559a65462ee6e9518485aa54611d6c9518459a25463f96f1518fa5ac547a1c2d151862ca45461a6ee151ffa0a8546166ec151b274a0546a272fe518636af94610da) (ReplayFast.packedGroup 6 0x99f6224c2e7d089316bf7c24c36fd70930bbf6c24c7c2530930c897424e4125509317b96424c7ee51093082f7824d291d60933d3d6824d6a043dbd9049a668b81271f12a04984c6b0126129a80498626bfe263f7ebf898b1fb7e26e00e9f89bf31bbe263f22af89ac03b3e26da722996c7c4e9625ef130a755bc4c7b7daf1308754bc4e5625cf131ef153c4c27c58f131f5143c4ef625f71308515dc4d6a05b7130de14dc4c20bdd7131e4f55c4d93a59713513945c4da3a5e713708159c4ff625a713163f49c4c2745c71309af51c4c7b1587130bb141c4dd3a412ddfd89da38a4a837b130db36ec4c2ecd3b13083376c4c28cd5b131fd366c4c30ad1b131fcb7ac4d8bad6b1309356ac4c7b848bd195898f39b9626ded20d72d2c4c29d58b13178d42c4c7efdf31340875cc4d01a5b3131ebd4cc4f85c5d3136d3154c4d6dfd93130ae544c4c2615e313d18958c4c36342c7dd189f4b8a46261436e1898603a86263f0ec189a1aca062618dafe89938fafa278ce29970ef44c7a953d130a6d7744c368d5d1317ff6744fd2251d1316ed7b44c7bb56d130dbd6b44c2ef52d1317bd7344c239d4d130ae76344c2b5d0d131ed77d44c2dfd7513096d6d44c5db53513cc897544c7aa555131fa16544d33451513b2897944c31d5d911b2898bffb4a2617be9289fa88b8a26bb7aa28986d9b0a262f6682898419bf2263c66bc898fe9b72261ae69c898635b3903d913635705ef6b22610ea0bdee644c7edd19130d4d65687d22614dab4898bffb52277e12948984f6b92261bdaa48986f3b12262fce84898bebbe226106eb8898b7fb622751129889853bba2278442cad0d444c7a9591131ea94444e8225e113d0895844c25341bfdd0898f52a4226110ae0898fd0a02234113c7116044c21d4107d8089abcfbfc26bb7a083edf84c2005be131ea54f84c29b5de1317ff5784fd4259e1316154784c7855ee1309155b84c2fb5ae130ba74b84c7e9dce1317975384c215d8e13095f4384c3805f61309015d84c2db5b61308ed4d84f8c25d61393095584c7dc596131ea94584c2215e613cd095984c2a7da61368c56d4064c274c428d08f184c337d4613fd096184c2add06130b4d46847f4263d4abd098fb8b74263d529d09b462bb426129aad09d8c0b342610ea0a9ec684f2b44156df5098400ad42614dad5098bffa54273c12e5098634a942614d2c5098493a1426164ef9098f0bae4261a2ed9098f87a642614eae909f884aa4263c6ec90986a6ac3831213538506c47c42617eeb109843ab44263f429109b0a2b84263f422cc2d084c7a95821317ff4084c2a2dfc131e6b5f04c28e5bc13d8210f1c678261002ee098484ab8262ffece09c004a382612c2f60986b0ad82616c2d6098fb0a5826184ee6098693a98263d4ec6098bd3a182612cefa098673ae8263dceda0985f3a682614eaea09e504aa82610ea0c66e504c7a9514130a6d7904ec02564130c676904fa02524137c457104c36cd44130bb36104c20cd04130a337e04c30ad78130dab6e04c7f2d381398097604c589d58131ea96604e2025181308177a04dbd5d68131ebd6a04d01a528131f277204ece054813e1716204c7c55081351357c04c3355701317ed6c04c2154c2e998098fd49839bd0130aa15404fc02590131fa10b13620267a7a7c44f804c7ea4a6cdb0098f52b4026b7f6900984a6b80263d52a009840bb00267a7a1790c004c2005ffe309095ff8c5ffdbfe3b6f14ff8c3145dfe30a5157f8c59459fe3095147f8c289defe309175bf8c265dafe31f974bf8c2d5dcfe316d753f8c375d8fe31fd743f8fbbc5f7e30a755df8c7a95b7e3e1f14df8c7aa5d7e30a5755f8e87c597e30a3745f8c7af5e7e351cb59f8d6dfda7e30e0549f8c7e85c7e3306751f8d391d87e31e7341f8c25cdfbe30d735ef8db4c5bbe308334ef8c28cddbe31e3356f8c5cad9be30b2b46f8c5ecdebe35a815af8c225dabe351394af8d1fe5cbe34cf552f8f76058be3086d42f8c346df3e31f875cf8c3735b3e3092d4cf8c231dd3e30a1b54f8fa5c593e31e5744f8c3635e3e30cf558f8c3435a3e30b8348f8c5b0c1945e1f1d8708285b43e31ea560f8c5d5503e3d8a17f78c7aa57de308856f78c5e353de33daf0b787bbc63d4aaef1a5fdb3bc6bdf68ef18f54bdbc6110a2066db78c7a95ade3f8714b78c7dc5cde31ea95378fabc58de31ea54378f6bc5f5e3098d5d78f11c4a7a1daf1e388a6bc610ea0c3ef578c242555e30d096578c7a9515e30a6d7978c5ffd65e394716978f1c4525e31fb57178c21d545e388a16178d4dbd05e31fdf7e78c299d79e317f76e78c5a7d39e316577678c28fd59e31eef6678c277d19e31ebd7a78d472d69e3c7c16a78d6dfd29e31fa17278c2b9549e309856278c5a1509e36f577c78c5abd71e31e6f6c78c593d31e36d317478f85c551e395716478c5b7d11e309d17878ff5c561e30a1b6878c5fed21e30b077078c5b1d41e372316078c211d01e30c477fb8c291d7ee31e1b6fb8c346d3ee30b1b77b8c791d5ee308c767b8c241d1ee3086d7bb8c31b56ee3483f6bb8c2ec52ee30d8d73b8cc19d4ee376c563b8c79cd0ee309737db8c20cd76e30a336db8c5dcd36e30c4b75b8c7bcd56e32faf65b8c362516e3082979b8c289566e308c969b8dca5d26e3433571b8c58b546e30ca361b8c5fb506e30a9d05617f5c62cdabd718fc3b75c62c8e9d718ba3bb5c65b46ad718f81b35c699ea8d71938fbd5c652a6b5718561b55c63dba0ca2cab8fba85cae3c67152b8fa5c58ae30a1b42b8c301df2e31f875cb8c31b5b2e3271f4cb8c28b53ce1e9718583aa5c62d8ec971b918a25c6148ef171858dac5c6120ed1718436a45c6c9fe0c6cf0b8c35ed42e30b7b60b8c286d02e30d1b7f38c2c1d7ce316c76f38c311ce4619e7186cdbb9c6180eae71e638b39c63e628e718436bd9c618dab671c950b59c6c9fe96718f2cb99c61b8ea671858d820eb8ce30c014338c59b5f4e31f015d38c2e55b4e30cd54d38c2755d4e317415538f89c594e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x97c97814c5ee56053f7c96814c7ee5205316b97014c5f9540531fe56014c5b95005309e57fe4c28bd7f930c7f6fe4c79fd3f930cbf77e4c5edd5f93be6167e4c7ed51f93c7b171d87df272f92b7c98be9ba723af933d4d60e465f263d4ae7c9c9e4a9f270f92c7c986dcb07230f931ea57de4c7ffd77931fb76de4c36dd37931e3775e4c22dd57930a1765e4c589d179317b779e4c2add679317d369e4c36e5f0e193c98f52b8f263ffea3c98fb8b0f261b7283c9f2e4bf726ab8abdc98be9b772618fe9dc98f3fbb7262eceadc9846bb37263c1e8dc98ff7bd7263f3eb5c9845fb57263ffe95c9a8ee9fc9bcb93887152e4fa7258b93b1c942e4c799df3930d675ce4c5d5db3930db74ce4d9fed95a1e9c9e7c8aa726124ec9c98593a27261a2ef1c9c644878db6393de8968e4c5a9d239309a770e4c365d43938c89045b707263d4a81c98fb8bfb263d52bec98fd0b7b263d4a9ec98bffbbb263ffeaec9c564b3b263dce8ec986ebbdb263e1eb6c9848fb5b2612be96c98f5fb9b262cfea6c9dd64b1b2617ca86c9aae2beb26110a7d5edd64c7a95b593de894d64c2795d5937d5f5564c22159593449136bf62b261002f2c98484acb263ffed2c9f264a4b261a02e2c98580a8b261ac2c2c985b0a0b262d12fcc98f44af3262ecedcc98473a73261bceecc984c8ab3262fa6ccc9fa84a33261b66f4c98fdcad3261066d4c98f93a53266b5e7f06f264c7a9549930a6d6264c368d09931fff7c64efd2571930aed6c64c5bb531931eed7464c598d51931e636464c2b5d11930c7f7864c5f4d6193de896864c5ee521931fb97064c58bd41930b4f6064c5c1501930de17fa4eb2246a8dbf498fffb7d27ee929f498f3fbbd2611aeaf498f07b3d263fde8f498fcf9c06bee9308015ba4c2425ae931ea54ba4c29b5ce9317d353a4ff1258e93ad4943a4c31a5f6930a695da4c59a5b6931e174da4c33ddd6930ced55a4f7a25969317b945a4c7ee5e6930b7759a4c25dda693b10949a4cb30dc6930de151a4c302d86930a0b41a4c20cdfa930a335ea4c5dcdba93a1094ea4c7c2dda931e1144846b5261002cd498536a35279292f5498b0aad5263c2ad549848aa55262f2ee5498fb7a952616bec549ef44a15262f72f9498fdcae526179ed9498627a65261bc2e949854faa52610ea50d6e4a4c20051293090978a4c7a9562939e4968a4c29452293165170a4c2a25429317d760a4f7a2502931fb97f24d391d7c9317056f24cf6bc19e19e498f52bb926a98aae49ef44b39262f728e498fdcbd9274492b6498b82b592794929649b7abb9926199ea6498f52b1927449286498b82be9279492ba49b7abb6926f5fe9a4984a6ba9272fc2aa49843a8593b949308cf4524c34bde493a0895924c37fda493098d4924c2935c49374310b9f689263d4ac2498442a09270112436efe24c242578930da36e24c7d35389308cd7624c333558930acd6624c5b3518930d677a24c355d689317576a24c203d28930a0f7224c5fbd4893) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f9f6914c22fd905192298bffb88a7d852a229ebe4b08a63dce822984f3bf0a61baebc298f87b70a612be9c298f5fa50a3d85317ff5614c7ffd98531fef4614c247de85397c95a14fdf25a85316b960e4650a62ffee4298fffa90a79052c42985bfa10a62cfef829863bae0a63d4ad8298bffa60a61b72e82986a6aa0a6e6dee3b0e414c7ffd1053) (ReplayFast.packedGroup 1 0x7d14c7ffd7453ec296d14f5f25345392297514fdf25545317676514c7d9d145308d77914c783d6453)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 77, 87, 105, 168, 193, 201, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 105 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h105 : (2 ^ 105 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h77, h87, h105, h168, h193, h201, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b43 b52 b84 b96 b100 b103

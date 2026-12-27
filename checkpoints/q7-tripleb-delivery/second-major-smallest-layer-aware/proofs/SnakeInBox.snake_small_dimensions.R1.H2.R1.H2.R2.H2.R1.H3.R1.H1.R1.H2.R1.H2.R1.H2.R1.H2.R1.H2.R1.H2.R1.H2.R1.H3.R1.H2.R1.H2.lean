import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd5da4246)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13be70280)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10760740c)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16eed629e)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xeddd4254)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15369f28e)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1422744d895) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1448d8)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x113e2026a)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13625449883) (leaf 0x184f022aa)) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfc5f13e0)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x160eba296)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x130e5a27a)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1c22844e891) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x141e7c284)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10d613424)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x152874)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x15aeae292)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x128e4a276)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe6dc638a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14ce9228a)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13783e)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x2b9)) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1025fd260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x165ec4586)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1aa15429815) (leaf 0x136e664ca)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15e2a4538a3) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(start h 4 (by decide))⟩,(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd95ab248)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13ee76282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf15db256)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1576a7290)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x125643274)) (leaf 0x1c23646b859)) (.fork (leaf 0x14227c4d897) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe45c124e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x149e8c288)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x13683c)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e)) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xff5f725e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x14c868)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13466127c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2b4528a3) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdf5b736c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x144e82502)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x110619430)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x17def42a6)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf95eb25a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15deb4566)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1822844f899) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14f69752c)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1388c0)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b62744d893) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x131832)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14e86c)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1408d0)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1d22a453889) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 45 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x124898)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13d673282)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10960b414)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x150870)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12b826)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1488e0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x12363f272)) (leaf 0x1b235c6a899)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe35bf24e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148e8a288)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x114e2226a)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c)) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12f8ae)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x161ebc296)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13365f27c)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16629c51883) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdd5b3364)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x134838)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x17aeee2a4)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xf75e725a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15ceb2294)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13c848)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14227c4e891) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x14685c)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862094)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x63e)) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1035ff260)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x168eca29a)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x137e684ce)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 49 3 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(finish h)⟩,(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1428d4)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10c611266)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x176ee62a2)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12c8a8)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x126e46274)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1be27c4d88f) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe5dc4250)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14b68f28a)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11762744c)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x18ff1862e)) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1005f93f0)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x164ec2582)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x13f84e)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe05b9370)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x145e84506)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11161b434)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x16228448889) (leaf 0x180efa2a8)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15eeb656a)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13d8ca)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1822844e899) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12a824)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14785e)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b627c4d893) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x105e04406)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13ae6e280)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722c454889) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd65a5348)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x141852)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x108e0a264)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x16fed829e)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee5d53a8)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1546a128e)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12263d272)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xe2dbe24e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x148689288)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11462126a)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x1857032aa)) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1616bb296)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e84c)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14e29451883) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdcdb2362)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10de14426)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x179eec2a4)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x12d82a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14a864)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x129e4c276)) (leaf 0x1f637c6d89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe75c738c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14d69328a)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11a62d26e)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x2bd)) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x102dfe260)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x167ec829a)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1376674cc)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(start h 6 (by decide))⟩,(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12581a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13f6774ec)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1518f2)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf25dd256)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x149862)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x125e44274)) (leaf 0x1f23646b899)) (.fork (leaf 0x1be2844f81f) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x128820)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14585a)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x116e2626c)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae)) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xffdf825e)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1646c1580)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x134e6227c)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2b4548a5) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 51 4 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xdfdb836e)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x145683504)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110e1a432)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x16224446889) (leaf 0x154878)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12e8ac)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15e6b5568)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12de54278)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1822844f891) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xeadce252)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15069928c)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e635270)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x105603262)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x16b6cf29c)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722a452889) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd85a9248)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13de744e6)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1726dd2a0)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf05d9256)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1566a5290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a8c4)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe3dc024e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14968b288)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11562326a)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1887092ac)) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xfedf625e)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1626bd296)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x133e6027c)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1c62cc51883) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 50 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdedb624c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x144681286)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10fe18268)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1538f6)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xf85e925a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3564)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12be50278)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1c22844f89d) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1298a2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14ee9628c)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11c63126e)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x103e00260)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1696cb29a)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1386694d0)) (leaf 0x1d639c71863)) (.fork (leaf 0x1622a453889) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 45 3 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ce12422)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1776e72a2)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf45e1258)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x159eac556)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13b8c6)) (leaf 0x1f23646a899)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe65c5388)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14be9051e)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x2b5)) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1308b0)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3584)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13666527e)) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2b452825) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 48 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(start h 2 (by decide))⟩,(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xe0dba372)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x146685508)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1358ba)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8)) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfbdf025c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14b8e6)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12fe5827a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744c821) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xecdd2254)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15269d28e)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x139842)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1b627c4d81b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x106e06262)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14f86e)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d22e454889) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 3 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd5da4346)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13be704de)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x132834)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x16f6d729e)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee5d5254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x121e3c272)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2544681d) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe25bd24e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x147e88288)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x113e2043e)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x16625449883) (leaf 0x184f02602)) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x10c175) (leaf 0x160eba572)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13165b27a)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227448821) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 43 3 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(prev h 60 6 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(prev h 50 4 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdcdb224a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1528f4)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf5de4258)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15b6af292)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12964b276)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe75c7250)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14ce92522)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1378be)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x2bb)) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1025fd3f8)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14d86a)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13766727e)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩,(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd9dac248)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13f677282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf1ddc256)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x157ea8290)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x125643484)) (leaf 0x1b235c64859)) (.fork (leaf 0x14227c4781f) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xe45c1380)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c516)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x1368bc)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1578fe)) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xff5f73ec)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14c8e8)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1346614c0)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xdfdb824c)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145683286)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110e1a268)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x14224446889) (leaf 0x17e6f52a6)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12e82c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15e6b5294)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d653278)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1c22844f899) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea5cd252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11de34270)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1b62744d88b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1318b2)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14e8ec)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139e6c280)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1622a452889) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd7da8248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13de74282)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x109e0c264)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1508f0)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12b8a6)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x155ea4290)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x13a844)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xe35bf37c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a512)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x114e22442)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1568fc)) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xfe5f525e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x161ebc576)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13365f4bc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1662ac51883) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 47 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 50 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12681c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x143856)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1348b8)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x153876)) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf7de825a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15d6b3294)) (leaf 0x2023f460881))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x13c8c8)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1822844f89d) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x129822)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1468dc)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11be3026e)) (leaf 0x1b235c69897)) (.fork (leaf 0x13e2744d88b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1035ff3fc)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x168eca592)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13866927e)) (leaf 0x1d639c718a3)) (.fork (leaf 0x15229c52889) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdbdb024a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x176ee65ca)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf3de0258)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13b846)) (leaf 0x1c23646a899)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe65c5250)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14be9028a)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x117e2826c)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x2b3)) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x130830)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1656c3298)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x13f8ce)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(start h 1 (by decide))⟩,(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xe0dba24c)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x146685286)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x111e1c436)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1816fb2a8)) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14b866)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12f65727a)) (leaf 0x1c23746689d)) (.fork (leaf 0x1c22844e899) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12a8a4)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1478de)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11fe38270)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b627c4d88b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x106605262)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x16ced229c)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13ae6e4da)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d22c454889) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x124818)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1418d2)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10960b264)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xeedd63aa)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x148860)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x122e3e272)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe2dbe37a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148689510)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x114621440)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x185703604)) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12f82e)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1616bb574)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x132e5e27c)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15629c51883) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdd5b324a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e615428)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x17a6ed2a4)) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12d8aa)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a8e4)) (leaf 0x1f63ac6d87b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a64d276)) (leaf 0x1f636c6989b)) (.fork (leaf 0x14227c4e899) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe7dc8250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14d693524)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862054)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x2bf)) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x102dfe3fa)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1686c9590)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x137e6827e)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩,(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12589a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x142854)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x1766e55c8)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12c828)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1498e2)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x126645274)) (leaf 0x1f23646b859)) (.fork (leaf 0x13e26c4b88f) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1288a0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1458da)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11762726c)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x18c7112ae)) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xffdf83ee)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2298)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x134e624c2)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe05b924c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x145e84286)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11161b268)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1548f8)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xfadee25c)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15eeb6294)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1c22844f891) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xeb5cf252)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x150e9a28c)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11ee36270)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x105e04262)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x16bed029c)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a66d4d8)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d22a452889) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd8daa248)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13e675282)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf0dda256)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x156ea6290)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x124e42274)) (leaf 0x1c23646b899)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xe3dc037e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b514)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x115623444)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac)) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xfedf63ea)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1626bd578)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x133e604be)) (leaf 0x1be36c6789f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 50 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xdf5b724c)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144e82286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x110619268)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x16224447889) (leaf 0x17d6f32a6)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf8dea25a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4294)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14227c4e821) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14f69728c)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x138840)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x103e003fe)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1696cb594)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x140850)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722a453889) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xdc5b124a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14167b4f4)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10d613266)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1776e75cc)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf4de2258)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x15a6ad292)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x128649276)) (leaf 0x1b23544c859)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe6dc6250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14c69128a)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x118e2a26c)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x2b7)) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x101dfc260)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x165ec4298)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x136e6627e)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ca2d452825) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩,(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12781e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x144858)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11361f26a)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x15587a)) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfbdf03de)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1606b9296)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13065927a)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1822844e891) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xed5d3254)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x152e9e28e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1398c2)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b62ec4d893) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x107607262)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14f8ee)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x1021842f851) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2b45588b) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 50 3 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc28d875d0a31337e66f86c09a0f070435f4d0580aa1af2681c6b70906101c67e4d0185521b2267fc4a70a1d33f635b83110cc6106a67dc1a9034a30ba67cc6b901720a246414cf78172090267ac45b08c23372679c4c30aed33c60b0871502b533be2bf875b0af933b608086b899d714b42938c3499d30b5c09880e302ad305660a8c310be217bc2ef86c90d8a0aec1534ce78426339616582a499c7170c2e486d499c30b3435e4cdd8b0a337266fcccf0ac633762c48c3499b71af41658053027d336635c84470e9e110266bc089011630ca66ac6930d0a0ab2669c5470a9630c2668c51f0d7d333e360855f1842158a666c3e70d7a0b2c3634ccb83b2075c6174cc9838a072c6194cc796b22da2643cc871311331664389869987321c4c24cc1990e260a65fcc871301319663288a2997b31944504cbb98ca227a65ccc65113932de632889a98ab315444a4cb598aa224a659cc55112132c662a888e995f31544464c5398a621da656cc5310e932ae62988729953314c4384ca798a621ba652cc7710cd328e6308810994331844074c9f98c2203264ecc611015326e63687ee98cf319c3ef4c9998ce1f72634cc690fa1317663487ce98e31f046388c5d0f65325e63887ae992b131c3094c9387ca1112648c44907aa1082647c3b5076e1b52646c6c5095a18942fd4c8b81021ad2644c99b09962672643c97d187a25fa642c87907ba21ea641c0fd0d713206338866f0d7200e435f4c7f809e013263ec6b708421cd420f4c7b8cde187263cc7e70fd231661a986ba98a721ac61d886c98ab22244458c6398c60fa435e80bd0d8d318e35c80bb0d79317e43c870110f5316e45288a718af035407086b708061ae2632c8971886226263ac85710aa1bec4154bbf907e01e44204c7798ee214441f884118d631dc6378c6110a22efc4008811104631dc6308c6d10a22efc4298837107220ac40f880f18ea1ffa635c8150df2205a5dfc841107e1fdc37887f898ef31dc5df8c61102631bc4028c6b0fea319c3f28c6518ae316c62f8c6318aa314c5b38b650ee9314e629878298ab31543c84c6398c61e6a62fcc5f0f51316e62d87b898af315c3e44c6598ca1f5a5dfcc6118de31b46338c69104e20a440a88171022200440187f70ff21fc43ef87d1177e317462c87b10f661eb43d08bc10f3d2efe3e087bb0f7a01ec5df4c7798c231bc636883b107a20ac63988231022200c63ac7ef0fce1bb43f44c739056205437a881698e331c43ce8c370f3d31c662c87a0977f0e5c35a4c61900e31044044c6f98da31ac3f94c6d98da31bc6308c5d18b21f0c3e287bd0f621ecc3d687a1177e1e7a637cc690fa531b663387e098d731ac6348c650fa931ae63387e298d31f2c61f87cc98cf1f6461c87da98cb315c63087c698af316c62b87b698b7317c62d87a698bf318c62f879898c7318c6328b6516c61dca632cc530f01318e62a878e98c3315c62e87b498af316c62b87a498b7317c62d879698bf317c6308b6316c21dc2630cc530efd317e62a878c98bb315c62c87a298af316c62b879498b7316c62e8b6116be1dba62ecc530ef9316e62a878a98b3315c3c98c5918b62d745ad876a98b7314c3bc4c5998aa1e1a62bcc5718b22d7c5ae876c98b3314c3bd4c578f123156358878498a71ab43bb4c5180121ccc0054c4f80121cc40054c4d80121cbc0054c4b80121cb40054c4980121c940054c4780121c5c0054c45800a1b940034c43800a1b8c0034c41800a1b840034c3f800a1b7c0034c3d80021b740014c3b80021b6c0014c3980021b640014c3780021b5c0014c358d661abc3684c338d621ab43674c318d5e1acc3664c2f8d5a1ac43654c2d80161aac0044c2b8d52002a614c4df000d309e26e8006984b136c0034c2389b2001a610c4d7000d307e26a8006983b134c0034c1b89a2001a60cc4cf000d305e2668006982b127c0014c13893a000a608c49b0005303e24c800a981b0ff40034c0b87f6001a604c3f9000d301e1fb8006980b0fd40034c0387e6001a600c3f1000d2ffe1f7800697fb0fb40034bfb87d6001a5fcc3cd00052fde1e5800297eb0f240014bf3878e000a5f8c3c500052fbe1b4800697db0d9c0034beb86ca001a5f4c363000d2f9e1b0800697cb0d7c0034be386ba001a5f0c35b000d2f7e1a2800297bb0d0c0014bdb8682000a5ecc33d000d2f5e19d800697ab0ce40034bd3866e001a5e8c335000d2f3e1998006979b0cc40034bcb865e001a5e4c32d000d2f1e1958006978b0bfc0014bc385fa000a5e0c2fb00052efe17c8002977b001c17b80049777001c17a80049773001c1798004976f001c1788004976b001c17780049767001c17680049763000c1758000975f000c1748000975b000c17380009757000c17280009753000c1718000974f0b7c0044ba585a200225d1c2a100112e860ff8008973f062c0004b9d831200025cdc18700012e660628004972f030c0024b95818200125c9c0bf00092e460528000971f028c0004b8d80b600125c5c05900092e2602b8004970f012c0004b85809200025c1c04500092e06021800496ff01040024b7d803e00025bdc01d00012de6002801b000d2dde0028019000d2dd60028017000d2dce000801500052dc6000801300052dbe000801100052db6000800f00052dae000800d0005) (ReplayFast.packedGroup 6 0x17fc3624e4f83861afa726c1b90d7d392e23686ba9c9317d43624e4780fe1ad2722c07d0d69390e15386c89c830e8435a4e3f874a1ad271ec39b0d6938ee1d186b49c730e7c35a4c5198a20b82635c6b70802198c20f4dfb8d8a199c6dd8da29c4b00b418a86b6995732ac712885f18ea215442b8861075e1ad44208845105e37ec40a806d102d319e40a881706fa1b0a712ce2518ce210441f8c6b18ce20fc7128e391bf620c440c8c9d1bce31e464c8c5d1bf2325c3d586e70f5931ae415882f18d637ea71cc81500c6205a71bca3f1b12290271ac0f10d6d38ce0d681af185d38c635c80db016a320a717c6b9015e042c68b4e2d91b6114446e4bfd81061ad2649c6b90892324a66cc6b919b22ff42268c349c57166c2ce86d49bf337e43df4c6798ce2122714cd2b1651389e6958b269c4b319c4254c7998f21faa6f3cde70ff5388e57e8aff1c420a643634e2195fa19cc57f4e1f93de07344f84e1d947e162c5204e1b88ae048c61a8e19988a30ca70bc9631bfa258270ac939122e247a709c9ef0a5e27c2708c2910d7e19ec14586c69c1f02e41224b9197222e3c6414e0d9b260c9c35a4e0b820a1ae2704c5870b061b52703c5490a9a339667286c89c0b1b140cb82bb0455380e14780cb04e13806184850e9bff10142048c309bfb05ec35e4c7182d20562652c16902b22efe0998131185d31ce0f6858b0d8131860df86be98df105420b8c3098db1b141058275045531de12186c6994330dc1804ca3882210346184c5389ca197428b4c558d7611cc3a6846e98cb15442a78c3098bf27bc0ea89f09bef37dc62f8c6518aa32b44438c531946328463b8c6d18de3184433885510d220546398bbf102e215c1c087e8977f1fbc4018bbf102e205442b88550fee1fe403a83910d692efe40887ff101e209441b8bbf10993286650881f194a31d44194ca3994a31d46518837109e31dc4344c5f98b622c26fbc8c5118637dc4598c5f116937de6568883196a32f4634cc5b115d32b66568c6918ce213c6fb8ca3107131a64328c67109220fc420886310ae1bf442a4c679bee20d44198c731bf7327c40d4df7993e32844104c9f993e37dc6fd8c6718d237e46384dfb98f21fb26fbcde70ff937e66fc8df70d6a1eec19387bc9bf31afc6fc8df70d6a1ef419287ba9bf31ae43de803f0f7537de3dd8d930f7937d64b78c4712e137ce4d48c45135537c636189b70a0226e26f7c6c314f6173453c4ded95e219945794d2b9a562c8c6dd8b209a571b146958b231b8a2c82695cd2b0d91326e5a48c4f169532265a88c5116a5328e65088251946379c6378800994332846448c79193532266f387fe9bd737ac4ce899b1912068c3634deb8d7e266c264899c9bd304fc35e4de78fee34143fc4de590aa215c1e183bd1869378e4f489fd13fe27bc4f889e30e4227625c9c6b901fa2e4c0804d27862216d46934de18616108a6efc3e50885376e2988dda9bbb2b4412c8ad29bb714d461a4dd98cbe19526ebc36b060a0c026eacc631a0a04fa6e9c4e50cba19526e8c6c7040a094c1214dcf8d7211045fe8bd91869373636285fb0eae17f26e5c55d0d81372623586ba97fb1ae46cc8bfd0881371e494892b08f61aea6e2c2bd1b761b126e1c2ab0d9137062f185e5186136fe20e86b69b7b154c3614dbb8d221aea6dcc6b5073e369c6dbc3a9186936d626385809b6713d427d8c309b27364c01d86b89b63093c1288c329b5f01940338c2e9b5b087410d8c2e9b5714e42a18c349b531b042b187570ac9369e35a839f17c20e6a6d2c55f0d81368e2fb86c49a1b160468685769b430efc1e086d49b3f189c31186210c4a30d41dc8d9d87761b526cdcad10c522b4a6ccc43f0d71365e0be80c919e1365612387050485364e01e83290d7d3646494814f1255363e23184610da936362748c309a572c845918d2b0d0e1b026c5c4450e76110a6c4c5990b2630d26c3c7030205361631586310da9360e2f585e918613606275850e9aff06f435f4d7d91c223da6bdc5810e8e15ea6bcc0850d6935de1e886ba9aeb159c3604d09898e19e46844d7384b61b4a6b8c6b91a2e1c146764d6f87ce184a6b1c5371ac535b65848c4b161535ae38881589a1b2f946864d6982ea34626b3c4e30b5135965688ad30c6e18e461a4d63875a175a6b0c6b502fe021a6afc0870d69357661a84ab0acd356e2e58cee9ab308143624d578d6a1bbc0404d5588021952682cd0506b21ad26a9ca13144d304e6098c309aa32a1c6248a889a932cc46a44d4f8d6a05f40404d4d8e460ab2690c20b054d34ee69d8d211a85352e6918b3c9a93348c59d4d478c46188436a4d4589da143a6a1c6190d8d34fe69f83a09a831adc2138431083934fe39d83a29a7b066425a86c498071adc20e8c03083534ee69d86b69a43348435b4d3b9816301c20c4d3987ae30d269bc467079d34d622584449a671ae41478cec9a63112c22786d49a5f278c4fc4d2d95a2094c5694d2b96420afc5914d298a461cfc2904d278a1e1d742864d258b2a1b52691cb35189a2cda68fcd1f0d6934865fd8bfd0831347e1cd8749073934761b883869a37171c2bf4d198252055a68bc1070d7130165f58c05186934561c387490709344e26586c69a231adc20d87510831343e117871b046134366148c349a1724a40a3892a9a13)) (q (ReplayFast.packedGroup 6 0x12241c34f418802104c63886b69e7f0c6475d8bd51c713cf60b3817102b936ee3498dbb0d813cee5eb8bd307113ce61d3834b07153cb63628f271e593cde2d685b91a8d3cd61838ca09b9f3a647448c191b9d3cce1848ca09e6308241038c2e9e5f17cc36482190bda1b1a76ac6c106921a3c36084b11da93cb63628e511cb612b41ec8c349847396c6118da29e5716ac2d98d469e5317742ef8c309e4f18943138c349b0f1ae46c38cec9e4b02d47424e29842e08546174c9b8216043c6194d959b2a1b1a6ddcdbb057e1b12733c6b70052043c7334ed58d8216bc6d24ed795562b0263cca9b14de31e276cca4514b53b7650e8a34998328745174cbf93ea282a65dcdf113bd385e4e489de9be727244f24edb9db637ca6facdf51be53b7e49789409dc324bc4a34ee3920e246a772c9071241329e65388f698b7316c4694ee79172234a774cc5b11993bae45c88cc9ddb37ac56a8eed157d37ae6f78eed158537be6f78deb1dd62a726f7cdef155937ae6f58c791dd229c26f5cdeb1dce29726f5cdeb1dca291a6f5cdeb1dc628c26f5cdeb1dc2287a6f5cdeb1dbe28326f5cdeb1c2e27da6f5cdf11bd627826f8cdf11db632ec65f89929be337c44e54edb9db6330476e89589db73b4c76d89429da73b4c76c89309da73b4c76b891c9da73b4c76a89089da7329c76988f8994f32bc65388e2995f316c65788ce98ff30e45b88ccb18fd316e65b8c5b11753b465b68b6b186e00d467d80209ac716ec6248d629c37114c0908e1a9a6f102c2ef8c3b07ce0f4c69b4c9f830a054a65accb5193d379e65a88451bce3b4442e4cb7996a32dc64d88469d9f3b3c7144ef59d9e3bd2778cef11de93c8e5678ae09e432b345704f1f959e2b7a78ecacd15bd3c6e5518ab89e332a8c55b4f1794ca317278aca3d14a53c4e51d8a529e2328f45284f0f94762942786ca1314513c2e50a8a269e1327ac5004f0793da2802782c9ed14053c0e65489d4990f25346434f01929e321a77fc92712753bf647f8912995b240448a4df79bee23ba655cdf711d9327e4228cb6996b32d464f881c996b20644184ef7967e3bda65ecb3f16893bee77d88d698d33bec46a4df79df637dc46c4cb9997222f277dcefb18d232f465a8cab195a221277dccb911813be665c88be9def2d046634d4b9666352a714cb1f1c513bd658e8e289c4f2c6c7134ef39632389a767caef1d9d3bc65768ece9bf32bac6fc4eef95d237e264bcae7192d3bb65548def9dd62a6262eca7718b9326653a8c989aa329cc6a88def150135466a88a8e9dd73ba47758a6d1bde29f2775cd5115153ba652c8ee794863b965168ee394363b865048edf93e6385e4ee8deb9be2271a654c999195132c64cb8cb0996726546594df3932232ea6f8ccbf1be237cc4c78deb133d37ce6f989ac9be337c44dd4c8792be321a662c95d1989330e4ad8cc29beb255c6604cbf9dba32fc6fa89551c2e25926facdf512e53b7649f8edb925a3b6648c8ed7920a3b5647a8ed391be329e4658caf98b622da65bc85b1bcd316e7688c5b196e32bc43e8859194d316e62d88a89da3210c64dc819105932763d68c9c99131eac64e4cc7998e322464d8b4e991332245ab4cc7998e3b4464d8b4c9da332245aa4ecf9d9e2c1c6f68afa9d9f35b45894df99bf22c146f68af89bf335b45884c97992e2c0c6f68af6992f35b45874c5d98ba37bc5424c5d9aa22a4a64ccc991bde2a0a64ccd51152131e663c8def14fd31e66a88a8c995332a463c8deb134d31e66f989b4995337c44e14cb1996232a46f589a4995337cc4d94cb19be22702659ccb3196237ac4d14cb19be626c2659cdf1137d32ee65d8cb31bd62682659cdf3135d32ee6f889bc990f321c65d8e1712d932ee6fa897a998b331465d8e1712d532ee6fa89789987330c65d8e1712d132ee6fa89769983330465d8e1712cd32ee6fa8974997332e465d8cab110232ca65ccc5b1159379e6f38cb9196232a443f4de798b622aa64ecc9d1bce31e464c8c5d192e37e2766c3df0d753b2e2ea86b503fa174c35f4ec985960b346da86c69bbf1ae42248dde9d8f30ec10480a9014d378635b844d1bc1367e61c805f00a601326ebcc371bad368631086231b42367a762cc490b36175a684cd090d7d3b0e32c86690ca9324664886b699cf339c3644ec190ae0ebc42a4ebf82b21c2c0ae4d798d7611cc3a284709aaf355c6bc4d0f9a1e1b12694cd290d7d3af6620805c9d77110435c4eb9855a1b2275bc2a50d913ad615786c89d6709043634eb188de1aea757c4450d713ab621186b69d57079c3604ea9987a1282625cc4b0cfd3a9e2fc86c49d4b18543634ea38c3a1b1a750c6170d8d3136626869c9d3f31142704e9d8c261b1a74dc61b0d8d3a6628c86be989f313c16e4e978aca1b0274ac5610d813a4e61e818c9d23158c3604e8f987e0cfa746cc490bad3a2e29186be9d13147435f4e8784561b12742cc3b014d3a0e0f286c09d0307a43604e7f9892080273ecc39009939ee61b80209cf316a43614e7784661b1273ac22f0d8939ce11686c49ce308c43624e6f848a1b1a736cc4b054539ae07f86b89cd330fc0234e6781e61ada732c1430d79398e0a086bc9cc3051435e4e5f83761afa72ec5fb0d89396e2fe86c49cb3107c35b4e5788321ada72ac4210d6d394e20d86b69ca3) (q (ReplayFast.packedGroup 6 0x55a82acf271d3534fe69f86b4a09f1224827505386420ffc828c3051941413e2da8311071135ce5688ad31bba35ca689c929203624aa74ace951a253b3676683dd0d6d40f6129825d0d8e30cc31b903ca09b40ac559504b851e320a824c34d1869411e12a86290d8d41166828576a087171c2bb50418d8e3a8c3a78ea09aaf00bc6ab503f805e30ca81ecc3f186940ee2618ea8a06b130c81a4e658d7a39843778e64a0733fbc61a503780721ad281ac4c51d6536d62e38db4984b05fc6414ecd815a3b343624f518a2e3d446128c34a06704ac35e4ebb8d72124c75d4f7591b623740908123186536de1d38db69c730c8c71c4fc18d6e0f6c32f8e529a431b2415d8d209c1b00fc70686be9c8337f40bb8e409d2b13240d186be9fc31b047f08e94a01340247118fc0a0131b147118acb1e4640247ba50319c463dd26f5cffb1eee32747cc8e211bd53c5e7fd8f1698f33ddc7fd8c789bdf38847bb8ffb193a3e646f78ac69aa33fec6a84ef99c423be26facf991be937c67108f99193a37c44f24cb39f3232ca769ce21193a3b4c4a34cb19f3232c2781cf991e0531a67108c689973388465c4c5b993a388462d4efb9c423bea76dcc9d1f32388476d4cbb993a38847cc8cba9dd332747108ee8a05f32747108ed31281329e7108c9d194d32be7108c9d195d32de7108c9d196d32d67108c9d19693bf66558efc995b32ac6564ef19c463bc2767ce231d9d3bd67118ef49bf3388c6fc4eef9c463bba78dcf771e353c667bb8f1899333fec64c4c5d9ff6299c62e502d9eee2a7a815cf77154134f62598d3d0d8140a606c80dd185d409e05c8e60a04b0dac2088f34a047038c0728c2ea0433854481890aa03f195c32d86d4a03b1ad45db83191b71406e23c84771869406635b816901a638d280bce950ea63a427f1c5b11fc5405633886c6a027215c1d78854a023176c7938e5aa01f037c806c17502bd402e2c48be10af9402656d8add1b362af456250078912394a802cad11fe62b4a801c17700c20572800cc9d1c4232bc6be8ca71c5a23227ffc1c703921b4a7fec9db0d7e27f44ff8f9b9c3e278c4e289cc9bef27e44fd8e1f138a385a7fcc4e50ca9322631482570d8d32ae7108cab1912231c6428ff91bed32266348df6990b3edc4594f77952a3cbc54b4e2190f2388443c887b1eee321435d4f77815a1ada710c6c51d9a21ea711ce230d7e38843638aff1eee3f7264ecc9d062632227cccf991f361b027fdca6b0b8229a27fcccb91df53d367a686c09f4301840be8fa09fef034c7fac28704e13cce1bd831d1e65305e71688b49843308460b857e9fe7190431f8c349b2f01846cb4ff19862328c1bd831d19413fbe25184b91d513fb642b808f10a93f3e7e78e9a9fd71b142568517184e39225e0c6c507b212a46d14bdb97b62f046184fe986f20dec6184c6b8d6e11342008c6a9e9f0ea41868f4f1fcf1d041c44fe587560eb436a4fe386a236927f0c7431ae9373e35f86b90cee0c8c6518dce9fbf12241888d149fbb19dc35c4fdb8d6e199c1ed8d109fb31afc33b83231d313f5e2888c1f0a1d3f5635c80370d720a5c05c80dd19053f4e247848902b6032435b4e93833e3a4a7e8c0251cf52f5e5eb8bd307093f3e60e8e9c9f9b0ecc1d886d49f9705f435a4e119c223a227e4c1cf18653f1e16582b09f8b1adc22483d519221ce47564f8d82ea3e327e1c44918693e262bb8f890b022f9461a4ebb88963aea7e0cacb1e463dd47dfcadb15ba34b455d8ac49f7b236c08e88dc9bcf38b44648eea98eb28845198a48996b32d463a8de69f2705a47c986ba9f7727344f14fb995a219045694fb791b6044c46e4f799ef21afa7b2c6bf0a5a3d927dace8d0da93ece66e8d7b19de12fc1aa8c349f631ae41f28e9b18163aba737c6c718ee1c747374f59861e3d647b34faf8d6e0f5422f8e549cb32abc5624f7f9efe39627d6ccbd1ded3eae46d845711b93ea62968f6697d335d45f48da49f4f0a6c35c4fa582de05a435b8663192131ee2638c7a9f4704940938c2e9f4305a4064815a9f3f28645104f9d91b6114c46e4f9b931634f44c64f99931612cc4c64f73849a3dca7cbc58117ca15da7cac92908ee24aa7c9c3db0d6d391635a817d1c893e4651b8a4c9f1f05f47c6c0df02ad3e2e0d08e929ed31adc7bf8f689f131afc25d8581184a3a2a7c3c1771a313e1635f8ceb186a12ec7454f839ca62f4472a4f818cb2198436a4f659eca1afa635cc6b1eff1d2c6df4f7d95663dee5648ada9ef3131c3378e8a98e731cc6194f7795fa0a6c57f4f759de23bbc6a58ef3197a352477b4f7384961b4a6cbc1691b2d3dc626084a90bc63aa27b7c1770d693db6485891e9ed7119472b4f699cae39640b78c5719e13d967b287591ed13d9e1878f669ed31afc18d867719a13d9e33185110ea6144a7b2c6bf063619dc7444d0986463422629cceb186a12b46294f63869e15a27b0c30d0a223cec5eb874107193d7e6d18c071ca13d760ab870902b93d6e18785111eb32f646df4f579c7e1d1c71c4c098d6e0f546bc8c090d7a395462b8d689eab19747a9c4b11ea3143c5e985169abb1b0466f8cdd069e35727a7c30d07520e327a6ccdd186a12ac74b4f4b8d8a19742ec8f2c9e931ad41d383551c813d1e36084b10d1e36927a2c28104e13d0e2de831106a2) (ReplayFast.packedGroup 6 0x29248894e4f8396393a8a5d04d159135563318d54a2931b143128e5098db1b140cb8c6ca28f100489051459c2e450e76f8df49837306c36384bf208216042e18d8497eb2fd4618513f8d8a065c89f514182ee42047ae513f857639da829c37309f2414a89ecc671c5a1adc7ba907320fd44ee494814b125544e60a689031256242c82e4c2982ee034c0b4806105ae058a60dcc1b185241026bdc6c7097e41046148d7aa26f15ec3b285789d5330c482c8ea89cdb39b4369513598ce1ad441f9013195d32de65b8c67902a205c633806d0d6944ce486891f21fd44c619185d10a4944be85d89e69b971b042de83511b9544b615d820b1a421c4c75a512b8ab63482894c4eb09e230c2893c6c50cba3942892c7271b8532de65b8cb520262102891c6c10b5e35d2799c4ef1e6544863af8654a23f19c42ec8654a23b42c423e90c0a2370d2c6e451199a861d6c74d511786420dcc79a5115998624cc4a24b97972e30ca889d02d155d443e2d8910ea22302a4743510f86a215a2763c0b71d8d330e77d8cc29beb3bec6fa4cc59df63312780cefb1e01321e77d8c8699773bec65d4e11850e3842804cabb0d8e32a456490091e462abc8188aa71b362b6a886c4f70d85442e0ba8156a213338464a4c4f8572313a881c2d722052e1e5c28b871bd1441e05c824899130c4435b4f7d9f1a1af2785c9cd13d2378c7828a111e16288c7878a371e2e293478e90971efa40c26f1c9e91bc5391635a80391c8943265d88baf0d720c8c8645047a08e32246195105a0361aea881d00f0de63e32880c8db08ca23727cacf950d7543fe49a89031dc541de7c190771ca943f627c83211d3143ee3638e9d0ece3a9287cc5cb21f13f2656b8ad91b362a9c76b503d95a22b4c31c903c98bf27bc4f88c5f1f9143e63618fe9186213bc73c4ead9d5a1ce472a50f7889243cc7e150f59d0e3b3676686baa1e72edc5dd8f4ca1e31b0c2d78d66a093412436050ef8896113c67150ed9f860f6c63e50eb86ae38f2874d0b11bfa057a824d04919bd3f8636085851fc1439e79384bf1d45359e36185c71acd439635186c2a1c742e43378cf698df42cc7a086b918de43860708d68a1bf01445fe4e4f8d7e393c3748c609b5727bc6d589f0a1bb1a8c3614c6f86fe31ba7b7cf6f1eb9436e363829719ed33e635c817501be33e286cc3b9077e359277dc9532162254278dcf1b1df63e9c4684efb9df623a27d3c8db11ba232438788c6a07b2b4481e8ad2a17342e47d386bf21af19bc36350d58d8a0f6c2588e490ece368a67bc6c7059633da753c6c51d4e1d5472d50d3822204343694b838aee1d842bc4b7f96fe2e0c73550d1977e421474250cf91ca38b4866c8b51dce1adc47288e71f6e231c7754d6b9ad6056a865c2731e89432635c8ca31b31431e2278d258b1e34926c9c6b708920f5c72a4e0d9c1a364c35a50c59902320a7f0c4af1fc1430e66e8c35097e16026ebcbad1bad42465f390909baf37fc6eb50c182b21bdc0af4c4d8d12313277fceff122e248a5f3c38917ce0e1a85fc129200532ce35a883f18ce32d2815c9ef0a8227c2604cc090d75317662e902a9e33317478c4cc3998632ca634cc6911d13c6e77d88eaa05740ac78d4ca9a0562ad2658ccb11f3232a44eb50bd9962274a85dccb113a132665318c98a1733e9c3638671053e1ae285bc06d06de1ad285ac2cf0d793e9e14c86bf0cfa3e9a859c06d06fa1ad2858c48f0d753ec67d886c6a13316f484c4c95992a1b1a799c3ff1e6542be0b4816f1f26395280ecbb5203942b60b4816f1f26394a7e9c4811fa53dc62758f709e83103c7a04e0f8d8e0b2c7074c7f96d631fa855cdbb0581409627890249d270854749503d84be40f280bd0170d81371616c8dc50d02370a773cef91dcd42a674d85751a85429e6a38da1090e0e2a852c4ff09fa30c2851d0850d461b22850c6631fad427e258865d0a1d42763648dad1c8542661a89098a1370c3428a509989621a3c2b4509794c2326284acf2f0bce390a73dc0371cf5424e33183110a1d42467eb8c34a11f1adc1828fc0a04b0c748124ea18d8e189425f8ea0a11b3f3c61a4dcf8d721afc7ec84c11b9d422e6fe8f5ca11339cc73b8ecd0cca394a843c1291f8d42161078211185d418e35b86c520c63f042048dc0a107418c362508180d201ac6174f179e2e3c6263ccd9b0d8d41be8378c790da541fe6578ca71afa3edc4635075a0ea38743604e0d9c1a0c9435c4bfd8d6a2ff43748d5e9aa32924816d02d14be354283ec63b15a541ee04883af0d69353e35a80391a9d41e61c5873507193f0e2268fc2a0ef302c61a5075947e07c4520507390ae215404890130d6941c66968d650d8d31e64f78c7913e141be4f889ef03a241b670986bea0d727bc39089f098f314bc0e986be9db33b6463c50698da60a140888cec9b1b13bc6c64e898d7e173c1918e88a0971ae406f904a9b7736ec35d4e6f8d8e09440598e6ea0cf0ddc40b8cb5108220fc8098061105632da64ac66f1929419606780d1185d418e1ed865f1b4541867b9809d014236c282fc6b706221244729505d923e24ca803c6b70622401a7bed02b1ef9416e56d8eee9bc7378c7fe4d0b8b9e1ad27f1cfe30d8136466c88d0b0da541662aa855918613a4e0eb818f034a3a4a808c6c50d06404282bc15f0de6)))) (q (q (ReplayFast.packedGroup 6 0x45b451051939bee45b2893c4b1224d464646d88dd1eea31045ff518f928a330a8c6cd7d121a247a846cfb12119462e78e904d1ef73dec818518984ba097c6195187861a14428c2cf2f1d3f374c3624f858d7e33747c28c3519d61d642558e9ea08f2b448238ad29ceb39d43625151825a454273ac68f1e9539fe73f8cc0a1531a3434586d4979f0c641cb8399179d460e36284b10cba1a3c6d150eb9c3e27126e7c6b50d721afc6e783230ba243aa73fce17197d458e253903a98372ecc66e83551ab5303e2c490169b6736cc75851539252454c495511da23a42dc133826b181e1b243618d430d793b6e36384bf1db5303e35186c297ab2f541c24fc98d461b0a65dc6b70622198c6014d938d6e100432f8d92a23b447435186c299b3324c35c8c350632336276dc6371d492f3e66e8ceea23b44743614c5588ea1b52819c6c707ca18e488c511d8d92301c13386bd09da1aec88e86b704d645dc35a8f8700c23d0a670c6b7089a0c2c6df511d8d861a8c88e4d4386ea0db47c386b4a23b09ac13386bd223a1b2436191790d6a1a947c3511d8d86151485b86c30b6244746a186bd216e1b2436185b119c21b14132826104d209ac1338ff50d8e40cc603812900c2430485886bb06a21a3c8aa8c55070e2fac5e78f4aa23b1afc27b8ef2a06740cc67086c504d6099c132826904c23fd43638d430d7a42dc36486c30b62447461486bb06a21a3c8aa8387179e42645f68f4a981b231c60686b89a871b0c8bc86b4a19f2f3c1c54c0d9dd230325eecbdd186145961a891649b9f373c35f4c0d9afa305c83f4df793b61afc4e789e31bed34567a48c34a2931b14257914899a33f848244c1d983a33425ffc45308ae30d280ecdb7203a0c6471fc7471c7d373e6d98dcea19724a44994ce199c21a8c3614dcf8d7e1ae419185d11b4e373a71ac48d090e1b5283cd079071a0c4c71a518182ca05c40af4ce18d92338409486bc99c31b243618c0704d6099c35e8ce10d8613b42de91810d86301c133826b219642c486091790d69432e134826504c2099c35f8e030d720a3413590cb0d922ffc6de86c309da193c350869f0b7a42dc73c8c070d7a1aec1a88d1522ea42e4606826704d6098460386bd120624f436190671df23c6c656916b04d2099435f8e030d72231c46890cf22d2244477f8c87204225246628cb1051a432c4ed86c917fe36f4276864f0d421a7c2de90b71cf21aec1a88d15157645d448b8a55162a42e45158e1d22f21ad442090c100d61bdc030816b02ca20ac7a1838722aa41bc36988b5061a3c2404c885520fe44cc4a28cc3217a279c7fe91671e1a3c3c6a1868f22e611a455380a901ce24ac78b8ccb11b6285c76d8cbb1446273c65f8a3713c6330452689f91db2425c8b6904d14422b245198f231aa23f22606d17918aa1ad460690c100d61bdc030816b02ca0e1c8aa86d3061a303c5f58c351836350a670cf8722f21ad260dcc1b19c233526a1c6b501323b2c3648dbd0b7a350c8b181db199639fc8c186c70d9202a47428c63027a42a475c8da1057639d431c8cde9a87405c66f856d1a85460e0db8e469a2b1b246de85bd050e0b2c35f86bb1d720d4415d918118e23d740ac90b11a29460685b8ef2a22f13b4208911697932f241c2517f8c5e18d436a4bff980e2ffc35e517d86e60c1c1c34bff8d8613b42de86c904ca09ac13390b90252339c8968eb51b7645e42a286bb0d6a0d447c390c100c2405c85b90b11cf20e1c327856d061a2ffc6ae4cd18d7e334439e8e8a9c2305940b9815e9e6b0c7c79a4d1585121ae414386bf02ee0b2c35a8cd50ba20c8c68a8da50a0638427d6c63718693bce36185450b8e39e27e4cab11f923efc6fc8ef51de6352c6a48fac9f931b1c55d8ac51f9145ee7798d48a2f31d7c8bbc5b10a8a45c28bac6c905660b1475c51739b761a3c743517186da45be2e58e78a27b453489e4f0ba2b2456c7855009a2b6402283fd14d18ce41fa800d14d18ce4002818d15b206137ae8a68c6722b23bec6f54c97a2b245346338efb1c4638847bb8ffb1f3232747768c969bdf45648a68c671df637ba65fd159197d37c68a68c671df637c2769cc67229a3b4a786d1591e19354e8ac8d5298b7319c62d4edba29a319c76d4cbb98ce453465d4ee998ce3ba2817cc67229a40ba653cc67229a329a657cc67195d32d66338cb49afb45346be4efda29a3bf2655d14d195623fc48a4d4ba2b6352a6a4d15b1a9145b68ac8a0ea2d7453447e5169a29a23ea8b3d159142145962de8f469d631afc2e8831f1d31315662a8eb0a2c707746904c1f97ae337461a8c1f1d2d3ad63648eb50e26390a606c6c707ca303488c4bfb8d8e0f943139118980f1a943614ed1804a3b4287ac0511c8d35e60548e849d633ac46bc8dbb21e92ffe3638bff1b92301c5fd91189fe717447ec4d438d8e0f945ff8d43180e37225ffcbff181a350a823d04718823fca770cee11985458632f9120a2bf0c3c61a515d8962448a835c9d920d6276a8add15b0d8e2cac34d8b2ca2b72cac85a8b2ca2b32814361855b140d32b68a688fd195938564928e14a2af0d2c725ce4b22ab0e2c39b838ea2a7053435e4c058826033435c4e4b9c963014758515181523c928a7c6c10a8a16c4748514d91e240cc4795021922e248c81051258d92449475b5113958a) (ReplayFast.packedGroup 6 0x37d28f8cd8323e1466e8428e749aaf1ad40458d56a2ff45fc5694bf18d8a3d1c3638c351e4e32345f891189e8f1b1c31383e32231473e6d08e8d1a8d36466d08f27069a45528f9d1f30d4a1b0a89eccdd1d9143d636391191d461a6c6ea502fa05e37d28ced19d15a141ee35a907b21e943766f48b8b1cc1338e4998ee09b3b2b44569863515a6359486c862f1b3944ce48b9132a14728ac5194cc39a0a33ba80ec6b5176e4072864c3e721913b4e7698cc2a3e71adc8f990a30d7a338c0ba81690192365c67890dd0d85338e36486a30d85437635a90b321992f3e362865d0962368a866c6c30b5e32b62e591dca147428c8f986bd02ea1adc0648129195a42dc16c8156995b24f445a8cb91e3632b48b5882b196e43348b489111dfe321c35b91f30d7a40844a48cc51962245c09481750b7a032455d86c71c3a2b8c5e786c314aa45e486e90f123ba210458a86bf13b60b6434f829d050a35a4708815f00d201ac35d8903216205ac1a88ce31216455489e891f061a36448e7894523a242146618b7322ea42f483789e714563c1c4fe91671e1a3c3c73a8a171e8e288c553919a979f45e435a50a3a1ba1b228cdca37233539d615d8ccb1d6934be7938ea29b0b36147514ba7a10a390a7bcc5c71ef136ce35f84c71b6545b61b883731861364665b90cd22d222d435b9133126641fc6c88857013221527fec6bf199230cc0cd8d06a357075c7214e3f8d6a36dc71f8db8a3e747cc35186c2a3e71b1c8f985eb0bd21b0c2d791df23561ad435b81690d923ff416c86c89ffb42fc35e4c6f8a5a0c6c2924c55925224ac6e38c54a3571aec49e88b519723c6c656916b105632dc866916912223bfc64386b9118e3bac2de86c723e617ac2f491df108246ac4868e151292331465886c30d3e1b2416c8a5518de176455386c51e5e2c545158abb1c3a1adc57183510d7a04a48f49175216e01ac87891dd13b6245c8998945198642f44f38f051ffa459c7868f0f1e2e338c78e903115b62b248269097149a28dc5118a25142e45b415d91e11b323ae413e827b019e2e9c4e29181139a41bc6974d998bb21b1415d8ccb212931be8bc86b4a3e71adc8f981690d9231bc16c90bf0d7931be36486b721721ad435e81290d721b1c36185af09da172c8b191dd23be0b648598c6f07ce3d746cc9118a3e71aec49e88b519723c6c8b5882b196e43348b489110d72231c7759179108246ac4868e151292331485c86b714561b0c52a86c70d6a1b2458a8cad1dfe321c65886bd05b247a485b90f10b7a47748f986c905b247a4034806b216e1a7c350893d0d76276c65c8f1b195a45ac4888eff190e243470a8949198a32c435f8e1f1e12170c58a86c915761b1c70e8ae31cea428c13e89172266251466190bd13ce3ff48b38f0d1e1e2f3c5538f171206478c4158b1515761b1c70e8ae323ca285c5118a37149a425c804904d205a2b245248f23146640c45108adb22da2b446fb903304ba18dc8f551e395a63c748188adb1592413484b8a4d146e288c8f18a16a3e7271485d85c30d7e01a4035869f0d422aec70e8ae306a239d48518bcf154e245c8998945198647cc5538ecb0d6a1b248f4806b216e05dc0948b1515761b1c70e90b915c619945d1827b0dfe4484602918102be42c48aa8f0b22ea1ad436486c705763ad48ea8eb9199607840ed8ba71d0a1b4c6318137027a2e5404c91191d7a391c12e903e9e17285c7858ad115a6436431791eca3e7478450b8ce31e153dee78e8f7aa3e344a48b18c30a3df421475a4ce395a22b4c317863519c6121c86c9154a3db18d467151e18d920aec75a91e11d0d47ae6fa91911bca40ba5e7c3510b7a1b1c84c90a70ade15b47514c0b8b123a5a6becd7d1dc936666fe8d991d5e302c5e74c1b9772306a63aca1718e947a60bb81291eb9479e481902ea3cb16c43648351214e1b1413e90a323c70aec7028eb523c302a466551df8d86172c7f491dc9fe71afc27b8ff2a3bb1b0c3af8e78a3b70d5c69f4ff38d7e131c7f95179a2f21b0a8ecd0cd22d13e864fd916c996732cc65b8fa110553f6635f85cf1fb144e66be8c4522723dd28ebc857012e21528eac6c51cee1bfc7394ed180d63b426d2cdbb0576369273ac6c50cba0d442de86c509621a3c84c8e510c4236848aa838d090e0c347158e74a3a7310c62f51d18252450405a91c8a39f1b1473a8bed2131473632e91cb8bb244828ded1bd1be9447e32e911ea39301a403590810152434260ec6c7097a307475151c798c63a6a8e2c82b116a1adc35a883f202641fa8e1c6c70c4a12f47515151818e454263acc75205946ee48b893321fe46ec68951c184ba39da76fcdf51dbe46fe494892b1a2605340a58e18995332a456451bd9a923b7a89ec0c902fa43047ae90b100da0e1a8d5c82b116a46ac6be8c45227946ee7d58d7ca37318b47f250cfa19e0e1a8dbccb3196e365c41551b59b5e31c28d9c9e3234d30766138c1ca363027c83051af929233128d6c8e522d146ae41588b50d6e35f483f8f9d1bc946a670d88dca34f27e48b651a5991e3c9a8cfc933233d468e7758d7ca3431404361519f93c6251466189cca33b4624569519b949a3c5c84b918a997f35f44864d499afa3b8a815c9ef13e240ac29e86d49c4f389c6a45145a28a32fa8ccc9cf13c5465e519919593f2)) (q (ReplayFast.packedGroup 6 0x1452719ce331c0547de36283db0cbe308a680c6c9057608146804e6f8d8e0b2c1028e6ea15f197c8574c71a0ca31c2818d0291ad148d651c8f151e2e3c7491a90309d6f08fc6414b71a16205a46014cc1a05a330452550098d9240246e14db3880248628c3d0d922fd41fe0bf8039021149069208516981b32dc6065001a00241fc35b50b5a16a1a6c3634e7b8d6a0db42e58d3ea41f2fbc7934c6998d2236c78d8cb9116a22cc38688dc9c03380436051eda3da1ada909c3731902383427f83031942104435c80390d7e171c9095139a2721b02769ced3194f329c9074b6f96de39ea6afcca71abd3d6e7ad86b69e1716bc7854bb19762461a5d4cba91b6540561058f2f040a40546aa5239a4721b126c3cd870d71451e33b9146a077177481d4e5f8cde397a656ccad0d85486e069921a9d3f084c74f4b95834e2e52605cc0b0d81303e60786c0a0932eec82451638a8e458a8aed15d0d812db65b68b709a9b1b246a68eb69b3f07646cf4c7398e628fa917d22f23ed379e6f391d8a49304a48c0524796f22dd47ba52458802376283cc38b216241e2792cf25185d448e89186c097bb3ce47a551a3988638da606cc0d23452e5e7058b81172d452632f914897f32fe45ee5243a162120c0ae4d638b1a17146b151878d6e37fc331918698e7290483a8c7298a715c42b98e3aa1cf2eec5db86c70ce2439a8d8c6b51b6e30d41aa8e3a9adf35bc3635061a0c246c404d8db09f831adc2448fc0a30f0f448034ceb99d613948c38c52a4831cdc289523f821a046c63e523d82ee3e8c0ab4db38d7e19bc6d94b819c162e04641523b8e0e39aa86bcf2f0416081486b8ff8a3ef47dc8ec4bbf977e42047c74d9f809e367a91cc3db0d06396a91bc6c71c52067486d523595b62b2482690972467428c52752319b761a0c75a522fa35a38b48ec51a3918e1ae435b88b31c5a468a916ca41147e121424590f8a4570b643518e429adf17ac3388d6ea1f316442cb86d4a433176490c4bad975a2ea45d590f90d8540ee254903aa45316d47a751318cf244c2913ce1d14314896363867921f5357e907918ea08b41146af5223831e3e2a910cd3d0326368c33386c4a2234444362521fa1720a1c1478e9d07ce1ae2680cd010d9138c635c828f007238c272fc6bf21723204726871f1cbd3516258865d1a8948768588169070d486e0648c050d724866338912099e336bc7ae813319e139ee8148e7aa3ef3be435c88c911a247da678c16919e1485e1a885b10715485635f85c709ee484e2638e98a4231b0c36085b10a8a453c2b691dca2c3315c8b04cad86da32b2893d1270d89483e65b8ef911a246b489951ff8622199c2124fbd9a0a15f26fbc5bd1bed426e296909aa05f245c817517fa2fe2b425e7cf2f040a2f3a76ac6c10aa23b527bac8db11ba3dd435b8e2d0d723ef48ff4d87821e00c46c34f318d8e3cc46ca520d84f23fda86ad0d50d8934061658d00a41716f418883849b7f0c446df51f199a647c27d7cc911f5e33b2904c19d0491480e362865f0bb2480a903cd531e1d481634a8fe49937326c08452038d8a0f5c3138dcc9c0338045f452018d4a1b0a718c17f1c6134e65f19136a3db161c8f650d58d1e43528a4c6c51e4e396c8a48d38a1ab1b1433390d4a3ff045c61951ed8b06337418791eca3fb04543695197a05a465c52451399aba337489c51fb88ba38228fcc6bd02fe3af28fbcde723eb32148d651ed9b1e36fa83ed07d15a140fe1ab85769c031d8c2a88c651b1a38028d2c6210c464692794c68f1e51318674a84c718c1391e0f181df1c853af635e82cb017237a2883c2cb220d409e35e82cb204d4176485905d231d2e5613c8e029bcf3b9c8d68de722d1437e35a808921bd3a164998cc4a3c742ec8f14dcb8ec2372a623c9fd22cd40ae8158c4720dd3c2e858816906a245f25d1c13300d23d7274fcf2f1d3d36ae62f8c411b55461689291851d6d3a7e1028e9ea3d71afc4ed8e1f2365342e36180611a1535d636185b11a863bca684c6bf0ba234227a8c9171da5303e1a78c0e97d32fa47a88d74a03b2ed480e4c9994923262819d0bd13cd474e8e98daa9b3f04bc6cf4f638b123d8a605c34d181537de1a685890ad1342e8598d0a9e5330c47948f2387a6368a685cd0b1cf132f665e8ef6a1970f9475251bba376432a804c7291c85479665a8eeaa3c7279c6fac9fd22d533065158cc09cfb014c73e4cd18d1e3342806c0c9201932c68bc8840a1a327147d050ff805e39a270bca3914993e866f991a71f42384c4ed8e1699b704bc66d51238b5e448c89cc7451d2d336e35e817f19b546ee48b86bd237644e487f504997722ecc82451a9a352236a889d11315ad33c68328cf097ff236c5ff88dc96e32dcc5b890d09e6b139c1b58f349e033c046584c87990e32c2781cf011e053c366438f02997b352c65e5167a2ce3c326bfd167144945ae8b38a2298d331a48b54f1b9e3645aa662c94b198945a64739168a3c3478436251d1a3a23e1a60fcc1f0d8142268ea90889ceb39d43644c1d983a1afa7f8d0a51fe145c68b886c29a8742cc6a14c29825230a2896d12d0d9143ce5de90f2a2130b2c88450378b8e1afc76585cb206e35fa87ed0fd0d7d375e5d48dd6a2a308448a85177a2ee1b0a8b2d1650d81446688c86c69da3034476851e7a3ce) (q (ReplayFast.packedGroup 6 0x38646f24def9bde37ac56c4be397c63c9a86fc6b500c205dc86f4c2d985a351a6abc6b500c2355a871d0e31fb948ee35c8297017230940bf803924753c5678a86c8979b2f3474c4df786222f9a82ad0550d8d3d7e7af8be899a7334c6fb5235a1660dd40ab4f3f83f631461498c509ed30c3c7b44c258d7200e414b8c249f631ad47d88f3f1869436e363819f21b549ee2e1927a9bb317646ec4c4b8c42312a763c683201132ce78d8c6919723be44638cb3116534ce01c8d32a3b7476c35a4fa39f463b1c6174fe79fce0e326f1d0b108fe05727cad0b50d2e35327bdc2db197930165de9104a0971ae401c904a98fb1adc32f8c7c96fb2df435286c29e2b084c93950eb93b61afc7828f0921d642ea5bec6bd0d9242c40948b7d01a60b5c8604b7d8d921af48bc86c10d8605dc09490b105b24a1c8f48ba321821ae45be8f1520ca033c60286711b32448433291cd0d8a064c36486c5210a47826b5c0d31ad53f6635f84f71fb144ce35c88c71c5a3faa917d021235d49e635c80c924f1360632e84a91b01471635186c899cf40a48854c0d981a3b8a8dbd2790d713c1e5f38f26a347468c63950fd8d7e131c33c90fca1f343e451f5043898e410a627c16b05a609fc6274f059e0a3c1c83589e69c7338e435a5131898e44c2775ccb71dd539768338e969d0f34f474350679a7a45ca612c6b90172309292ec6c5095a189472851bba376463a84dd09b0a5a0c3492e4c19a0b249d2676d0b9190233b27ecc6bf1fb219dc60c8e889fd723448d64e519ca21b126ebc4ff1bad34d635c84931a694a1e094900ca10f081484350a186224282753c6c905b21b1c35d8f150d6e1b242448ea7040a3f6c3624ea78d8e4a0435e509189da1adc33190909e2b1b0c3648f150ab6075c75386c7250e1b2410b92810d793a9e84086b50b6a32b278ad2870d921b1c78a821525021af278acf151d4e36ec7f590671df24a1c72e86c9236e32ac481890f1dfe1aec85b8abd0d8e24f435e891705964a046738f2f042e45046d786b5107e20ac80985cb22f2316c8e28a19245e3b8c8999021231e46bc85e8f011ef629545718aa50d8a2c547ca8fb92286273c6f189e922d63c146a99235144247ac33b918517824a0c93a4f7ba04a1ad47978f7b24ce1b127bdcdb71cf60d549148c34a4cf16d432e8cad24ce308a5e0c6c50cba2f0278ac6c902521af2753d2870d8e3a9c8045233896e12947544ea78d9204a435e4feba50e1b24363820525021af2935c5b11de54a1e16c86c89cbb1b2416c86c90d8e397410292810d79397636190671df23974364855b14aa46dc6558903121e3bfc49e89c51e1a1aec85b8abd0d8e2c5436286bd122e04a4940900919ce3cbc10b82151b7636bc8a0869f0d42168c41586b5107e404c8128c5b238a48bc8998ee32042463c8d790bd139a378c4f48f0522ce4a1c50c916b20b21ad4362865d09da16d47b08ae3154a10341e9912124d63fac6d18ea70cee344c8a19193144228e49198f15212e3c648268f7b15a23ee4802863d1b6e0d2c79c838d1a7e121c2818be51f694a1e5e783d318c94a1649189369cbb1b0c85b85b509da39e436486c71cba085c10a90810b961ad272ec6c90d8e0b6494086bc9b7f198c6df51c58d7a081436282131e5e20fc41591c520023034200865f116602e40ba80c91d7a44846828e5d087638f2941c559194546ce35f89d91c2646ca940c6c9025249ca93fc6c32166151487850918b6a0c4465d8f5b212149f646d88dd08aa116436a51a58d8e17643388e9a9d6f08f475b4c2d985a0ec48d2527b8b5a477293cc0af0216382a5cbc6a50d852e2e018810f02112e0635e80b91702409c75e8b8b172d49de35286c2a4eb1b0c2da8d669ca7394c35b4e8b9f2e30d25e6cbcd1d1546ae3648e5b1b9a36ec8d586c0a07f156481f52738d920b2c6a65261a4c21b1a938cbfb0d7147666188d8d23b149be51f81eb148149b67068c630872412a869c29d18a148fe91f90d30da6047c63e526b8cd6195c8904e5d9c1a42e421e8c829ca339443a68e5ca4d30f6c212526787a64162932c6651e593d5e7ab86b4a4c71b141d383a91fca1a247a550c5a17243125c2ce29170a3af287cd0f9148149863388bfaa27744ec70c8d12a4bf1b1c86583e5244a39da67fc5bd19fd44ae33383db200d45de36191770b6a1b048959170988b04643694ed384ea0a3c1384ee184ea44741384e538622394a6f3d00112063b8c65b8de722661aec7708ed322a6344c6228f74a3f733d48fd4e05857638140cb86290469343e27f8ca09c37237446d89291256454c23c8e1aa3131b1415d91892382343c0558c32a3831b140ca91c0a4bb1d542885257a2a6495a92dca2123a6469a7e8c0d703563f4292cd0b50d2e4492905cf4309120d443a4920a9fb71adc1888fdaa4af344c35e8c3f227630ca8afc6b722be3dfa865c6392195495636185af23bd494e09486bca2c717a48b14d178d9242d475c81290d7946de78d8c6919723be446391b711652dbe033802316dd382e35c8e0b0dd6345a731cdff1b0644825c6c6c905921b2416a81291d712e265c48b8d1cc52dfe35c829501722dfa928c4070802315c88586b8a49f1b1c33791c29eff1adc2008fc31efd493671b8c3f18e52e5e5cb80b11865492e0988d78a3b3416481d4e038eaa) (ReplayFast.packedGroup 6 0x453477d8ffb1eee32747cc8e211c463bb45728d6d160237b457a4d6d9ada2c328add15b162e34ac592515ba2b62cbc6638b431a462ce2834d0690d7143165de90c4982b4a9c60a506d89e641b2724ce490d892ee65dc86baa237446c3604f239e461aea8bfc48922fd3b0676086b49ce739cc3624ee79dce4002925c0cf24952dae5b58b6e9f373e6c9664ee7996e3b9a6dfcdbf0d6d37063378ff89eb3198c7ac4c1d979a307461a52cb978614928d6cc0113b5316e62d91ac991f354c78850db8d8e085486d52a984fa4aa2907ce3708b6483a8d9c9c52365326e64d8c349c9312bc31f8e48a42b485435f506d8b8e13042924f3f858e060c79f4f71a0b23dc46184c9b8d6e0c3c7b5523780721af40bf86c7246e336e35e80b919b548de91b86bd0d8e30bc05c82cb052e031c0968c9a985f1b1c71490db185d395e7ca903e97b32f6472b5111a2221b1286cc2c921a5461e8c383bb21b1379e5bb8de69fa300cc7e8507da0fa41b464792caa36727348d94c9f82a2327c1614ed58d8a3b5436084b10d1e16bc32e8dc118ca3d7a8facef911a247d477492c125654b3e88a8ee923ae35fe5bb91bea0d714147284d918d1e36448934f059e0a41ac6bf4b7790ae0f0c42a52cd93b21afc81992cc980b24ac602892896eb2dd45bb8c5ea59b384c6fa51f5a3ea32da965cad115a641f4802863d1f994b2684b918b962a462a625c6690cae312a7bccf790d7d4b1e960891ea58b3cbc2f08d4ca2370d242a590169937437464d51059cb6441488d9076977311dc1ea8dc8a31341cc8eb91889afb35f494b4c1998321b0a945c8d125152ed65da8bb91e594b0e35286c2a557245c9554c018d8e131c3378ea318023252960cee7190a32fa95fc20b1dc14abe8808fb5255a3edc35b88b31dce4aba95ed2912529452636285d922914aee6d08fe6a57332d465b883f1b3e20aa95bd2951cb54ad635286c2a55b32fc95652b3923e454a662d1a71afd3ca636284b11e5147be36482bb23dd4ab648b891f255a3312907d20f1c6d3b6636081f7009e3aaa7cdd0331f35454e88a9153252d3c8e48b8f230d794a6e4e6929a988b28fc52091a303de07ac62252ab997e4aaa5e3ccbf1af9483e22e90f89a5f1b1c7cb8d2e97c72f8c9074bcb97962f1c72b4d038d6e0f6c6814e7f9cfe3b6294dcbc125354ac61ea8eac9e47240c7b68f22a55f245c48f86bd1d0a33148a992ad92063522791d29722a64452729c6b707b6394a632c6c50d1e15446328dc11e4545fe1ed91fea22308448884e818d82065c15d8e809d571b040cb82bb1d55379e4208cb51206242c48f86bb0d6a379c67191d7237d3e9e46386b9245e3ba47d34ec1a45e231c35c883f1056404c7748ec0a51f4a3c55750d9a1b241c41e0917ea2d74a9c6b34f9b9bea3e6c8b552ab923e4a5a635c30f18d54aa60cb81b4a54f156c36152158cde4852769c20b1da54a961de834b07094a8e35186c2a5274a4c35f52a18b6e39e294fcee31a9241cc8d44ec79b763b1a760c6b5107e3b047d3506d95a218f45694c5f98be41b294ecc4720d6459a899ccb7226622d2917c8c7245d4a6e6fa916b20d741ac4f14cff96de30ba6c6cd8d19fe30c294cc5b522e13e9e65f8c171dcd3eb616b820b04e1471609491c498db3b341ed86c5057631b2729c6b70cce394a752c6c71d4a432c7d64cb7996e46b48b48fa71dd54a5e481918f122e352294acdbb0d06370a907d0b52522483c2bc4be397c64a42949c5c71f114a4685a82cb1d453ffe16282c91ffd4a3e816924d14912e4e35c803902fa2e4a946c6b5107e404c774528ba35a321465a52899a9232147714f93a1623e4c6e4504b8d7205f48254fb59ea240825f2c6c905ae4a027edc4891fb5499e7758d489bd334141ab86b50d7a05dc0948de89ce739c438c8e72996b32d48d691691f4e4792917d10111a245a489988b523c9372e6e586c0a2cb0c246e04dcb89621a3c6e591649dfb3bf49174e6b9dca3d4477f90211cd53ec67d886b898b7440462d516b93fe45aa6bfc9ff1afd459e4ff91669e0b27f46bf50bda17a3c125e0d0bd13d142ee85d8f04998b24d4662518f926a463a634cc69121d46166348910995731a46554f1b9e36243a7a8cf1b12213b9678d8caaa00340047724ee3a0023b8a773d001121932de65b8ee69df332dc77c4cb5996a3b9a7eec6671fb943165dc90c4a46748cc6184b8197021ae27d1d0651f453b4e0d38ed2994f329c7a84c818ce2320293dd27b0d8534ce69986b897531a7c36151cb8cde472a935d26b0d85492e108924a9a2f1a5c68b50cba1961b1a5b7c1a916dd313e0fa8c4ea07f172c81f516389d6458a5d5cbab17512ec65d78bb0980b2ed460251eb861e142c28491389fbb0f6c79384b10d1e180281dc4e90aaa40ea6f5ccd51ab943167e183d50849321e35186c296ff23448a991ac9d131afc33b8e88a45f3bfc9174d6b82d235aa659ccb3127a2dfc4888c87204246ba735d1af190d48be9178c86a27719dc6e95101996a3be28a9d153248e440489d50899a0a0ebc73d4b899e362dfe65589111dfd3df61f38f7d0d71418683086b90d7a060405c8b7f171236c2756cead0d6d32268ea8c8921112f265e38bc89903320485c86b91cd61c1c8624f89979a3e22822cc8b1d964112869c18303f6434a70cd07323ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4a436186c1170a1b141028d949db304a40ba86c120ae365c06e8ccb1db247ba8b0c66f0bb2458416c90569b2b0b643519272970b197c1ed8c730d7a04a40ba86c7204e0b2c36186c105b21a8c82b92731b2e4b1407080dd040a2e146658ebf1bc637148568f8323ee406c1c18f929b2f036409890569a330b6463986b502fa018468c8c730d6a365c35b8d9519ce3cc4361854516d616bc2768f55154e21044598cb5196624f48808f5100c205f44819021235e271485d90d50cc6242c70e8a2b01be038406c80dd15c61a8c34f86a10d7a245c09490bf1e7a437c7de891f1bc605b450b8f5923da354c8918f0f0956344c88a89cd25363e4478c8eb318e61ad46cb86b70cc636543618ce70d421a7c030817d0252378c8f690bf21aa16bc8b185450b8e370486b8ec90bd633546ae901721e22f6c5b84eb393b6278c75990b521a6295484b8c75234e317c83780af02923992759c0e101be1ad401c817d00c23acc55d8cd714aa425a68ccd190d793d5634785d909623d547b18fdc98eb1b147de8c751e3d2dae5b58c730d6a01840be8d190d792dae63986b51b2e1adc33186b518e63cc45b586c30d4603646ec86c50d7a3ef450b90bf02da365c35b806102fa04a46f18841116632d4481890b122e247c79e8f3f15762a9c52a80df15c60384350869f127a44047a89021235e36542a28cb31c3a28ac5ec8d4f18e61ad46cb86b700c205f435e81291bc642fc7988b6b01b2037c07086c30ebe1a8434f8d9519ce19bc32a8f2f0bd6366467f90b519aa19bc26385c70ebe1a8434f854521e247b4891911b0a0a4b2c8f84d4f93b643ac6a98f0f1e2e353c85a90d31ae63c747788cbd22f63bbc56d914b212e3e447cd91151e4624a449591e506a216c46df847921ee23226a7cc730d6a365c35b806102fa04a46f190bf1e623654361854523da01c46a74cff8a8a33fc6da4cd795c61ad48a58f211de232f48bd8eef15b62b44569825d04be335c822918b0c0e19527decd9f2335353e35a817d1a9e2ff47658fbc99ff42c48f64f3f9bb21b1463980d91e622f6435a8061052e3cfc10286bd19b604a485f8f3d19fe05b40cf8f73220d3ace07080df1d66391430686549bb33cc435a8c7316d6036406f80e10d861d7c350869f0d46365c0308d950a8a339c35b83db0d1e197c6ec85d90cd233d435e915d1b3e466c6e686050c0e3912759c60f0c22391267ac6b71c12121467a8e5499cf0b646398f310d6a018436386bd19b604a486d8ce6a5630aec66590089e630b64798518b8c1a180c55d8ad323153cc663986b500c205f479880df1a321af2798cc730d6a01840be8f310d7e4ac43378c730d6a365c35b8eb318e6038435f92b10cde365435a8d970d6e05f403090871b7a1b0c90a85c719ee378c331916321e21a7c3508bc323da2f7c7314eb38d8a17648b086c29e63346435e4bdf97be33ba67bc1290d79421e63980e10d7e4ac46ca86b51b2e01840be86b7210e04a435e50879bc6496433186c30a8a1a7c35091ed1b694ac695886a30d854ac636392b10d8a081435f8d9518e61ad46cb86b702fa018435e8cdb210e04a46b490e1217e3cf405c82cb19ca381c81480dd02da437466a8b9b0d8633dc8718f311d66374427b85c7052a03d407d8db120c230fc7b98c8b174239a47128663181e2dc47c252b198e61ad4030817d2562346435e52b18d6a1b1c66d8c730d6a4ac463980dd0d8e38a481480e10d6a365c35b865f1b2a1a3c1ed817d216205b40b381551f061af48fc902701720b2c9408ce500a23ae45cd8ba518ee089c5cc8e492156406c64f52b1a17e1af28fdcef11aa247ea5ecc6b500c207e40468d4e97a72f4c5ec4d9598e61af435a86c300c2365495886c50d6a31cc6cb80e11c1d36563538d689c1f1adc32f83db200d3da65158abd146631a484b914b1e423ee47df4eb381ee03e475952b18d861a8c3618c730d6a018495886bd0d4e35a2958c6b50d82036406e82d919961af46cf91ee9c8b160489b8ecb1c89421e15d86bd19b6421c0eb9030a45b1adc87c922d256211847b4528f8cc63dfa8fdcca923f53ee655e86c715b62b745688ad31f722b1412b928e9e3f2a9c78f4c3f8d8e0b2c61f8db11c1e365485c8e95179940e682c903898e71a943614e459a0a3912642cc851fd545a655386c5146631a484b916922962abc7908d511de2290465e859920b745ec81e905a988b311461f8c729f7f3bc47df502da2f632f292dccb5190a316a77fd29b139a3c4c4f18f171e3a3bc465e917b1dde2b6c8a590971f223bfc5208a330b32496a78fcaaf22d14b267878f911e2e4b22767cef123f72b6c7dfcfbf197947b635b91ed07aa47ec7564fbf9dde45ea8b4caa70d8a45a47df8eef22f632f4767904d9e4241346968abaa3fb2abc8b44e1393b21afc7098f0898e728fc5208c7303de07ac8fe52b18d6e38dc90792b09daf3b5c56c504da09a3c7a8b4d04d159531a651c8a4e9e2728dc7894eff946e293a772cee51dfd32ae6558efe9de32c547784ef5962a3bd28bdcb1522f5325e64b8c69197223447759169121638548d7912f1bea28dc5269097209a2b2448f9115139a278c8d38a21146629248168aaf158a2b746fc8e2719563bfc78190bb1aa63c3c78b8f211d9e3bdc6a58b469def3bdc8ad82db15c5456e8ad915918ce) (ReplayFast.packedGroup 6 0x350c858816b1e86240c90b88b51e363efc65b8f0d204246bc85d912f1aa630ac80690b10d820d4436185b50192350c86781750d7e081414b80b9059615145c590dd19aa36c47488c4319b930ae3638abb230e45e470e86b522824364107917520de28ac68f4f4f9b961aea703c6c1040a0b2c7038deaa253191c6088d3b1869416e50b89db138a273494d905a9c7f1ad436385d924c236dc33880c92216403485b90b11c7e455488f834b068e30d48948f4f203a0f9c2df85bb1856124c6a391189dcf35f47168e1b116a3b9a8ecc65d23b2104490c509f8b7a12c484f8f532306449c9208307184e334a8e0c8b52382462455791911bdd351636385e71801363635b8489062216d468e835122fa363276ac5b50d8a1b0476a83071a89334e258868f07a60f646698c34a3e32ec48f84fad81a609dc88e8faca15342a47484d8d8d6e2ec418886631b193e9e41591331f4e32fc8d4c85710aa41cc1de91a89dc7247c8dd52279456489a947c6b7062242849474fa194423e848d3914323a63b8a634c6b71bfe4242874d0e91e7134567a78d149c070c347b08f3b1c05451635b91452255360635b8dff22553f6e7ed86b69ca71adc18884891ca636046ff4d1d868e3472743c0ed01de3a1c849512ba2561ada71fc6c70bb210dc21a92611c7d33067149272a28b0c447ef8d81068e37fa7b4c6c720120aec5528f689dbb20ac899890b123e44544e689e3234e28846a88edd1d7e451276ecedd1981428e8518c68a3f728ac78952279dfe489c9644eff938a4a6c77f92c89d831ad4809883f1056242c92d8ec09e931ad42e58f48a4e342e414792709e23425c7888c5d1e3a47ea5bad0811f0d30ce35186c29b83198c6e051b99b6e18cc8dc5289905620fc94692889dc306441068ee0a37346e46db52098d7a02e40ba82cb21b936c66d89209186541d65538f131e2e2aec51090749bbb2b445698ddd233a096c0498b74a0b7278c55d86c713b61afc55386c52592416c5688ad3234e097c70b4cb5996a242c415891f222a463c60291029f7f3c6c7724e178c7236aa83aca3320ea385c7df516986aa34fa7cfcabb154e3c1478992c91e2e41d655d86c7147e41d470e8f9f22d1478e8f192c896eb025436952519056494260bc8c70d7220ac35b88b51dd6305a946c82b2519474e42b885520e60ef48e94ed7847608fc738505b954e1b143608a171f3628847898a331e2e31a484b8f1f229635447908a3f148241d4778859f20b632f2889c6c30a8a16c48bc91dd0d6a42cc8f44fb99aa23ee4557902d158a444c76b8b751cfd305e6a48c171f39494635a883f2026303268fcdf5259145166069144a1171ad461a91b106aa42dc8458d1ea53f475c8174f9d905635247ce8ee3253e2eec6f24ebfa3ae2ddc8d14fb995b6366c7dc51039bca3b8a803c3a722a931e66968c78a37b1a8c36151339df244ca639cc730d921a8c3614dbf8d6e12246df4f75a12e3e4451f8a4120ea07b42c98f752379365e35186c8a37b495c8de4ca5843608746524fbfa12e452c7888d511e2e2abc7908ac515ba3efa767d14b15c63b3a652cdaf1949418e3388d54992f2dd48cb4def9bde325a6d9c65f1b653466200911e9dcf3b9c88a4dc385a60ae46e150cd8a8a4332642cc85196d3bbe5718eee98e731cc8bc8d189bf32b6c6fc4b7f922e3ed45bf9284974f0aec5d34c7398e60b648318169250e1af2831cc7320c61adc36086bd0d861a8c16c806500ce05d46cb919b0d8a197c09486f302be03841ed9006a0c731cc83186c10d7a04a488182d91ad23cf40ba8d971d7e1adc06e92510d861d7c6cc8ec3116632e44818f1b02da332c57186a10d3e1a8c50c8a2b127a198c9168dc10caa276c33888c91db204a40ba82d90d6e378c7294ed98d8a2a9c8f78ed91f7a449495c89c5107e0b241628efd2042479483791af1e463c247cd89cd1aa63c4c7c889e31e32469c5108a3319323c7c52a8d5099cf0aec107922aa0c70b648314d018aae156c6805063a0c645e468c5063a0c61b0c3638ce718e61b0435e817521b60b2c6cb905719e2409c6d780e101ba1adc75f8de3199645843628ec707b64b1432f8c231f06396c80d907706963e4a77fca3f20ea3bfa816cdf9205945863608205057648aa831c1290d79444e82391a3222545965528e58a1071adc841916520c5339e68c86bf18e6339c5d586c322c21adc0b486bd05b24a1a8b0cd1918e6198c35e81750252440c35191610d8a0b646cb925500ce49fc032919b0d81495609491030cde438492a8ff90bd6416292ac129220605d43378d6921c2365c06e8ff90bd617a46cc92550d81339e35f84e518e60b643618ce70b5e15146858b85019235a435e4b858d7e1b0c5c28ce70b5e31cc27285451a161a8434f86a305b21b1c68c86b70cc63ea435e81750252440c1658d6921c2365c6f18ebd01ba47b46828d1b1d2a1304958868f07b645745e78d94a5631b1410292b119aa438c6ae8e91175a44845fc8c089f5313947d44ce78d860b643638c730d821af40ba81291b2a415c10280e101921b1435b865d07b6401a816cef520592e165c291791a312e1663986bd02ea04a45c286b701920b6482b4b8598e61af4094910302ea1afc3618b850d46458436282d91db12e1663986bd025205d45c280c905b2415a5c2c6bd0d8e)) (q (ReplayFast.packedGroup 6 0x479c8388e6b255e273494d8df321762f048b392c89de71ad4361836d0b6a30ac2728ef30d813cd635a85d109ca0c1c79a831f0c863f5c8454e9f9f3e1ad43618c2b05b213942da836d1daa3bcc3604ed5857645ac8044f9f8d761ad4361836d245216d461582d90d8a19748b58f9f0d761b0c61584e51daa1ad41b682d91d3e1aec16c86c50d8616d435a836d185645ac763922901923b048748f4a9d83032435d86c31856139476a82d90d6a240c7609013127a1af448b910b23f6247c753918f11924a2274fc6b90cee445c35e92731d3e103460c4f9f8d8e19bc26385d924361af487492bd8d8a17647a58f27257943a68748f48a3f72a9452a86bb0d8630ac2728ed5127a27144158ef905b216d435a836d22d6240c7df8f0d1e363b0470a91af217649ac50c8d53253647ec78b86c515c63e7c8d98a211ed1364636285d91b2141c6838834b20f1424e8a18e1b23cd30ae16c86bb0d8616d43af8c2b0d6e2ec46c684890622198c84990a10d82347472986c520ea304435d8d8d0d8216d435b84890622347472986c505b2081494086bc98231b1c84885a706e616946c18c311822418c35a86b7062216d40be923501ba03640708ccb18063d6c92c8e8aa0c7418c35c50918b6a1adc24483111a3a1d7c85090930cc642446fb8f6118d2193489450758d8616d4656836d0aaa31a2615c6c30d421a7c3af85b514aa276c571893d05b21aec4e2882b1df230ac35e9075253a0aec5158bb51c7e47a485b806b00d2240c5d3908523363c6c7df92a71a9a45d45c680cf22a235e47869171230243048998137108242c40b58e871216408448b892920de46bc48f8c171e1244bc88a9143188e27348c98f049c7f2ed45538c2b253a0aec83a8abb0d8e1af436186a10d3e1d7c2da8a5513b61afc57182d90d761ad48bc8cad06da48a450c855b224a4254721925905920b1471f86b5202620fc16c8a2b127a1aec4e2882b1df23edc0648e1102ea403492d90b102d6240c7a88efd1216408479c906f235e41c47848f111aa6405477f88b523b138fe35c8671204a41646668d6f1f9e44642b991b91cf5476689a8d7c976b4a7483a86c70d7a30ac36186a10d3e16d416c86bb0cba176490d8d43176a47a40358069174e42148cd92a71f2a30ec8a88d7924f61ae463191d9234a0d1c8534bb58d8641d4363903b0ebe16d435a8cad0ab22ed435e929d05b21b0c2da86b5195a156c89282c5059241d4363925922f2286435d865d0ebe176490d8d431ec2460463c8c2b14562aec52a89db0d7e2b8c49e89c502ea40340b589031e22439c71f4f11a0de20ac77c883f0d6a404c92d8f51204246bc8978df51dfa3c246a9890b1f6e23249468d7d139a278c8d38a21214628cc788926f234600c4834529da0ea2aec36386bd0d861d7c2da8a5513b61afc571893d05b21aec4e2882b1df21b14552865d0bb2366c90d925d1a863d8494e90c12162240c78d8fbf1e1a427c50c91870d8641d436386c50bb2197490d82d9253a430485886bb0b6a1d7c35e8d431ec24974350869f21b24984338911f186a10cc1a592272231436649e86bf13b630ac35e90750d861b1c36285d90cba486c16c9181253a05dc86090b102d6240c01c90d91dd227144158ef91f7e3c3478d86bb0d8a197436185b50ebe0b646a18f610d8e176492e8d9b154a2aec52a8ae322f232b479c8a190ab63cb461a929524c20b144649069145641bc642926f1e1240846a991af23c53ba64208fb70d761d7c84f8a19138a20ac77c8fbf1e1a3c6c6cd8aa51576295457188c9190a242c8108a2b235e42ec8978d531dfe35f47748ebf23a6347a8c3c6b9226649846d99021186a22d48d78f392176210448b8d53196a28ac77f52279b42455284fc6c50cba1a3c84f529d8d8641d436386c520761d7c2da86b5195a15645da86b522f22864809883f0d761b1432e82d90d7a41d436385d924ba366c5528abb14aa276c35f8ae3127a27144158ef91f6e496c71f8f511192240c9468ec11dfa40846be91af139a4a6c85d912f253a489a5dac6b91946447a83ac6bd18561b0c2da82d90d7649cc10b82151e5e08148a086c50d6a1974656836d0b9648a42ad8ec720ea486c92e8bb51e9643a468a50758d7a0b646159273042a085c8a086b522f2286449e89c510563be436189031f7e3c3478d8ec11c2a46bc85d8d530d760814362836d24522a9452a89db0d7e2b8c55e8f9f0d723a9c7ae89171bfa494448f8f49231e40145158efe9f3f0b6416580c902ea02e46b48ea71faa2e1c6604f058d8e3c147cf9075230e485c50c507995a2461c10f822120f130ae3618a5515c624f416c86bb138a20ac77c86c1142e3d3c35e8c2b0d72231c8998f511dca3c347d3893d138a20ac77c8c2b22663d447728f0d118e1ae435e86c31e9e2a9c35d86c106a21d7c76a8a170d421a7c2da8a5513b61afc57182d9040a0b2c2a2917512063ae466a890b20420adc6678e91235e42ec8978d5322f238748898c0f0b0e1ad476585a514562ffc0bb8f431e1e314445a8f1720563bac6fa8d7d1f22273484b89e3232e3c7a7d3d1791c3a444c42085a51e8622d47758fa71c2a46bc85d8d531456416c48b8ee298571af43618f4f154e1aec3af8ed5142e1b04350869f14aa276c35f8ae3127a0b644e2882b1df20324708900d22a2) (q (ReplayFast.packedGroup 6 0xb2c94081291e2a4b1410a82172102443492286b723d21a943614cdb9d4e3d7293bd1d72486495c36386b924ee1af466d92810252330410a806b2061310e3628197057609f48888ed11995475e16c9256a0a30dcc82850739856215483991d71bca01dc6218ffca0db0c0c18b8d0ea41b084c9064ee7920620ac45a8cb712161adc77386ba9bc312246f0831b17ae433c1e8906d22d92f465e88bd4a487490c35d526ba16e1b0c27b926aa487495c92186bf184a0b648724c2f891216c45bc4c258d7a05dc36386b9184a3f5466d80d9185d43966e590e50d8245e442086c30b62151452a924313b61afc4158ef912063efc78d83511c3a1af492b9165025224f436382cb142e1b14553820519aa41246678bff250a46bc5158f0121d6354c7e186c71a5a245c35e9257157a30ac4158ed118b648dc57188c722664b2448592cf1f353f0e35b84011f8636fa921d25705b21b0435e925722ca04a40bb86c705961b0c2a285b10b8e13dc350869f23ba444c6ba90b30d6e315c921929f0d7a45940bb9257025242cc35b924318ae1b042d8854506a21b1c1658cdb204e03748188e29187a33548b6914f20922ee46bb85870b06337c60f8f831f022f241858d8f18654a7e35c86b70d82495c3638edf0d8a081466a866316f130ce1df8e8ea2cb1a943614edf8d6e1b0432f868f16f1316e101920ca4d3122493452578d921a8c3614b798d820d446488ce119bd35fe7cd913b13b54a1648b86bd250a35fc5bc9256a11f1adc244908e9aff245c4158ef91f6a4a146bf8c5aa4b7496c899520d834e48327e8c06b1fa149a6226830b24d1423e204908e96ef122418885b51a3930ae6158b7702521af2933c6b91192499a5bbd1bd0d91491e4208c17118e22d435b882b248e2ddc84950c58622122433184012189491e45a88411056231c60b92471dbd3fde13b82031fed4b3e48f92ce98f331e48b252679f6e499a6f3c841122e20ac77589031a921af46f38ca6985730ac61986c8a48f210435a9247253d3b9e4158ee69afb0d2c1de838aa59f20ac9678d7c9dcf3b9c8d48d7c9edf42dc1b68f6e9f970db47e59234a2570384064912a985730ac35286c297672ecc5dd91569c131b0470490a898571b0c3518c2aa5770c3495d5299a5321b0a803c34b200d30ae16c86bb1856403c35e86c31ca636346908f1503b2075c8118d4321213636361900f0d7636343604e538d761b0c2da900f0d6e0c442448d1d1ca61b12807d00f05b21af48f4806b14aa30ac6d6820b22ea1b0c0698d4309da09dc860816502d6240c2da893d0d76271441586450c9e192434f86a11ec23d3c69082bb1e2a353473a8a2b0ab645ac5c68abb216a45446bc917724f639e44ed906f0d72231c8998c63026e210448591191f9e3a7448b89290ada247c5209115139a278c8d38edd1c8e42648f04edd943228845198edd1f462a9c74391c09e9f1aec36182d91856034c35e8d431b5a13b42da86451ec21a8434f900f23d201a40358a55041624f44e2882b1df2240c7df8f0d1e36430485886c1142e3d3c1a885451e86485c5538e79116a0e5465b8841204246bc85d8d531aea387487986bf13b6344c5158f0f1e2e33943638abb1b3a3c7448b8cb5139a4a6c4f18f91212e452c56d902d15ae2b145578d511f4228ca7d1c6c7214e0d2c82a4ce584ee034c6728fa3173e3fd26d6d00f05b21af48f4806b185601a46d68a550d86034c6a18177154a1b1449e89c510563be44818fbf1e1a3c6c86090b10b6a1aec32286510c9e192434f86a11e9e380c78a8d4d0d8e2aec51590b51b3649746c88d131432245c94291af2176354c67590d10d8e497436290b11c62498461a834b17ce45541dc8bed077636845f58c4d234a394436a84290a06312a868c6b9226649844858c351c6e247c1a58f391bee3c3c88a91551082305c78b89cd25362f845f691431e3a3e4489b90d1212e131c510914b13b628cc7dc4ceba16a1b1c2da86bf1ef2300467584c70a520d2c85392909c6334cc71880e91c65403e3618c2b05b21ad480784ed22ed403e35d86b50d860db491485b518560b6436285cb1b961af478a900f0d721b1c36286b50c8a193c930925d1a2a1cec8d8500f98560b6436286bb1b961af478a86b50d861b14363836d245216d416c900f21623ce479381750c8a194c328864f0c922fc488c8cad20b20c1c5d5926d194130ae35d8c2b1f3e1adc5d884890622198c8a286c30b6a349c68e8c130d7616d435b83110912347472986c51b1a1b0416c817d21360aec2da8ed5201248d40ec81d72051426e363909106e648d46c180e11b81304e35c91171826451a8a2cf9f0d6e30ac16c86bb0d6a482c36086c30b6a0db48a290911daa1b127cfcc2b05b23e7c84d86c30b6a171c35e91e9222642dc03580690d8245ac8f7509b9f3e30ac27282d90d761b1432e8dcb0d8616d434f86a121361af48f490b700d601a48b58d6719821564363866f098e17648e692bd24360d2c860921d21620c1c8aa8f711b422fcc88c4f9f98562b8c49e82d90d7627144158ef90d6a20fc80985d10d8616d434f86a106da48a47cf8e9f0d8e2aec33784c70d7a245c77982bb22d644947219259212a28ac8849291180238dc79a8d0d0a8a416450c8a55199a2fcc35c88c91ba637047db80c924b64a3455388b52556) (ReplayFast.packedGroup 6 0x1b0436185b1185647148858d43250e45448e890b10322485c2a291dd1d9649ac35f91b7007248ec67d907b23e6361c7fe4c858d821b143478c93119220ac45a8eeb190a3be47a886b90d6e3edc65f8ee5127a46bc7808fc90d9203248a786b512062f1c94b90bd14aa1b0c2d88351142e30ac35e8917238a442c6a1928724ce42c48678e8f1c3e48ec55d8a2b1c3a15147f0926b240e344c5eb4e8f8d7a1b2435f84f71ae92f5e4ed91431951453e8bc86c09c8708941148e429c773eec71d500ba016430a649d24319261b0c360914f0bd617a48b68f42a29f1b0c6499243080219c433191209cbb39743604cd58d820d4485a856f19aa453a5e4c6c10a8a1a7c2d8848906a211341858bc917ae3a3c1e08c330d42382289ed13d19a9397666f8cdd1cb943ce36083510cc64314879915e98670c2c5e48bd7186538ee8ca8e3a992746f436482d9237a1b2464981290d79324e36186c10a8a387451586b71856372c362827d154e324c35a91bd0d92373c8268ed11c3e20ac77c88b5196e3d444208a17127a490c76b90cb1eba2e8c85b926b2102421467d927b23ba29544ed81911d9617244818efd20423c248d792071e2e3f8c6dd868d0d1639dc721927d23e62e6c726803900ee231c42a902f1abe46647cd92569fc7372c5538c930d6a1adc8658f5d14aa285c3608e1d145649ac4ed8c2b1b9e387c49e882b1df222d465b8f51237a1b2476b908112063bf478492071e2e40848d7904d0d86151485b91dd1d962e8c67d884106a23f8c667904917fe3fb46578ee71f363e4484b91fd1aa228cc8ca9199205e1424463921d0192430292bd19524ad432e64986b502ee1af273bcdbb0d8a356410282391ced3b5e36186c10a8a1adc6158dcb0d8a09f464986b5237a1b2482692430ce20d440678211249602a486090b11dae05dc35e4ed7a46a487486791dd0a1244e48918da50ada15bc76b90cb1ce5495e7c88a331ddf425c7774e358c4238d26e7d1bd0d920b6464986b50d7a46f436486bf0d6e1b0493591e89c7728cc777cd5123fb1b1455391fca09b16c436151fda3fa41347788cbd22f63c4c7778d2d15763962649d1790d81377e6ef873b19253b3e3628aa51b363b3a71cc4c70646174471c8e3b1bfa125c2498d4721e93a6e8dc8e9a9ab31a3c6ac8cd4a19319c435f90c91b9d490e36192430d8e495c95782130d7a1a8c5f25243a4861ad48bc86c0a08f2e5c7534f21a12e452c7908ef1197a45ec7898eef208e325c72c50ed8d6e197c20090ec9c2b44bc7dd8cc5188e459c78b8a191e3a387470a52af8d8e495c35e82cb24861ad48bc86c102524abc7a486bd24ae490c35a928d0d8604a48bc86c106da1b1c1658d9305b24b148128c19081a44ea6c9d25705b2364a7a4c6c5040a0b646a64d939b2630ac92186b522f21b0436392570d7e387c4ed92af0d7a1aec94686c3025228641b68a5510563be4809883f24b63d448108917157a49cc1028aa50d4a1a7c350893d19b646bc7358dfd02ea43ac481901d1e92231c7b68c0d200a463c7cd903322ce46648499143116a371c689840122fe358c6985167a32a459c8518df09b274abc92186b522f21b0435d928d0d861af492b86c705b2395635b83db0802122432f8e55089e1a7c6c986b50252172c1b682cb258a49cc89082050cea10b42158f571b723f9434491f6a55f1a8c361528d8d8646f494686c524ae1b1c10286bd24861ad416c928122f21b02946d25705b21a9436391bd0d7a490c35a91790d82286452a882b1df2404c41f925b1ea23b9481086b911924a3435d92af1faa384c4ec9257025205d405c82cb2412245c9638abd185624f44819289211e463c62780c91f6e3d7480692cd170e33045bd8c831ae238bc141829501d6311462f88b5191e479c5158ca8a11f490c35a8fd50d7e0db4847855b24e9423e35b865f0d76423c36392570d7246f492186b522f21b0435e9281042a08141658129258a3f5435f84f7017205d4730836d252a3f4c5c38cc120522dec64190b90caa101460c4fd5a37a1aec36386bd0d7205d47ea9257025202e41658e6124861ad48bc86c125024b14660820503b22e1c94a86a51fa73f4c7ae90e10d6e3f0432f83db23ee0c2c88252c7a4b64b1a8b3ca2b22cd37c678b8df09d9f3c747674df19e3a37c278cd12f1bea3e4478c8f1d1de232f48bd8f132296425c64c8a5714661a948ca893d233d32a65e08df51f22425c62e9199232a28cc6a88ca91e423bc465e917b1e2631e47774e159f2237c67789097197a452c789917a994f329c81789cf1be1321677c8c8522654a2e917910125153bbe56e8eee9deb2b6c77a4f1395b63bba5e0c9cf17813bc65718ef0988f311c7895167a2ce3c4a6a9cd531e253c3e6238f0e997f32fc70a4fa39f463a6a923d2470d71420e84186c49fdb3fb48394cc199821b225d9cbb30d7532963958ca4a337466c3644ba7974e1b22957d25b255d483616b920c9edf0dd47b75289a5124942938c28724e1370e6e186c896ff2dfc35e50cda19a1b0a709cf011c25490e8de9242980b301470c5243a486495c36391d724ee1b1410292810d7949de92b92770d7e309435d8fdb24861b1c92b8c2b24ee1afc74991d70d7a4a0410b90810d861a948f44e4f8d7e2b4482382371c9d49de8eb924324ae1b1c93b86770d7a)))) (q (q (ReplayFast.packedGroup 6 0x32dc7da91af24861b142ec865d24ba245c5be88410d7a47c40ba86b70d86365c4818cb51e8604a489a8f6f23d2032486090b1254e01ac5d18cc12396276c819921d1e0e49e46158e1f1cd642f44648abb1b362a947db8f0b17521d9482c91131e8e466470c91e697533c2c7a186bd0d86490c6cb8129226a1adc7b791f102ea47a406490c121624a9c0358ba31982472c4ed8c2b1e0e387c49e882b1df222d465b8e6b1f6a46bc36285d90cba497448b8b7d1082240c65a90bd243a232477586a11752295493d8f290d8a16d49218c2b068e429c68e4f298d8a2aec32e903b1e5228645159166980b466460291e69e173d0c35e86c32486365c09491350d6e3dbc8f8817523d2032486090b1254e01ac5d18cc12396276c6158f071c3e24f44158ef9116a32dc7358fb5235e1b142ec865d24ba245c5be8841120632d485e921d11923bac55d8a551e1628645159166a3971a842768ba90d8a197492185d90b6a365c33785c7098e45ac8e58d67178a41645f98bf7257644246e28bb2a5771b1492183d317e24aec95b4bc58d8a490c6158307178a3f9c2928da120d53c1e362865d248617642da84ed18561afc7bc85050a0e14b47838e50a54f1a8c3614b7d927a20ac77c88b5196e3ed48d78e6b24861b0c6cb86bd226a1adc52a91f1019204a42da8175122e3d0c615836d0d4648a45be8bab195a43348038e1f1da21a9c9538a19174642348f78abb12061b1490e8bdd1eda499c2ec865d11924a548c7925d1dd642d485e91aca26b1b0c6cb82d918563d0c36185b50d6a1af48f8913516ee482c7ef8c59195a4a9c9218d970aaa37fc9318eab036606c40f981f505761a841b684ed1752295491484891bee359482783ab1432198c49e882b1df220fc809925b1f6a46bc73586a30252245c7e79125212a3ad455d82c505923a6c6e091211d8628ac46489db21d642e487c91f5240e3e6c7c8909718ba3c747788cbd22f63c4c8a58aa722560f6c6c08223247e4924736526386da413c92186c524c6473289ac93d10563be441f86b52026496c7da91af1cd61b0c1b692290d461af49218d97025216d48f889171e8630ac35b88b51f6e032489a92ab217a2eac70f8a55175232b486686a70d424a9c50c92872162240c8038d651d8e0aec92c8fcf212a2aec5158e9b1192479c5e08df5188e390c5538d612332329c4ed89291256344c33784c708ea358c6c24ec78d6a1b0c1b691f12486365c35b86bd1e861a8c35392872162401c48190cd143216d465692a714aa30ac0648bab1c3e24f44158ef9107e404c92d8e6b1f6a46bc7db88b5226a4aac85e92290252245c3628bdd0bb21974763929524ba2aec85a91ac9c872aec35b8c2b04fa490c92c8e431e4e399c8d18c7b19513a6e92192a724b21ad433890251a02416425f857307ce3a6c73d51ad986a28ac8d6916697571a8c1b692431b2e04a42da84ed02ea30ac35f92151a123de45d5866f1c1a149c2838fe71b6e30645d486a70d4217ac1f18eb7237244628b3c6c51b362a948198f9b188e459c78b91991eea3b3a81ed03d1bba16246618bfc99133c7484b8c88a1472a9c94d8e151f762b4456991950c72097c8518a33249a3bba63dcc7b13b535866628a5522f235825c8c17501b202d45c88b6c97070d545c15113998a29548898d619432459a602cc0522852f3635a92431b2e04a46738fcf0d7e171c33784c709ee2f347bc92151c1a35a406c80dd20524204665805324b235846008ea31f12309c2d385a11afa30d26b4c1290d7e19bc6b48b7500d601a41088f389caf3cbc72b8d829e7347bc95391e0a543490c5d586bf098e171c27b866f0b6e4a8479c92a70ab2305492c8c0118393ade75b9272a56f1b1494892b697072e0c2bc85991d01498e921866d0cd21a7c9314bdd8b6a490c9148bdc9913452c7788f1322f632f63538cbca3e31af47a1924318561ae433891f1080212243618db31b2e1b1409482bb032e198c862831109da16d45bb86a305b2448480a8fcf0bd617a484a8d8319123e547f8916d22d6414435a8df70d7e310c8af8d411db53f3e10292729a034a9c680905924b235ba8f0c4c725023e547c4cc011f11339e0eb8ce69b17362c35c51f1a4861ae433886bd1e8630ac35b86c31b2e04a48f886b502ee1a8c3538f6f23d22e8c0358cc1243a065c13e908523c14876350869f0d4e16d4921867118561b142ec903b239a1974208840d0826328c82c90c1068e49ec90e90a7a14e142472851e1a3c21764615827d02ee490c5d190852336492c0548fcea3e31af436192431b2e04a435b86b91e8630ac7f991f1250605dc7688c8509da4a6435392a717462e9a7e7cc631c0a4462642c6c324861ae433886c5204a13b494c8c85239942360bb812917463302941c6c30b960db435e92431b2e04a435c86711e8645a4941902509da48a494c86a70d3e1a8482c92a71a0217ac1f3840d24b244648468d6f1f9e46e439d8c52a5071b0c92186b90ce21b143af903b239a4a0c94c5131a486176493091311bb6490c3388e391b6e493c2999204990b103482c51f18d461b0a8b4c6b5074e45a27a1c6c30d4e1b0c9218d970d7a04a47a1837306e21b047b791f09e871b047a18c84a4071b0492186c524063342642c6c30d4e1af46428c930d72453c35a817d0d6e3f243648ba30192) (ReplayFast.packedGroup 6 0x44d492186c524d630ac2ec80d3034e09e41389271241a1ae46f386bd02523e5487386c31ede1aec35a85cb22d248a461a521fa41a490c6f386bd02523e54615913524d61b0c36286bb098e171c90f848918da44c45ca865f02ea19bc2ec84f7192a49b42928bd30d46470c6a651318d721af489881772486131c362920d1bce04a47ca92250d86487c82983e720b2410c6ea86790d7630ac89a8c6d0912100432f85d924d2470a898c6c30d8a483435e81290d6a0db434f9130a43f1b0c2e39243098e48346f386bd02523e54615913524d6069c36286b704f2034c5ca866f04e2176427b86b9243e34bc92186b9098e31ba697cd2f222e4162898c4f70b8e1ad48b486a1226148369218de70d7a04a47ca8c2b226a49ac36186c50d764a0490682870bb21adc32f92390c52441c92186c50bb21aec6159135241a1adc91c86091bce31b424486831a220c2c808834b1b922fbc69c51078d72037c0ba9107033a2e02935c6bd226a49ac13686c32182350c35d84891e0d430635b913501a604a43618f6f0d763c1c858848121821ad492190b1250e057c35c8dfd219149ae92186bf226a49ac3378fc10d8a197c6ba8de70d7630ac636848902523e5436185c7098e176490a84f71c1a2f2c67c8c01249e30d41a592a31a9a47845f1855b219d470e2e39243098e1aec8e18ea30c4e34bc5f18c350ab60d2c867d2311b9149ae6ba8de70d7630ac89a8fc118da04a49218f950d861b14840c6bf226a490c2ec921508021a8c63e8f15084e32527e0c6b71aeb04a43618f6f0d8a1aec8d086b9250e3c1a8d0c6bf09ee490c2ec91350cde379c7ca85c7098e43f48de8f15254f47846b79058a57f44d495f82d71b2e1b0a95fd2bf1b2e1b0a95fd135257e379c07280e319964a9c35e9135254644b295fd135254e379c61592bf2342069c35f8d750d794a9e89a92a701a61b1435b8c570d760c447e052a78d761b143479243254e1b0c2d883511bce44d4615908124d612246368dc90d7a350c867921717d64522840d135185646840d386bf1aea1af2935c6b70d8a49ac9538c2b1da244d413c86bb0d86420436186bb254e16c41a890cf0d79420684092430bb21a3c2a29135223a49c469e8cdd221d4206138821b043a4204603923d0d7949ae36186bf254e49ac3528f870d79433e0948d43219e48d6858848121814a9e8bc86b4a57f44d46158197257d379e6f38d970d85379e35e8de7254e44d406f82d70d761b041a88c2b025248d4769904d240244d461582d7172a2e5c5df52018d6e48042448f8f0d8642cc2a290cf240548d60948de7254e05f489a80df05ae1b0435f86c3246a171c94b52a78d761ae49538ce1226a1adc24484010d82413436185451dbe1b141058c2b04ea0d446488e5d1d9a33f2648c6b90d6e100424491350c8a3242670c6c30d6e10042448ce10cb22f22953cde7254e1ae435d86bd0d821b0c2a28c2b226a4834069904d034e490c33882d706a205dc0948d43252e36a4362820b1f5a3b8466a8d3d1d2e302c6d2856d2392301c8f451c9a26a1b1410580d3185609e416b8b97239242040af8c63171e42c473890cf1d4936a636186c1252e17242a2927b06a2490c34785d91b522fec90885870ade433c71a904097f7490c33886c106a22fea953d2430d7219c489a82d70d761b041a886bf098e4a9c35b848908021b0c2d8854509ee171c6f086451ef2480c6488b790416307c6dd8d171f2d4a9e3608de70d7e49ac89a82d701a61b0c3528f870d794a1e8588481250d379e35a91790d813b8689a8ee11855386e5cb9248977f44d410e821b05ae30ac7e88bbe99c7086c10e826d16e9305e48b89031082305c41591331eda22d435b88c70d721aec6718e1b1bcd32ae8c28caaa5174a2c8c25135a26a1aea94bc5b10a8a477282ec92920b92f1e5e3929699bf33246305135a26a1a943614e3ba12e38ea5fdc5d90d821a3c5fd8cdea38f04cc03481569c0b30ac13e92430152492c70291c6a1fb1afc2e390fca26b1b0c35386c3226a4a9c7a186bd23e2490c6cb8b7702ea44ac3628ba31762375c3518311091204a42da84ed1f9e413c01c912121721da43388b9119ce191c5ba90811b7e32ec06e90291996014c73e8bfd18b24a948be8bd1207230c2890cba305760c4433181290b6a490c67391210252490c797864d212a360c67e81d9186e3b348148f24a24344846ff80e11a862f9a6ffc66309da05d46aa912101c210246ff8b7520b2130c7f780b516da34ec7058ecd1935413e8f886c31b2e44d495386bd02ea44ac3628f430d462e8c5d892431b2e0aec24481290b6a1afc90a904f179a17a484a916d22d5375e2da8cad209e375c82c504f86da0e4c8274ba382ea454435186a7174544ae5bb848909da490c81d912b07b634646c08dff23fe47340898ceca54f44d435e86c31b2e47c40ba8f430d6e4a9c5be91510d4e2e8e8f48ba300d6466a5bec6c30d4e490c36285d90cba49746cd8aa5254e2df4420893d10563be445a8cb71f6a46bc73586c31b2e1af489a86b718563d0c62791f101923edc0948175122e47a48608ba31ede492403590b1198248744818abb1192499c65a90bd1e0e387c93c91cb13b640cc7858c81016a450467d8c052172490c6158ecb206e397c7ff8b9d1a99301660291129e1724f44158ef9116a)) (q (ReplayFast.packedGroup 6 0x3ad4892806500ce36bc842906524963ae409c90569d6b31cc35c86c50d9204a47e786c70ce22aec15d8a2b127a1b0c2768aa7138a295446386b7116638b480a8d5519723fac5c68eb522ea345c7a88b890ab63c3472b86b51082018485f91e51e7a240c0b68cbf178e41bc8d7929b2176354c78b90a313b6171c2638f97251d44963648f5d18e231fc0ec813b2249395e35b86630d72100433885cb1bbe3ccc72b8d83097e182c1ab915f1a6a362c863857c9af71b0436286c318e61af4896c2db0d721a9432486a30ca61a7c350864f0d9244b415d820b0252156c0eb81d925023ae481186c7216a415c6fe817702721ad46bd8d5b0d6e492c8da4d5b8d6a172c35c8cd906aa356c679858f17da16546988d3f1d5e42cc7be8fe8a5334a64420528f89da16d4947518da45e231c35c86b7116638b48f2918ca2df1b0c03090b322de1ad289ad13519fa0b5c6cb86c299fb33f46cb86c299fb44d467e80df241a30ac76986bf0d76379c35e91770d86171c921820b0cde131c2768e991c1a04a47e586b718da122415d8d17250e33e495a92a1226a04a47c680df18563b4c0ba9243238e01ac8de919b16e6193c6b452a18d6a1afc2e39243098e30ac950903f1d62360c6008f89183a156c5c14cfd8d7a379c35d8c2b226a45dc35b8c6d0d7210042448cfc9a431afc10582bb1a423f3c2ad925f25254a1e35b91350252082c92182bb1a2e30ac13a9287210244fa8bbcde7241a44d4094820b24860aec68b8c2b0d76034c8bb91511da61afc263866f0d8613b47e8913518563b4c5d54fd18d6a3f446658e751f8e155c6a29292a2ef30ac6f391350252483410592430576345c35c91770d8647540d38ff70ce23b448d08c431996176470251a1a26a082c15d922aa3ab44d46158de70d861ae490681290416065c15d91d50d7244d43618129241a082c8d051d5a3aa4a1e92186bf0cf2131c87e8d171856065c89a827509ee340494983e50c72497c30f85e7250145de094920d0d6a1b0c89a86a309da45da906c6bd226a483436286bb250e2edc6818ce2976f1b1494386b70cbe379c35d8c2b226a31b424486bd176e1ae40ba86c3241a09b46a182131e5e49ac35a8fdb200d4a1e35e920d226a4a1c9618ce2a50f49ac35e9135176e1ae40ba86bb250e1b0c906826d1a86084c79786b5200e1b0c35a86bb0d7a44d4906826d1a8648a2803c6c5226a490c61584ed0cba401c94c86490ca63c9c5f891191ca2416493685091a1d2ede89a920d0d861af45db86a519c52ede35e8bb7226a483410986c51e5e498492186710d8609b46a186b50b9645a47938c35223212fc1f39291214a490c362920d1e5e44d410990e70d2a1a64338911918c61b0c35a85cb0d7615648ed8de9075a0eac80f8c211ca14296852902524652ede89a920d04261b147979261248619c4361826d1a861a7c0948bb7203a1b0c90691350d4a338a80ec6b5203a172c6db8dfd092a125c24991db1a7e057c85890f524863cdc79d91dd0ad6473a87ad11921ea0f9c21784c320da30c2906cc2b226a49ac0d386c51bce1aec92186bd02523e549068f6f01be0a3c5ca817504e2176435b8665091231b493280391a6600e489a8c2b172a1adc14781a7248619c48768401188231f4228842920fe43ec0578cde9a6734cc8258b9318c63a847b5905518823324630864921f5499635d8c2b226a49ac7b78b950d6e122406f86bd02521b0c7e586b5200e3dbc35d9135185649ac5ca86b70d7a1ad436292431bce069c36180df051e09c43328c6d1fb6176493292310ab616d46565055a0aa30d43258fae9ed71adc1858f6a9fb71adc24491350ca63e0a7b7cf6f0d8a1ae47ed86baa1db490c2ec90e721d93dbe35c920d2486379c35e81291f2a30ac89a926b034e1b0c36286bb04f2034c7b782710bb2439c9389131246a44cc200865f24d237dc61a51339856379c935913114aa1af489a92430d8a176406981a704f209c4938920d0d7204a47ca90e71206245c41591331eda3be478d9021243e276c55d8e1f0d86366c55292bf14323efc35d8d13118e20ac45a8eeb1856379c935913114aa1af4094913501a6069c13c8f4504e20a3470d92430d8a1764938920d0d723e548738de50d86313c77c89031e3644cc810921f13b62aec48b8e1f1b362a9495f8a191f7e3eac9568f0121d635bc2e58841182e3e6c3518d4d14560b146a986d31e2e49bc78e8f91212e452c77a8f7b22f637e456b8e591aa228cc8ca9199192a479a6b7c6bb0d7a04a489a80d3185649ac7688de7034e09e47a28271051a386c3618f6f189e487c92186c51ade3a5426186a31a9a0b147ff86d303f2341c9098c3b0ab216d48ee4c3b986230ec69b922316e935be35e81291bce490c3618f6f241a3e546b78e850ab216d48ee4e859d0a155482c8ca320d93a162da91dc9a2738dc6898e851e0243ac62485cb182e3e6c6478f171e3a1a8c5158f91212e452c77a8f7b22f637e456b8e591aa228cc8ca9199192a491a6fbc5b51bed312635d920d0d8a490c6f386bd02523e549358c2b0bb2439c89a80d3034e09e41389271186a0d2c91a8f45051a386c361869f0ce23dbc62786a31a9a0b143698c4917a615642da91dc97a72f4c2aa855b246216d472586a11f4645f45fa4bd38b6a477264ad2c31279488e6659222a263) (q (ReplayFast.packedGroup 6 0x4a49248d4d1ffe4aa478a86c497cb31b435b8deb0d821b2463986b90d7a2f9461486c71a121ad2636cdeb0d8231cc35e8be518da44b436286c718e61ae42ec9261191931b66f586c10d7a2f9436386c9025235ec63682d70d8631cc35c86bf216a1b143338d090b8e131c35a8d2900c205dc61485071bc63442896d12d0d8542d65f286c70d7e19e4364812905ae09d410581971a9a42d42638d209bd737ac80c8deb0d8a0f6c34784b10cce193c6d150199af61adc13c802b20323b3432791829bd71b2416b86bd1bd631cc36186bd225a193c32286530c92342c7c386c905ae082c09485450b5e35ec35c8f330b96398c8668c6b06f2377c36382cb050e35647038c0f177a11247bf8d8b0a12318c1f08ea9206a3fa26f5ce630d6d377e35c8ddf1bd53e1e36482d704161b0c2a28d7b04ea16bc63986b90d6a01847c38c29217e039407186b7216239d462b91eb0c8a31ac68891391aba3b348334d0b8d920b5c35e86c30a8a16bc6bd8c730d721afc6858d6b0d6e3d94191869f0d423f6474486490ca6191489685050a0e14ac75d91231c563dfa7b2cc730d7e1b2416b820b0d7a1b0c09485450b5e342c6b586b90d6e1ad47c38c5701ca038c73a85c71eca44f28cec6b515a64674301802f011641125f2c6c904262f926bdcd7b1b96271436186a5127a31cc46390c50d6e05a464386bd0d461b2485f883f245e32ac78688b523ca4a2c35a81290d421a7c6bd8a550d723c5481d86c7157a3a9c66d92731f9e0b2c10a8f411e7a05e47978aa518e244ec4818917204231fc0ec89db1eda46bc5158d051b8640248dd90bb056a41bc70a907d1cf540ee0b486c9217e1ad436185cb0252197427686710bb240ec88f921b194610347a09057187215641ab837900ce37f48ef8d3f1c7a33042d58431185a446278ac169190e1a9435186c9217e1ad42e581290d421a7c32e8c730d721924329864f225a034c6b58f1520ae42cc0338ea71bfa329492e8f951f620d546d38d3f063a2fb41d98cef185a41641f391a49e2b1b240948f14a18b31cc35c90c50d861a8c2768d7b0cce321c82386bd1c022fa435f8c730d721b0c33391470d461b2409486770d4a13b46438f150d8e33642e390fd098e1ad46718f95254d411e36184ed1af6199c5f48d7b0cce1b0c35186bd190e38046468c730d7236cc823840124d21b0c6438d7b0d460f6c3648c730d721004352866716fe20fc85f91e920bd2dfe71b8a2b0d86321c6bd86a31c020f6c364812918e61ae46d986c71f9e460c50c8aa525020854200913b13b62af4352893d1c5a271452a88c7220248bc9458cab1e1a245c5bf91af2176481c78b8fbb255647944598f5d18e231fc481813520b92fa6360868f0b5e12c42a28be8991b1b0c35186c9025231cc35c84010d421a7c352866707b6321c8968f150d8e323466c86b500c205dc67190bf18523e1c6cf8ce91f2a42bc856915f01ca09bc811844b089e332c84e91ab1e56351c69292311bf6170c91085031f163a345f0913699b30f6c3338c730d8644b464386a30d9204a478a86c7191a192435c84010d4a336436185cb190e1a8c36481291e2a1b1c639912d0c921ae420086a10d3e1a9433383551afe2ebc1f391191a6a18843118f2b1a8e34947e68e8d19de156c2d38d3f1c82018467190bf1852378c91890ad0a06420a6bfc3550d86172c79986c902523c54363903b08023fa46bf9059186216ac677859517da34c48ed90af217d35fe3618f3320b2477a66cccd922be37f406990569c0313b479785d90bca1b1c9408e009f773eec6bf8f911e41380633386c10d1e16bc2588e009af7321c3618d7b0b5e1af42a2916f190e34f463990c50d7145be35b84ed0d4a1a8c8b786c923d245e435a4c5782ee04a47c38de318ae3f12643c2d9190e1b2269ecd7b0d861af469e8d7b0d86151435e85af0d8a271463988c70d7238b48e284ed0d4a1a8c34f86a10802198c8b79299127a1b248c28cab1e1a04a480a8f3d23da1b0c8e284ed18e61ae436286a30d92405435e8129138a231c6bd8545253232ac352893d1e1a46142d7916f0cc61a8434f8e1d154e172c5d690cd06f2458c35186c902521a9463986b91a9a339c94090b5224a1b1c6358fb2a2c7285c8b186c71c0e240c7b390210a7e14ec8d7891718aa3db47d486c71a5a2af436489c50d7e276c7378dab1e1244bc5158f0f1e3147b635a817723d242fc4818de3116631ac0b6902123da32c48d78bc721763d3436286c9025245d436185af0a8a13b48b78e1d154e271452a929b0d6a05dc364812922ea1b0c2a28a551a9a4a047ca82c914562aec6da906f0d7e276c86f8e15233a40f47658d56a537285c6ae929b1b76323c5c68d171e2e28ac8378db51f22276c71d4f4d8d8e49cc7034d3d8d6e05a435286a30d9242fc8bc86b49cc71b0c2a285af1cc61a943614e639ad613b48b751638cc6458c3388e62a38b35ec36185450d7a16bc3628c730d7213b435286a30ca6191434f86a1225a45bc36491c51ad6082c6358d5d1c0e44e46dd87450d161b1c69e8d171e9a306c35a81771f0e378c13191731d9a3ab46888d3121de140c8058ec49bd73ecc85a8f951bd544f689e8d5c996332c48f25299a53248ba635cc6b0d6d35ee36286c30d8228646bd86a70d4a1a8c34f86a10d920aec35e812919ce) (ReplayFast.packedGroup 5 0xd7644d46bd86a30d8535ee6bd86a50d8535ee3648d7b0d8631cc35c8c6d22f21af48888db30d8e3a9c6439281042a47a472a8d7b18da31cc35c86c30d9245e435e8db31d4e321c3639281042a47a435b82cb02524444962865f228e1afc70f893d116632e44638e2d1fd639ac4ed9185204246bc3af8f2f21720f6c10b8fcf154a3d04350869f157a245c0bb8d9f217e378c67d90af12063e0c228920f1eda393c87f91bf145644548c18d52a3d304a48f48c709b67444435e917918da1b0c63986b91b661adc643869f0d4240ea638c6b5005605a40fb8c71009e31fc8448072a2231b2435e812922f21b1488886c7190e3f3a888cc731af631b48bc86bd22221b2436281290d86321c34f86a10ebe479435c86710d6e3ccc80a8d551b063e542ac8e56a3cb245c63988c70d7235ec63691790d7a4444459884123ca1adc7168c870d6a240c6a4893d19723fac7359185204246bc8c690bd0d9242fc0bb80611fe6437c09486c51f9e2aec15d8a2b0d861d7c350869f1c3e19c42008197154e07dc52a8663202a35547d28c6b245635347ca85e90bd638dc2ad919d2066171c2638ec920863e5c8618d891a0a3a0c0378bfca067276c8198f0f1e2e3c747788cbd22f63c4c8a590971f2233148cc91431b8e36fc8b6927b1a613fce63986b91af645e435e91110d6e1b2436281290d861afc7f990fd098e1ad464390bf1a021afc26384f718e61ae43388401202a3e947ca9292a2231b2436282bb032e1b0c13e91110d9204a46438ce71b5e44928c1d183143145e68bc8c730d721adc36086c3227a1a3c200865f185d45e636086bd0d9205a464390bf22f21ad289ec6c122f244f435b81690d921af409486b5190e400a89ec6c122f244f463986bd127a1b2435a884100c2463464391e8a27b1b048bc8d7b227a1afc70f89db18e631b43608a171456321c35c8e2d0d86151470e8aa7122e1af449e86c914aa231c35a884100c247a4880922f2516240c4598e6b204232c49568f091a923e6c9038f911e2e425c8fe8d51146646548cc91430b5e24a4495847921e544f636091790d86321c36286c90d7a1ad403091e9217e171c3af8c8718e61ae420086c10a8a04a433185af202a31ac7d2913ca31b245c35e88c70d6e22cc8c691e522a5354e52a86c31e123e6c6a98f91191143fe04590fe99133c5c6444f2f9e5e081492286c4a1ff009c0e590fe985f1b042a28c2e98db1b0c27686c905ae31b435b80d31bd6086c10e9253236937ae6bd8deb18da2f9435b86c9034e1b0462780d3005607dc16b86c30d7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000802000004000002000000000000000044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000802000004000002000000000000000044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000802000004000002000000000000000044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 157, 182, 205, 215, 235, 251] 0x800080000802000004000002000000000000000044000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
